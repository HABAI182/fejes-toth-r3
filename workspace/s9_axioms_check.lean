import Lean
import FejesToth

#check (FejesToth.target_proof : FejesToth.TargetProp)
#check (FejesToth.target_integral_bound : FejesToth.TargetIntegralBound)
#print axioms FejesToth.target_proof
#print axioms FejesToth.target_integral_bound
#print axioms FejesToth.optimal_measure_classification
#print axioms FejesToth.targetIntegralDim2
#print axioms FejesToth.cyclic_inequality
#print axioms FejesToth.strict_cyclic_inequality
#print axioms FejesToth.hypotheses_nonvacuous

-- Walk every constant of the library and everything it uses, bodies included, without using the
-- precomputed axiom table. `noBody` counts theorems or definitions whose body was not available.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[]
  let mut mods : Nat := 0
  let mut own : Nat := 0
  let mut bad : Array Name := #[]
  for (m, i) in env.header.moduleNames.zipIdx do
    if m.getRoot == `FejesToth then
      mods := mods + 1
      for n in env.header.moduleData[i]!.constNames do
        own := own + 1
        todo := todo.push n
        if let some c := env.find? n then
          if c.isAxiom || c.isUnsafe || c.isPartial then bad := bad.push n
        if (Compiler.getImplementedBy? env n).isSome || isExtern env n then bad := bad.push n
  let mut seen : NameSet := {}
  let mut axs : Array Name := #[]
  let mut missing : Nat := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => missing := missing + 1
    | some c =>
      if c.isAxiom then axs := axs.push n
      todo := todo ++ c.type.getUsedConstants
      if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
      if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
  logInfo m!"LIBRARY modules={mods} constants={own} visited={seen.size} missing={missing} \
    axioms={axs.qsort Name.lt} bad={bad}"
