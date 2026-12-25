import Lean
import FejesToth
import FejesToth.AuditExtras
import FejesToth.NoGoDim4
import FejesToth.DiscreteAsymptotic

/-! Release audit, part 2: a traversal of all constants of the library and of everything they use. -/

-- Walk every constant of the library and everything it uses, bodies included. `short names` lists
-- all library constants whose last component is one of the names used in the statements, so that a
-- second definition with the same short name in a nested namespace would be visible.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[]
  let mut mods : Array (String × Nat × Nat) := #[("core", 0, 0), ("AuditExtras", 0, 0), ("NoGoDim4", 0, 0),
    ("DiscreteAsymptotic", 0, 0)]
  let mut bad : Array Name := #[]
  let mut dup : Array Name := #[]
  let mut aux : Nat := 0
  let short := [`TargetProp, `IsFrameMixture, `IsThreePointKernel, `Violates, `lineAngle, `IsPSDKernel,
    `target_discrete_large_M, `target_discrete_pairs_large_M]
  for (m, i) in env.header.moduleNames.zipIdx do
    if m.getRoot == `FejesToth then
      let k := match m.components with
        | _ :: `AuditExtras :: _ => 1
        | _ :: `NoGoDim4 :: _ => 2
        | _ :: `DiscreteAsymptotic :: _ => 3
        | _ => 0
      let names := env.header.moduleData[i]!.constNames
      mods := mods.modify k fun (s, a, b) => (s, a + 1, b + names.size)
      for n in names do
        todo := todo.push n
        if short.any fun s => s.isSuffixOf n then dup := dup.push n
        if let some c := env.find? n then
          if c.isAxiom || c.isUnsafe || c.isPartial || (Compiler.getImplementedBy? env n).isSome ||
              isExtern env n then
            -- auxiliary definitions which Lean generates for recursive functions and inductive types
            if n.components.any (fun s => s == `_unsafe_rec || s == `ctorIdx) then aux := aux + 1
            else bad := bad.push n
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
  logInfo m!"LIBRARY modules/constants={mods} visited={seen.size} missing={missing} \
    axioms={axs.qsort Name.lt} compiler auxiliaries={aux} bad={bad} short names={dup}"
