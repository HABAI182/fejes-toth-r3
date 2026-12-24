module

public import FejesToth.NoGoDim4.CertStates

/-! # Modes `0` to `499` -/

public section

namespace FejesToth.NoGo

set_option maxRecDepth 100000 in
theorem shard0 : loop 500 0 1 state0 state1 = true := by decide +kernel

end FejesToth.NoGo
