module

public import FejesToth.NoGoDim4.CertStates

/-! # Modes `500` to `999` -/

public section

namespace FejesToth.NoGo

set_option maxRecDepth 100000 in
theorem shard1 : loop 500 500 1 state1 state2 = true := by decide +kernel

end FejesToth.NoGo
