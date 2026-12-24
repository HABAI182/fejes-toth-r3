module

public import FejesToth.NoGoDim4.CertStates

/-! # Modes `1000` to `1499` -/

public section

namespace FejesToth.NoGo

set_option maxRecDepth 100000 in
theorem shard2 : loop 500 1000 1 state2 state3 = true := by decide +kernel

end FejesToth.NoGo
