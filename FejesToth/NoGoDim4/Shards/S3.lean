module

public import FejesToth.NoGoDim4.CertStates

/-! # Modes `1500` to `1999` -/

public section

namespace FejesToth.NoGo

set_option maxRecDepth 100000 in
theorem shard3 : loop 500 1500 1 state3 state4 = true := by decide +kernel

end FejesToth.NoGo
