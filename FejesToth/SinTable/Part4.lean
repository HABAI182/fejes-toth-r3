module

public import FejesToth.SinTable.Check

/-! Kernel check of the sine table, indices `3072` to `4095`. -/

@[expose] public section

set_option maxRecDepth 100000

namespace FejesToth.Chk

lemma chunk12 : allP checkSn 8 3072 = true := by decide +kernel

lemma chunk13 : allP checkSn 8 3328 = true := by decide +kernel

lemma chunk14 : allP checkSn 8 3584 = true := by decide +kernel

lemma chunk15 : allP checkSn 8 3840 = true := by decide +kernel

end FejesToth.Chk
