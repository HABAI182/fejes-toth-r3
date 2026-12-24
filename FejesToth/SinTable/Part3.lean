module

public import FejesToth.SinTable.Check

/-! Kernel check of the sine table, indices `2048` to `3071`. -/

@[expose] public section

set_option maxRecDepth 100000

namespace FejesToth.Chk

lemma chunk8 : allP checkSn 8 2048 = true := by decide +kernel

lemma chunk9 : allP checkSn 8 2304 = true := by decide +kernel

lemma chunk10 : allP checkSn 8 2560 = true := by decide +kernel

lemma chunk11 : allP checkSn 8 2816 = true := by decide +kernel

end FejesToth.Chk
