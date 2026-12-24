module

public import FejesToth.SinTable.Check

/-! Kernel check of the sine table, indices `1024` to `2047`. -/

@[expose] public section

set_option maxRecDepth 100000

namespace FejesToth.Chk

lemma chunk4 : allP checkSn 8 1024 = true := by decide +kernel

lemma chunk5 : allP checkSn 8 1280 = true := by decide +kernel

lemma chunk6 : allP checkSn 8 1536 = true := by decide +kernel

lemma chunk7 : allP checkSn 8 1792 = true := by decide +kernel

end FejesToth.Chk
