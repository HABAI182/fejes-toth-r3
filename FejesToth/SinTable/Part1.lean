module

public import FejesToth.SinTable.Check

/-! Kernel check of the sine table, indices `0` to `1023`. -/

@[expose] public section

set_option maxRecDepth 100000

namespace FejesToth.Chk

lemma chunk0 : allP checkSn 8 0 = true := by decide +kernel

lemma chunk1 : allP checkSn 8 256 = true := by decide +kernel

lemma chunk2 : allP checkSn 8 512 = true := by decide +kernel

lemma chunk3 : allP checkSn 8 768 = true := by decide +kernel

end FejesToth.Chk
