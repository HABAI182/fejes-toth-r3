module

public import FejesToth.SinTable.Part1
public import FejesToth.SinTable.Part2
public import FejesToth.SinTable.Part3
public import FejesToth.SinTable.Part4

/-!
# Kernel check of the packed sine table

`table_ok`: every entry of the table agrees with a 64-bit Taylor enclosure of the sine.  The check
is split into independent modules.
-/

@[expose] public section

namespace FejesToth.Chk

/-- All entries below `4096` are correct. -/
theorem table_ok {k : ℕ} (hk : k < 4096) : checkSn k = true := by
  have h : k / 256 < 16 := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = k / 256 := ⟨_, rfl⟩
  rw [← hq] at h
  interval_cases q
  · exact allP_sound chunk0 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk1 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk2 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk3 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk4 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk5 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk6 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk7 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk8 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk9 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk10 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk11 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk12 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk13 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk14 k (by omega) (by norm_num; omega)
  · exact allP_sound chunk15 k (by omega) (by norm_num; omega)

end FejesToth.Chk
