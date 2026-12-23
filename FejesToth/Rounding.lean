module

public import FejesToth.PSDKernel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Random rounding: from circulant matrices to kernels on the circle

Let `T : ZMod 16 → ℝ` and let `linZ T` be its linear interpolation, a function of period `16`.
Rounding two angles `φ, ψ` with the same uniform shift `t ∈ [0, 1]` gives
`linZ T (φ - ψ) = ∫₀¹ T (⌊φ + t⌋ - ⌊ψ + t⌋) dt`.
So the interpolated kernel is an average of matrices built from the circulant matrix of `T`.
This replaces the statement that the triangle function has nonnegative Fourier coefficients.
-/

@[expose] public section

open MeasureTheory Finset

namespace FejesToth

variable {N : ℕ}

/-- Linear interpolation of a function on `ZMod N`, as an `N`-periodic function on `ℝ`. -/
noncomputable def linZ (T : ZMod N → ℝ) (δ : ℝ) : ℝ :=
  (1 - Int.fract δ) * T (⌊δ⌋ : ℤ) + Int.fract δ * T ((⌊δ⌋ : ℤ) + 1)

lemma linZ_int_add (T : ZMod N → ℝ) (n : ℤ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    linZ T (n + w) = (1 - w) * T n + w * T (n + 1) := by
  rcases h1.lt_or_eq with h | rfl
  · have hf : ⌊(n : ℝ) + w⌋ = n := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨h0, h⟩, add_zero]
    have hr : Int.fract ((n : ℝ) + w) = w := by rw [Int.fract, hf]; ring
    rw [linZ, hf, hr]
  · have hf : ⌊(n : ℝ) + 1⌋ = n + 1 := by simp
    have hr : Int.fract ((n : ℝ) + 1) = 0 := by rw [Int.fract, hf]; push_cast; ring
    rw [linZ, hf, hr]
    push_cast; ring

lemma linZ_add_period (T : ZMod N → ℝ) (δ : ℝ) (m : ℤ) : linZ T (δ + m * N) = linZ T δ := by
  have e : δ + m * N = ((⌊δ⌋ + m * N : ℤ) : ℝ) + Int.fract δ := by
    rw [Int.fract]; push_cast; ring
  rw [e, linZ_int_add T _ (Int.fract_nonneg _) (Int.fract_lt_one _).le, linZ]
  simp

lemma linZ_neg {T : ZMod N → ℝ} (hT : ∀ z, T (-z) = T z) (δ : ℝ) : linZ T (-δ) = linZ T δ := by
  have e : -δ = ((-⌊δ⌋ - 1 : ℤ) : ℝ) + (1 - Int.fract δ) := by
    rw [Int.fract]; push_cast; ring
  rw [e, linZ_int_add T _ (by linarith [Int.fract_lt_one δ]) (by linarith [Int.fract_nonneg δ]),
    linZ]
  have h1 : T (((-⌊δ⌋ - 1 : ℤ) : ZMod N)) = T ((⌊δ⌋ : ℤ) + 1) := by
    rw [← hT]; congr 1; push_cast; ring
  have h2 : T (((-⌊δ⌋ - 1 : ℤ) : ZMod N) + 1) = T (⌊δ⌋ : ℤ) := by
    rw [← hT]; congr 1; push_cast; ring
  rw [h1, h2]; ring

lemma linZ_add (T S : ZMod N → ℝ) (δ : ℝ) :
    linZ (fun z => T z + S z) δ = linZ T δ + linZ S δ := by
  simp only [linZ]; ring

lemma linZ_sub (T S : ZMod N → ℝ) (δ : ℝ) :
    linZ (fun z => T z - S z) δ = linZ T δ - linZ S δ := by
  simp only [linZ]; ring

/-- The rounded integrand. -/
noncomputable def rounded (T : ZMod N → ℝ) (φ ψ t : ℝ) : ℝ :=
  T ((⌊φ + t⌋ : ℤ) - (⌊ψ + t⌋ : ℤ))

lemma intervalIntegrable_rounded [NeZero N] (T : ZMod N → ℝ) (φ ψ a b : ℝ) :
    IntervalIntegrable (rounded T φ ψ) volume a b := by
  have hm : Measurable (rounded T φ ψ) := by
    have h1 (φ : ℝ) : Measurable fun t : ℝ => (⌊φ + t⌋ : ℤ) :=
      Int.measurable_floor.comp (measurable_const_add φ)
    have h2 : Measurable fun p : ℤ × ℤ => T ((p.1 : ZMod N) - p.2) := measurable_of_countable _
    exact h2.comp ((h1 φ).prodMk (h1 ψ))
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, |T z| ≤ C :=
    ⟨∑ z, |T z|, fun z => single_le_sum (f := fun z => |T z|) (fun _ _ => abs_nonneg _)
      (mem_univ z)⟩
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hm.aestronglyMeasurable
    (ae_of_all _ fun t => hC _)

/-- **Random rounding formula.** -/
theorem integral_rounded [NeZero N] (T : ZMod N → ℝ) (φ ψ : ℝ) :
    ∫ t in (0 : ℝ)..1, rounded T φ ψ t = linZ T (φ - ψ) := by
  have hp : Function.Periodic (rounded T φ ψ) 1 := by
    intro t
    simp only [rounded, ← add_assoc, Int.floor_add_one]
    push_cast
    congr 1; ring
  have h1 := hp.intervalIntegral_add_eq (-ψ) 0
  rw [zero_add] at h1
  rw [← h1, show -ψ + 1 = 1 - ψ by ring]
  have h2 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1) (rounded T φ ψ) ψ
  rw [zero_sub] at h2
  rw [← h2]
  set n := ⌊φ - ψ⌋ with hn
  set w := Int.fract (φ - ψ) with hw
  have hw0 : 0 ≤ w := Int.fract_nonneg _
  have hw1 : w < 1 := Int.fract_lt_one _
  have hδ : φ - ψ = n + w := (Int.floor_add_fract _).symm
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      rounded T φ ψ (t - ψ) = T (((n + ⌊w + t⌋ : ℤ)) : ZMod N) := by
    intro t ht
    have e1 : ⌊φ + (t - ψ)⌋ = n + ⌊w + t⌋ := by
      rw [show φ + (t - ψ) = (n : ℝ) + (w + t) by linarith, Int.floor_intCast_add]
    have e2 : ⌊ψ + (t - ψ)⌋ = 0 := by
      rw [show ψ + (t - ψ) = t by ring]; exact Int.floor_eq_zero_iff.2 ⟨ht.1.le, ht.2⟩
    rw [rounded, e1, e2]; simp
  have hi (a b : ℝ) : IntervalIntegrable (fun t => rounded T φ ψ (t - ψ)) volume a b := by
    simpa using (intervalIntegrable_rounded T φ ψ (a - ψ) (b - ψ)).comp_sub_right ψ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - w)) (hi (1 - w) 1)]
  have a1 : ∫ t in (0 : ℝ)..(1 - w), rounded T φ ψ (t - ψ) = ∫ _ in (0 : ℝ)..(1 - w), T n := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ 1 - w := by simp [ae_iff]
    filter_upwards [this] with t ht htm
    rw [Set.uIoc_of_le (by linarith)] at htm
    have hlt : t < 1 - w := lt_of_le_of_ne htm.2 ht
    rw [hval t ⟨htm.1, by linarith⟩, Int.floor_eq_zero_iff.2 ⟨by linarith [htm.1], by linarith⟩]
    simp
  have a2 : ∫ t in (1 - w)..1, rounded T φ ψ (t - ψ) = ∫ _ in (1 - w)..1, T (n + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with t ht htm
    rw [Set.uIoc_of_le (by linarith)] at htm
    have hlt : t < 1 := lt_of_le_of_ne htm.2 ht
    have hf : ⌊w + t⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [htm.1]
    rw [hval t ⟨by linarith [htm.1], hlt⟩, hf]
    simp
  rw [a1, a2, linZ, ← hn, ← hw]
  simp

section PSD

variable {X ι R : Type*} [Fintype ι] [Fintype R] [NeZero N]

/-- A sum-of-squares certificate makes every weighted rounded kernel positive semidefinite. -/
theorem psd_of_certificate {T : ι → ι → ZMod N → ℝ} {d : R → ℝ} (hd : ∀ r, 0 ≤ d r)
    {g : R → ι → ZMod N → ℝ}
    (h : ∀ i j z, T i j z = ∑ r, d r * ∑ s : ZMod N, g r i (s + z) * g r j s)
    (w : X → ι → ℝ) (n : X → ι → ZMod N) :
    IsPSDKernel fun y z => ∑ i, ∑ j, w y i * w z j * T i j (n y i - n z j) := by
  have key : IsPSDKernel fun y z : X => ∑ r, d r * ∑ s : ZMod N,
      (∑ i, w y i * g r i (s + n y i)) * (∑ j, w z j * g r j (s + n z j)) :=
    IsPSDKernel.finsetSum _ fun r _ => (IsPSDKernel.finsetSum _ fun s _ =>
      IsPSDKernel.rankOne fun y => ∑ i, w y i * g r i (s + n y i)).const_mul (hd r)
  refine key.congr fun y z => ?_
  have e (i j : ι) : T i j (n y i - n z j) =
      ∑ r, d r * ∑ s : ZMod N, g r i (s + n y i) * g r j (s + n z j) := by
    rw [h]
    refine sum_congr rfl fun r _ => ?_
    congr 1
    refine (Equiv.sum_comp (Equiv.addRight (n z j))
      fun s => g r i (s + (n y i - n z j)) * g r j s).symm.trans (sum_congr rfl fun s _ => ?_)
    simp only [Equiv.coe_addRight]
    congr 2
    ring
  calc _ = ∑ i, ∑ j, ∑ r, ∑ s : ZMod N,
        w y i * w z j * (d r * (g r i (s + n y i) * g r j (s + n z j))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [e, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum, mul_sum]
    _ = ∑ i, ∑ r, ∑ j, ∑ s : ZMod N,
        w y i * w z j * (d r * (g r i (s + n y i) * g r j (s + n z j))) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s : ZMod N,
        w y i * w z j * (d r * (g r i (s + n y i) * g r j (s + n z j))) := sum_comm
    _ = ∑ r, ∑ i, ∑ s : ZMod N, ∑ j,
        w y i * w z j * (d r * (g r i (s + n y i) * g r j (s + n z j))) :=
        sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ r, ∑ s : ZMod N, ∑ i, ∑ j,
        w y i * w z j * (d r * (g r i (s + n y i) * g r j (s + n z j))) :=
        sum_congr rfl fun r _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring

/-- The interpolated kernel of a certified table is positive semidefinite. -/
theorem psd_linZ {T : ι → ι → ZMod N → ℝ} {d : R → ℝ} (hd : ∀ r, 0 ≤ d r)
    {g : R → ι → ZMod N → ℝ}
    (h : ∀ i j z, T i j z = ∑ r, d r * ∑ s : ZMod N, g r i (s + z) * g r j s)
    (w : X → ι → ℝ) (φ : X → ι → ℝ) :
    IsPSDKernel fun y z => ∑ i, ∑ j, w y i * w z j * linZ (T i j) (φ y i - φ z j) := by
  have hi (y z : X) (i j : ι) : IntervalIntegrable
      (fun t => w y i * w z j * rounded (T i j) (φ y i) (φ z j) t) volume 0 1 :=
    (intervalIntegrable_rounded _ _ _ _ _).const_mul _
  have hsum (y z : X) (i : ι) : IntervalIntegrable
      (fun t => ∑ j, w y i * w z j * rounded (T i j) (φ y i) (φ z j) t) volume 0 1 := by
    have := IntervalIntegrable.sum univ fun j _ => hi y z i j
    convert this using 1
    ext t; simp
  have hsum' (y z : X) : IntervalIntegrable
      (fun t => ∑ i, ∑ j, w y i * w z j * rounded (T i j) (φ y i) (φ z j) t) volume 0 1 := by
    have := IntervalIntegrable.sum univ fun i _ => hsum y z i
    convert this using 1
    ext t; simp
  refine (IsPSDKernel.intervalIntegral (fun t => psd_of_certificate hd h w
    fun y i => ((⌊φ y i + t⌋ : ℤ) : ZMod N)) hsum').congr fun y z => ?_
  have := intervalIntegral.integral_finsetSum (μ := volume) (s := univ) fun i _ => hsum y z i
  refine Eq.trans ?_ this.symm
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => hi y z i j]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_rounded]

end PSD

end FejesToth
