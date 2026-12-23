module

public import FejesToth.CertificateCheck
public import FejesToth.Rounding
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positivity of the three-point kernel

For every unit vector `x`, `kernel x` is a positive semidefinite kernel on `ℝ³`.

* `min p q = ∫₀¹ 𝟙[t < p] 𝟙[t < q] dt` handles the even and odd parts of the Brownian bridge;
* the angular interpolation is an average over random roundings (`Rounding.lean`);
* the resulting `ZMod 16`-circulant matrices for `V`, `C + R`, `C - R` are sums of squares by the
  integer certificates (`CertificateCheck.lean`).
-/

@[expose] public section

open MeasureTheory Finset

namespace FejesToth

/-! ### Tables as functions on `ZMod 16` -/

/-- A table row extended evenly to `ZMod 16`. -/
noncomputable def ext (T : ℕ → ℤ) (z : ZMod 16) : ℝ := T (cyc z)

lemma cyc_neg : ∀ z : ZMod 16, cyc (-z) = cyc z := by decide

lemma ext_neg (T : ℕ → ℤ) (z : ZMod 16) : ext T (-z) = ext T z := by rw [ext, cyc_neg, ext]

lemma cyc_natCast : ∀ k < 9, cyc ((k : ℕ) : ZMod 16) = k := by decide

/-- The interpolation of a table row is the periodic interpolation of its even extension. -/
lemma lin_eq_linZ (T : ℕ → ℤ) {d : ℝ} (h0 : 0 ≤ d) (h8 : d ≤ 8) : lin T d = linZ (ext T) d := by
  obtain ⟨k, hk, w, hw0, hw1, rfl⟩ := exists_cell (n := 8) (by norm_num) h0 (by exact_mod_cast h8)
  have h := linZ_int_add (ext T) (k : ℤ) hw0 hw1
  have e : (((k : ℤ) : ZMod 16) + 1) = ((k + 1 : ℕ) : ZMod 16) := by push_cast; ring
  rw [e, Int.cast_natCast, Int.cast_natCast] at h
  rw [lin_cell T hk hw0 hw1, h, ext, ext, cyc_natCast k (by omega), cyc_natCast (k + 1) (by omega)]

/-- `d ∈ [0, 8]` is the circular distance (period `16`) of the angular coordinates `φ, ψ`. -/
def CircDist (d φ ψ : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 8 ∧ ∃ m : ℤ, φ - ψ = d + m * 16 ∨ φ - ψ = -d + m * 16

lemma lin_circDist (T : ℕ → ℤ) {d φ ψ : ℝ} (h : CircDist d φ ψ) :
    lin T d = linZ (ext T) (φ - ψ) := by
  obtain ⟨h0, h8, m, hm⟩ := h
  have hp := linZ_add_period (ext T)
  push_cast at hp
  rcases hm with hm | hm
  · rw [hm, hp, lin_eq_linZ T h0 h8]
  · rw [hm, hp, linZ_neg (ext_neg T), lin_eq_linZ T h0 h8]

/-- The angular shift of a folded cell. -/
noncomputable def shift (i : ℕ) : ℝ := if i ≤ 1 then 0 else 8

lemma lin_turn (T : ℕ → ℤ) (i j : ℕ) {d φ ψ : ℝ} (h : CircDist d φ ψ) :
    lin T (turn i j d) = linZ (ext T) ((φ + shift i) - (ψ + shift j)) := by
  obtain ⟨h0, h8, m, hm⟩ := h
  refine lin_circDist T ?_
  unfold turn shift
  by_cases hi : i ≤ 1 <;> by_cases hj : j ≤ 1 <;>
    simp only [hi, hj, ite_true, ite_false, iff_true, iff_false, not_true_eq_false]
  · exact ⟨h0, h8, m, by simpa using hm⟩
  · refine ⟨by linarith, by linarith, ?_⟩
    rcases hm with hm | hm
    · exact ⟨m, Or.inr (by linarith)⟩
    · exact ⟨m - 1, Or.inl (by push_cast; linarith)⟩
  · refine ⟨by linarith, by linarith, ?_⟩
    rcases hm with hm | hm
    · exact ⟨m + 1, Or.inr (by push_cast; linarith)⟩
    · exact ⟨m, Or.inl (by linarith)⟩
  · refine ⟨h0, h8, m, ?_⟩
    rcases hm with hm | hm
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-! ### Certificates over `ℝ` -/

private lemma cert_real {n : ℕ} {T : ℕ → ℕ → ZMod 16 → ℤ} {m : ℕ} {den : ℤ} (hden : 0 < den)
    {wt : List ℤ} {vec : List (List (List ℤ))}
    (h : ∀ i < m, ∀ j < m, ∀ z : ZMod 16, den * T i j z =
      ∑ r : Fin n, wt.getD r 0 * ∑ s : ZMod 16, vecAt vec r i (s + z) * vecAt vec r j s)
    {i j : ℕ} (hi : i < m) (hj : j < m) (z : ZMod 16) :
    (T i j z : ℝ) = ∑ r : Fin n, ((wt.getD r 0 : ℤ) : ℝ) / den *
      ∑ s : ZMod 16, (vecAt vec r i (s + z) : ℝ) * vecAt vec r j s := by
  have h' : (den : ℝ) * T i j z = ∑ r : Fin n, ((wt.getD r 0 : ℤ) : ℝ) *
      ∑ s : ZMod 16, (vecAt vec r i (s + z) : ℝ) * vecAt vec r j s := by
    exact_mod_cast h i hi j hj z
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  rw [eq_comm, ← mul_right_inj' hd, h', mul_sum]
  refine sum_congr rfl fun r _ => ?_
  field_simp

lemma lay_lt {i : ℕ} (hi : i < 4) : lay i < 2 := by unfold lay; split_ifs <;> omega

variable {X : Type*}

/-- Positivity of the interpolated mean table. -/
theorem psd_V (w : X → Fin 5 → ℝ) (φ : X → Fin 5 → ℝ) :
    IsPSDKernel fun y z => ∑ i : Fin 5, ∑ j : Fin 5, w y i * w z j *
      linZ (ext (tabV i j)) (φ y i - φ z j) :=
  psd_linZ (d := fun r : Fin 23 => ((wtV.getD r 0 : ℤ) : ℝ) / denV)
    (g := fun (r : Fin 23) (i : Fin 5) z => (vecAt vecV r i z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtV_nonneg r) (by norm_num [denV]))
    (fun i j z => cert_real (T := fun i j z => tabV i j (cyc z)) (by norm_num [denV])
      checkV i.2 j.2 z) w φ

/-- Positivity of the interpolated even layer table `C + R`, over the four folded cells. -/
theorem psd_P (w : X → Fin 4 → ℝ) (φ : X → Fin 4 → ℝ) :
    IsPSDKernel fun y z => ∑ i : Fin 4, ∑ j : Fin 4, w y i * w z j *
      linZ (fun z => ext (tabC (lay i) (lay j)) z + ext (tabR (lay i) (lay j)) z)
        (φ y i - φ z j) :=
  psd_linZ (d := fun r : Fin 27 => ((wtP.getD r 0 : ℤ) : ℝ) / denP)
    (g := fun r (i : Fin 4) z => (vecAt vecP r (lay i) z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtP_nonneg r) (by norm_num [denP]))
    (fun i j z => by
      have := cert_real (T := fun i j z => tabC i j (cyc z) + tabR i j (cyc z))
        (by norm_num [denP]) checkP (lay_lt i.2) (lay_lt j.2) z
      push_cast at this
      exact this) w φ

/-- Positivity of the interpolated odd layer table `C - R`, over the four folded cells. -/
theorem psd_M (w : X → Fin 4 → ℝ) (φ : X → Fin 4 → ℝ) :
    IsPSDKernel fun y z => ∑ i : Fin 4, ∑ j : Fin 4, w y i * w z j *
      linZ (fun z => ext (tabC (lay i) (lay j)) z - ext (tabR (lay i) (lay j)) z)
        (φ y i - φ z j) :=
  psd_linZ (d := fun r : Fin 27 => ((wtM.getD r 0 : ℤ) : ℝ) / denM)
    (g := fun r (i : Fin 4) z => (vecAt vecM r (lay i) z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtM_nonneg r) (by norm_num [denM]))
    (fun i j z => by
      have := cert_real (T := fun i j z => tabC i j (cyc z) - tabR i j (cyc z))
        (by norm_num [denM]) checkM (lay_lt i.2) (lay_lt j.2) z
      push_cast at this
      exact this) w φ

/-- The circulant matrix of `V` is positive semidefinite. -/
theorem circ_V (w : X → Fin 5 → ℝ) (n : X → Fin 5 → ZMod 16) :
    IsPSDKernel fun y z => ∑ i : Fin 5, ∑ j : Fin 5, w y i * w z j *
      (tabV i j (cyc (n y i - n z j)) : ℝ) :=
  psd_of_certificate (T := fun (i j : Fin 5) z => (tabV i j (cyc z) : ℝ))
    (d := fun r : Fin 23 => ((wtV.getD r 0 : ℤ) : ℝ) / denV)
    (g := fun (r : Fin 23) (i : Fin 5) z => (vecAt vecV r i z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtV_nonneg r) (by norm_num [denV]))
    (fun i j z => cert_real (T := fun i j z => tabV i j (cyc z)) (by norm_num [denV])
      checkV i.2 j.2 z) w n

/-- The circulant matrix of `C + R` is positive semidefinite. -/
theorem circ_P (w : X → Fin 2 → ℝ) (n : X → Fin 2 → ZMod 16) :
    IsPSDKernel fun y z => ∑ i : Fin 2, ∑ j : Fin 2, w y i * w z j *
      ((tabC i j (cyc (n y i - n z j)) + tabR i j (cyc (n y i - n z j)) : ℤ) : ℝ) :=
  psd_of_certificate
    (T := fun (i j : Fin 2) z => ((tabC i j (cyc z) + tabR i j (cyc z) : ℤ) : ℝ))
    (d := fun r : Fin 27 => ((wtP.getD r 0 : ℤ) : ℝ) / denP)
    (g := fun (r : Fin 27) (i : Fin 2) z => (vecAt vecP r i z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtP_nonneg r) (by norm_num [denP]))
    (fun i j z => cert_real (T := fun i j z => tabC i j (cyc z) + tabR i j (cyc z))
      (by norm_num [denP]) checkP i.2 j.2 z) w n

/-- The circulant matrix of `C - R` is positive semidefinite. -/
theorem circ_M (w : X → Fin 2 → ℝ) (n : X → Fin 2 → ZMod 16) :
    IsPSDKernel fun y z => ∑ i : Fin 2, ∑ j : Fin 2, w y i * w z j *
      ((tabC i j (cyc (n y i - n z j)) - tabR i j (cyc (n y i - n z j)) : ℤ) : ℝ) :=
  psd_of_certificate
    (T := fun (i j : Fin 2) z => ((tabC i j (cyc z) - tabR i j (cyc z) : ℤ) : ℝ))
    (d := fun r : Fin 27 => ((wtM.getD r 0 : ℤ) : ℝ) / denM)
    (g := fun (r : Fin 27) (i : Fin 2) z => (vecAt vecM r i z : ℝ))
    (fun r => div_nonneg (by exact_mod_cast wtM_nonneg r) (by norm_num [denM]))
    (fun i j z => cert_real (T := fun i j z => tabC i j (cyc z) - tabR i j (cyc z))
      (by norm_num [denM]) checkM i.2 j.2 z) w n

/-! ### The Brownian bridge -/

/-- The indicator feature of Brownian motion. -/
noncomputable def ind (p t : ℝ) : ℝ := if t < p then 1 else 0

lemma intervalIntegrable_ind_mul (p q a b : ℝ) :
    IntervalIntegrable (fun t => ind p t * ind q t) volume a b := by
  have hm (p : ℝ) : Measurable (ind p) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    ((hm p).mul (hm q)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  unfold ind
  split_ifs <;> simp

lemma integral_ind {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∫ t in (0 : ℝ)..1, ind p t = p := by
  have h : (fun t => ind p t) = (Set.Iio p).indicator fun _ => (1 : ℝ) := by
    ext t; simp [ind, Set.indicator]
  rw [h, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have : (Set.Iio p ∩ Set.Ioc 0 1 : Set ℝ) =ᵐ[volume] Set.Ioc 0 p := by
    have hne : ∀ᵐ t : ℝ, t ≠ p := by simp [ae_iff]
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hne] with t ht
    change (t < p ∧ 0 < t ∧ t ≤ 1) ↔ (0 < t ∧ t ≤ p)
    exact ⟨fun h => ⟨h.2.1, h.1.le⟩, fun h => ⟨lt_of_le_of_ne h.2 ht, h.1, h.2.trans h1⟩⟩
  rw [Measure.restrict_congr_set this]
  simp [h0]

lemma integral_ind_mul {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) :
    ∫ t in (0 : ℝ)..1, ind p t * ind q t = min p q := by
  have h : (fun t => ind p t * ind q t) = ind (min p q) := by
    ext t
    by_cases h1 : t < p <;> by_cases h2 : t < q <;> simp [ind, h1, h2]
  rw [h]
  exact integral_ind (le_min hp0 hq0) ((min_le_left _ _).trans hp1)

/-- Even folded coordinate. -/
noncomputable def evn (p : ℝ) : ℝ := min p (1 - p)

/-- Sign of the half of `[0, 1]`. -/
noncomputable def half (p : ℝ) : ℝ := if p ≤ 1 / 2 then 1 else -1

lemma evn_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ evn p ∧ evn p ≤ 1 / 2 := by
  refine ⟨le_min h0 (by linarith), ?_⟩
  rcases le_total p (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The even/odd decomposition of the bridge covariance under time reversal. -/
lemma br_split (p q c r : ℝ) :
    br p q * c + br p (1 - q) * r = 1 / 2 * (min (evn p) (evn q) * (c + r) +
      half p * half q * (min (evn p) (evn q) - 2 * (evn p * evn q)) * (c - r)) := by
  have lo {p : ℝ} (h : p ≤ 1 / 2) : evn p = p ∧ half p = 1 :=
    ⟨min_eq_left (by linarith), by simp only [half, h, ite_true]⟩
  have hi {p : ℝ} (h : 1 / 2 < p) : evn p = 1 - p ∧ half p = -1 :=
    ⟨min_eq_right (by linarith), by simp only [half, h.not_ge, ite_false]⟩
  unfold br
  rcases le_or_gt p (1 / 2) with h1 | h1 <;> rcases le_or_gt q (1 / 2) with h2 | h2
  · rw [(lo h1).1, (lo h1).2, (lo h2).1, (lo h2).2, min_eq_left (by linarith : p ≤ 1 - q)]
    ring
  · rw [(lo h1).1, (lo h1).2, (hi h2).1, (hi h2).2, min_eq_left (by linarith : p ≤ q)]
    ring
  · have e : min p (1 - q) = min (1 - p) q + p - q := by
      rcases le_total p (1 - q) with h | h
      · rw [min_eq_left h, min_eq_right (by linarith)]; ring
      · rw [min_eq_right h, min_eq_left (by linarith)]; ring
    rw [(hi h1).1, (hi h1).2, (lo h2).1, (lo h2).2, min_eq_right (by linarith : q ≤ p), e]
    ring
  · have e : min p q = min (1 - p) (1 - q) + p + q - 1 := by
      rcases le_total p q with h | h
      · rw [min_eq_left h, min_eq_right (by linarith)]; ring
      · rw [min_eq_right h, min_eq_left (by linarith)]; ring
    rw [(hi h1).1, (hi h1).2, (hi h2).1, (hi h2).2, min_eq_right (by linarith : 1 - q ≤ p), e]
    ring

/-- Averaging the weights of a positive semidefinite family. -/
theorem psd_integral_weights {ι : Type*} [Fintype ι] {L : ι → ι → X → X → ℝ}
    (h : ∀ w : X → ι → ℝ, IsPSDKernel fun y z => ∑ i, ∑ j, w y i * w z j * L i j y z)
    (f : X → ι → ℝ → ℝ)
    (hi : ∀ y z i j, IntervalIntegrable (fun t => f y i t * f z j t) volume 0 1) :
    IsPSDKernel fun y z => ∑ i, ∑ j, (∫ t in (0 : ℝ)..1, f y i t * f z j t) * L i j y z := by
  have h1 (y z : X) (i j : ι) :
      IntervalIntegrable (fun t => f y i t * f z j t * L i j y z) volume 0 1 :=
    (hi y z i j).mul_const _
  have h2 (y z : X) (i : ι) :
      IntervalIntegrable (fun t => ∑ j, f y i t * f z j t * L i j y z) volume 0 1 := by
    have := IntervalIntegrable.sum univ fun j _ => h1 y z i j
    convert this using 1
    ext t; simp
  have h3 (y z : X) :
      IntervalIntegrable (fun t => ∑ i, ∑ j, f y i t * f z j t * L i j y z) volume 0 1 := by
    have := IntervalIntegrable.sum univ fun i _ => h2 y z i
    convert this using 1
    ext t; simp
  refine (IsPSDKernel.intervalIntegral (fun t => h fun y i => f y i t) h3).congr fun y z => ?_
  refine Eq.trans ?_
    (intervalIntegral.integral_finsetSum (μ := volume) (s := univ) fun i _ => h2 y z i).symm
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => h1 y z i j]
  exact sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const _ _).symm

/-- The feature of the half-length Brownian bridge. -/
noncomputable def bridgeFeat (p t : ℝ) : ℝ := ind p t - 2 * p * ind (1 / 2) t

lemma bridgeFeat_mul (p q t : ℝ) : bridgeFeat p t * bridgeFeat q t =
    ind p t * ind q t - 2 * q * (ind p t * ind (1 / 2) t) - 2 * p * (ind (1 / 2) t * ind q t) +
      4 * p * q * (ind (1 / 2) t * ind (1 / 2) t) := by
  unfold bridgeFeat; ring

lemma intervalIntegrable_bridgeFeat (p q : ℝ) :
    IntervalIntegrable (fun t => bridgeFeat p t * bridgeFeat q t) volume 0 1 := by
  simp only [bridgeFeat_mul]
  have h := fun p q => intervalIntegrable_ind_mul p q 0 1
  exact (((h _ _).sub ((h _ _).const_mul _)).sub ((h _ _).const_mul _)).add ((h _ _).const_mul _)

lemma integral_bridgeFeat {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 2) (hq : 0 ≤ q ∧ q ≤ 1 / 2) :
    ∫ t in (0 : ℝ)..1, bridgeFeat p t * bridgeFeat q t = min p q - 2 * (p * q) := by
  simp only [bridgeFeat_mul]
  have h := fun p q => intervalIntegrable_ind_mul p q 0 1
  rw [intervalIntegral.integral_add
      (((h _ _).sub ((h _ _).const_mul _)).sub ((h _ _).const_mul _)) ((h _ _).const_mul _),
    intervalIntegral.integral_sub ((h _ _).sub ((h _ _).const_mul _)) ((h _ _).const_mul _),
    intervalIntegral.integral_sub (h _ _) ((h _ _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_ind_mul hp.1 (by linarith) hq.1, integral_ind_mul hp.1 (by linarith) (by norm_num),
    integral_ind_mul (by norm_num) (by norm_num) hq.1,
    integral_ind_mul (by norm_num) (by norm_num) (by norm_num), min_eq_left hp.2,
    min_eq_right hq.2, min_self]
  ring

/-! ### Positivity in angular coordinates -/

section Angular

variable (a φ : X → ℝ) (d : X → X → ℝ)

/-- Positivity of the mean part. -/
theorem psd_meanPart (hd : ∀ y z, CircDist (d y z) (φ y) (φ z)) :
    IsPSDKernel fun y z => meanPart (a y) (a z) (d y z) := by
  refine (psd_V (fun y i => hat (a y - (i : ℕ))) fun y _ => φ y).congr fun y z => ?_
  rw [meanPart, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range]
  exact sum_congr rfl fun j _ => by rw [lin_circDist _ (hd y z)]

/-- Positivity of the bridge part: the exact factorization
`br(U, S) C + br(U, 1 - S) R = cov₊ (C + R) + cov₋ (C - R)`. -/
theorem psd_bridgePart (hd : ∀ y z, CircDist (d y z) (φ y) (φ z)) :
    IsPSDKernel fun y z => bridgePart (a y) (a z) (d y z) := by
  let e : X → Fin 4 → ℝ := fun y i => evn (loc i (a y))
  let s : X → Fin 4 → ℝ := fun y i => sgnL i * half (loc i (a y))
  let ψ : X → Fin 4 → ℝ := fun y i => φ y + shift i
  have he (y : X) (i : Fin 4) : 0 ≤ e y i ∧ e y i ≤ 1 / 2 :=
    evn_mem (loc_mem i (a y)).1 (loc_mem i (a y)).2
  have hP := psd_integral_weights (fun w => psd_P w ψ) (fun y i t => sgnL i * ind (e y i) t)
    fun y z i j => by
      convert (intervalIntegrable_ind_mul (e y i) (e z j) 0 1).const_mul (sgnL i * sgnL j) using 1
      ext t; ring
  have hM := psd_integral_weights (fun w => psd_M w ψ) (fun y i t => s y i * bridgeFeat (e y i) t)
    fun y z i j => by
      convert (intervalIntegrable_bridgeFeat (e y i) (e z j)).const_mul (s y i * s z j) using 1
      ext t; ring
  refine ((hP.add hM).const_mul (a := 1 / 8) (by norm_num)).congr fun y z => ?_
  rw [bridgePart, sum_range, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have i1 : ∫ t in (0 : ℝ)..1, sgnL i * ind (e y i) t * (sgnL j * ind (e z j) t) =
      sgnL i * sgnL j * min (e y i) (e z j) := by
    rw [← integral_ind_mul (he y i).1 (by linarith [(he y i).2]) (he z j).1,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have i2 : ∫ t in (0 : ℝ)..1, s y i * bridgeFeat (e y i) t * (s z j * bridgeFeat (e z j) t) =
      s y i * s z j * (min (e y i) (e z j) - 2 * (e y i * e z j)) := by
    rw [← integral_bridgeFeat (he y i) (he z j), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [i1, i2, linZ_add, linZ_sub, lin_turn _ _ _ (hd y z), lin_turn _ _ _ (hd y z),
    br_split]
  simp only [e, s, ψ]
  ring

/-- Positivity of the kernel in angular coordinates. -/
theorem psd_cellK (hd : ∀ y z, CircDist (d y z) (φ y) (φ z)) :
    IsPSDKernel fun y z => cellK (a y) (a z) (d y z) :=
  ((psd_meanPart a φ d hd).add (psd_bridgePart a φ d hd)).const_mul (by positivity)

end Angular

/-! ### Positivity on the sphere -/

lemma exists_circDist (φ ψ : ℝ) : ∃ d, CircDist d φ ψ := by
  have h := abs_sub_round ((φ - ψ) / 16)
  set m := round ((φ - ψ) / 16)
  have h' : |φ - ψ - m * 16| ≤ 8 := by
    have e : φ - ψ - m * 16 = 16 * ((φ - ψ) / 16 - m) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  refine ⟨_, abs_nonneg _, h', m, ?_⟩
  rcases abs_choice (φ - ψ - m * 16) with h | h <;> rw [h]
  · left; ring
  · right; ring

/-- Two nonzero complex numbers: their angle is the circular distance of their arguments. -/
lemma circDist_arg {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    CircDist (InnerProductGeometry.angle p q / (Real.pi / 8)) (p.arg / (Real.pi / 8))
      (q.arg / (Real.pi / 8)) := by
  have hpi := Real.pi_pos
  refine ⟨div_nonneg (InnerProductGeometry.angle_nonneg _ _) (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [InnerProductGeometry.angle_le_pi p q]
  · have h := Complex.arg_div_coe_angle hp hq
    rw [← Real.Angle.coe_sub, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
    obtain ⟨k, hk⟩ := h
    have hk' : p.arg - q.arg = (p / q).arg - 2 * Real.pi * k := by linarith
    refine ⟨-k, ?_⟩
    rw [Complex.angle_eq_abs_arg hp hq, ← sub_div, hk']
    rcases abs_choice (p / q).arg with h | h <;> rw [h]
    · left; push_cast; field_simp; ring
    · right; push_cast; field_simp; ring

lemma exists_basis {x : E3} (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = x := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => x) := by
    refine ⟨fun _ => hx, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

/-- Complex coordinate on the plane spanned by the last two vectors of a frame. -/
noncomputable def toC (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) : ℂ :=
  ⟨inner ℝ (b 1) v, inner ℝ (b 2) v⟩

lemma inner_toC (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (w : E3)
    (hv : (inner ℝ (b 0) v : ℝ) = 0) : (inner ℝ (toC b v) (toC b w) : ℝ) = inner ℝ v w := by
  rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three, real_inner_comm (b 0) v, hv, Complex.inner]
  simp only [toC, Complex.mul_re, Complex.conj_re, Complex.conj_im, real_inner_comm v]
  ring

lemma norm_toC (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3}
    (hv : (inner ℝ (b 0) v : ℝ) = 0) : ‖toC b v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_toC b v hv, ← norm_eq_sqrt_real_inner]

lemma inner_proj {x : E3} (hx : ‖x‖ = 1) (y : E3) : (inner ℝ x (proj x y) : ℝ) = 0 := by
  simp [proj, inner_smul_right, inner_sub_right, hx]

lemma side_eq_zero_of_proj {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : proj x y = 0) :
    side x y = 0 := by
  have h1 : y = (inner ℝ x y : ℝ) • x := by
    have hs : sg (inner ℝ x y) ≠ 0 := by unfold sg; split_ifs <;> norm_num
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hs)
  have h2 : |(inner ℝ x y : ℝ)| = 1 := by
    have := congrArg norm h1
    rw [norm_smul, hx, hy, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rw [side, lineAngle, h2, Real.arccos_one, zero_div]

/-- The kernel in angular coordinates about a frame with first vector `x`. -/
lemma kernel_angular {b : OrthonormalBasis (Fin 3) ℝ E3} {x y z : E3} (hb : b 0 = x)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ∃ d, CircDist d ((toC b (proj x y)).arg / (Real.pi / 8))
      ((toC b (proj x z)).arg / (Real.pi / 8)) ∧
      kernel x y z = cellK (side x y) (side x z) d := by
  have hy0 : (inner ℝ (b 0) (proj x y) : ℝ) = 0 := by rw [hb, inner_proj hx]
  have hz0 : (inner ℝ (b 0) (proj x z) : ℝ) = 0 := by rw [hb, inner_proj hx]
  have hdm := dihedral_mem x y z
  by_cases h1 : proj x y = 0
  · obtain ⟨d, hd⟩ := exists_circDist ((toC b (proj x y)).arg / (Real.pi / 8))
      ((toC b (proj x z)).arg / (Real.pi / 8))
    refine ⟨d, hd, ?_⟩
    rw [kernel, side_eq_zero_of_proj hx hy h1]
    exact cellK_zero_left _ hdm.1 hdm.2 hd.1 hd.2.1
  by_cases h2 : proj x z = 0
  · obtain ⟨d, hd⟩ := exists_circDist ((toC b (proj x y)).arg / (Real.pi / 8))
      ((toC b (proj x z)).arg / (Real.pi / 8))
    refine ⟨d, hd, ?_⟩
    rw [kernel, side_eq_zero_of_proj hx hz h2, cellK_comm, cellK_comm _ 0]
    exact cellK_zero_left _ hdm.1 hdm.2 hd.1 hd.2.1
  · have n1 : toC b (proj x y) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_toC b hy0]; exact norm_ne_zero_iff.2 h1
    have n2 : toC b (proj x z) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_toC b hz0]; exact norm_ne_zero_iff.2 h2
    refine ⟨_, circDist_arg n1 n2, ?_⟩
    rw [kernel, dihedral, InnerProductGeometry.angle, InnerProductGeometry.angle,
      inner_toC b _ hy0, norm_toC b hy0, norm_toC b hz0]

/-- **Positivity of the three-point kernel**: `K_x` is positive semidefinite on `S² × S²` for
every unit vector `x`. -/
theorem kernel_psd (x : S2) : IsPSDKernel fun y z : S2 => kernel x y z := by
  have hn (y : S2) : ‖(y : E3)‖ = 1 := by simp
  obtain ⟨b, hb⟩ := exists_basis (hn x)
  choose d hd hk using fun y z : S2 => kernel_angular hb (hn x) (hn y) (hn z)
  exact (psd_cellK (fun y : S2 => side x y)
    (fun y : S2 => (toC b (proj x y)).arg / (Real.pi / 8)) d hd).congr hk

end FejesToth
