module

public import FejesToth.DiscreteAsymptotic.FrameMin

/-!
# The optimal frame is close to a frame carrying almost all points

If almost all points of a family are close to the axes of a frame, with equal shares, and all points
are close to its coordinate circles, the same holds for an optimal frame.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.Discrete

lemma abs_inner_near {c v w : E3} (hc : ‖c‖ = 1) {s r : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ‖w - s • v‖ ≤ r) : |(inner ℝ c w : ℝ)| ≤ |(inner ℝ c v : ℝ)| + r ∧
      |(inner ℝ c v : ℝ)| ≤ |(inner ℝ c w : ℝ)| + r := by
  have h1 := (abs_real_inner_le_norm c (w - s • v)).trans_eq (by rw [hc, one_mul])
  rw [inner_sub_right, real_inner_smul_right] at h1
  have e : |s * (inner ℝ c v : ℝ)| = |(inner ℝ c v : ℝ)| := by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp
  have h2 := abs_sub_abs_le_abs_sub (inner ℝ c w : ℝ) (s * inner ℝ c v)
  have h3 := abs_sub_abs_le_abs_sub (s * inner ℝ c v : ℝ) (inner ℝ c w)
  rw [abs_sub_comm (s * inner ℝ c v : ℝ)] at h3
  rw [e] at h2 h3
  constructor <;> linarith

lemma norm_signed {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖w - s • v‖ ^ 2 = 2 - 2 * (s * inner ℝ v w) := by
  have h1 : ‖s • v‖ = 1 := by
    rw [norm_smul, hv]; rcases hs with rfl | rfl <;> simp
  rw [norm_sub_sq_real, hw, h1, real_inner_smul_right, real_inner_comm v w]; ring

lemma near_of_inner {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (h : 1 - r ^ 2 / 2 ≤ |(inner ℝ v w : ℝ)|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖w - s • v‖ ≤ r := by
  obtain ⟨s, hs, -, h1⟩ := sign_cases (inner ℝ v w : ℝ)
  refine ⟨s, hs, le_of_sq_le_sq ?_ hr⟩
  rw [norm_signed hv hw hs, h1]; linarith

lemma inner_of_near {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {r s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ‖w - s • v‖ ≤ r) : 1 - r ^ 2 / 2 ≤ |(inner ℝ v w : ℝ)| := by
  have h1 := norm_signed hv hw hs
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : s * inner ℝ v w ≤ |(inner ℝ v w : ℝ)| := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  linarith

lemma sum_sq_coord (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (hv : ‖v‖ = 1) :
    ∑ m, (inner ℝ (b m) v : ℝ) ^ 2 = 1 := by
  have h := b.sum_sq_norm_inner_right v
  rw [hv, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun m _ => by rw [Real.norm_eq_abs, sq_abs]

lemma one_le_sum_abs (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (hv : ‖v‖ = 1) :
    1 ≤ ∑ m, |(inner ℝ (b m) v : ℝ)| := by
  rw [← sum_sq_coord b hv]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 := inner_abs_le_one (b.norm_eq_one m) hv
  rw [← sq_abs]
  exact pow_le_of_le_one (abs_nonneg _) h1 two_ne_zero

/-- A unit vector with coordinate sum close to `1` is close to an axis. -/
lemma exists_axis (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (hv : ‖v‖ = 1) {κ : ℝ}
    (h0 : 0 < κ) (h1 : κ ≤ 1) (h : ∑ m, |(inner ℝ (b m) v : ℝ)| ≤ 1 + κ) :
    ∃ m, 1 - κ ≤ |(inner ℝ (b m) v : ℝ)| := by
  by_contra! hcon
  have h2 : ∑ m, (inner ℝ (b m) v : ℝ) ^ 2 ≤ (1 - κ) * ∑ m, |(inner ℝ (b m) v : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hcon m).le (abs_nonneg _)
  rw [sum_sq_coord b hv] at h2
  have h3 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1)
  nlinarith

/-- Two large coordinates of a unit vector agree. -/
lemma axis_unique (b : OrthonormalBasis (Fin 3) ℝ E3) {v : E3} (hv : ‖v‖ = 1) {m n : Fin 3}
    (h1 : 3 / 4 ≤ |(inner ℝ (b m) v : ℝ)|) (h2 : 3 / 4 ≤ |(inner ℝ (b n) v : ℝ)|) : m = n := by
  by_contra hmn
  have h3 := sum_sq_coord b hv
  have h4 : ∑ s ∈ {m, n}, (inner ℝ (b s) v : ℝ) ^ 2 ≤ ∑ s, (inner ℝ (b s) v : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair hmn, h3, ← sq_abs, ← sq_abs (inner ℝ (b n) v : ℝ)] at h4
  nlinarith

variable {M : ℕ}

open Classical in
/-- **Transfer to the optimal frame.** -/
theorem frame_near {x : Fin M → Sphere2} {b c : OrthonormalBasis (Fin 3) ℝ E3} {s t : ℝ}
    (hM : 0 < M) (hc : ∀ d : Fin 3 → E3, Orthonormal ℝ d → spread x c ≤ spread x d) (ht : 0 < t)
    (ht1 : t ≤ 1 / 1000) (hs : s = t ^ 2 / 70)
    (h1 : ∀ a, ∃ i, |(inner ℝ (b i) (x a : E3) : ℝ)| ≤ s)
    (h2 : ∀ i, (1 / 3 - s) * M ≤ ((Finset.univ.filter fun a =>
      1 - s ^ 2 / 2 ≤ |(inner ℝ (b i) (x a : E3) : ℝ)|).card : ℝ)) :
    (∀ a, ∃ i, |(inner ℝ (c i) (x a : E3) : ℝ)| ≤ 2 * t) ∧
    ∀ i, (1 / 3 - t) * M ≤ ((Finset.univ.filter fun a =>
      1 - 2 * t ^ 2 ≤ |(inner ℝ (c i) (x a : E3) : ℝ)|).card : ℝ) := by
  have hR : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0 : 0 < s := by rw [hs]; positivity
  have hst : s ≤ t := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 / 1000 := hst.trans ht1
  have hs2 : s ^ 2 ≤ 1 / 1000 := by nlinarith
  let P : Fin 3 → Finset (Fin M) := fun i => Finset.univ.filter fun a =>
    1 - s ^ 2 / 2 ≤ |(inner ℝ (b i) (x a : E3) : ℝ)|
  have hP {i a} : a ∈ P i ↔ 1 - s ^ 2 / 2 ≤ |(inner ℝ (b i) (x a : E3) : ℝ)| := by simp [P]
  have hbb {m i : Fin 3} (h : m ≠ i) : (inner ℝ (b m) (b i) : ℝ) = 0 := by
    rw [orthonormal_iff_ite.1 b.orthonormal]; exact ite_eq_right h
  -- the frame `b`
  have u1 : spread x b ≤ (1 + 8 * s) * M := by
    have k1 (a : Fin M) : ∑ m, |(inner ℝ (b m) (x a : E3) : ℝ)| ≤
        3 + 2 * s - 2 * ∑ i, if a ∈ P i then (1 : ℝ) else 0 := by
      have k0 (m) : |(inner ℝ (b m) (x a : E3) : ℝ)| ≤ 1 :=
        inner_abs_le_one (b.norm_eq_one m) (norm_coe _)
      by_cases h3 : ∃ i, a ∈ P i
      · obtain ⟨i, hi⟩ := h3
        obtain ⟨σ, hσ, h4⟩ := near_of_inner (b.norm_eq_one i) (norm_coe (x a)) hs0.le (hP.1 hi)
        have h5 {m} (hm : m ≠ i) : |(inner ℝ (b m) (x a : E3) : ℝ)| ≤ s := by
          have := (abs_inner_near (b.norm_eq_one m) hσ h4).1
          rwa [hbb hm, abs_zero, zero_add] at this
        have h6 : ∑ i', (if a ∈ P i' then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i (fun m _ hm => ite_eq_right fun h7 => by
            linarith [hP.1 h7, h5 hm]) fun h7 => absurd (Finset.mem_univ i) h7, ite_eq_left hi]
        have h7 : ∑ m, |(inner ℝ (b m) (x a : E3) : ℝ)| ≤ ∑ m, (s + if m = i then 1 - s else 0) :=
          Finset.sum_le_sum fun m _ => by
            split_ifs with h8
            · linarith [k0 m]
            · linarith [h5 h8]
        rw [h6]
        refine h7.trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
          ite_eq_left (Finset.mem_univ i)]
        simp; ring
      · push Not at h3
        have h6 : ∑ i, (if a ∈ P i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => ite_eq_right (h3 i)
        have h7 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 3))) => k0 m
        rw [h6]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
        push_cast at h7
        linarith
    refine (Finset.sum_le_sum fun a _ => k1 a).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have k2 (i) : (1 / 3 - s) * M ≤ ∑ a, if a ∈ P i then (1 : ℝ) else 0 := by
      refine (h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_boole]
      simp [P]
    have k3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => k2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k3 ⊢
    push_cast at k3
    linarith
  -- each axis of `b` is close to an axis of `c`
  have u2 (i : Fin 3) : ∃ m, 1 - t ^ 2 / 2 ≤ |(inner ℝ (c m) (b i) : ℝ)| := by
    have e : t ^ 2 / 2 = 35 * s := by rw [hs]; ring
    rw [e]
    refine exists_axis c (b.norm_eq_one i) (by positivity) (by linarith) ?_
    set Φ := ∑ m, |(inner ℝ (c m) (b i) : ℝ)| with hΦ
    by_contra! hcon
    have k1 (a : Fin M) : 1 + (if a ∈ P i then (1 : ℝ) else 0) * (Φ - 1 - 3 * s) ≤
        ∑ m, |(inner ℝ (c m) (x a : E3) : ℝ)| := by
      split_ifs with h3
      · obtain ⟨σ, hσ, h4⟩ := near_of_inner (b.norm_eq_one i) (norm_coe (x a)) hs0.le (hP.1 h3)
        have h5 := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 3))) =>
          (abs_inner_near (c.norm_eq_one m) hσ h4).2
        rw [Finset.sum_add_distrib, ← hΦ] at h5
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
        push_cast at h5
        linarith
      · linarith [one_le_sum_abs c (norm_coe (x a))]
    have k2 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin M))) => k1 a
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at k2
    have k3 : (1 / 3 - s) * M ≤ ∑ a, if a ∈ P i then (1 : ℝ) else 0 := by
      refine (h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_boole]
      simp [P]
    have k4 : 1 / 4 * (M : ℝ) ≤ ∑ a, if a ∈ P i then (1 : ℝ) else 0 :=
      (mul_le_mul_of_nonneg_right (by linarith) hR.le).trans k3
    have k6 := hc _ b.orthonormal
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at k2
    have k9 := mul_lt_mul_of_pos_left (by linarith : 32 * s < Φ - 1 - 3 * s)
      (by positivity : 0 < 1 / 4 * (M : ℝ))
    have k10 := mul_le_mul_of_nonneg_right k4 (by linarith : 0 ≤ Φ - 1 - 3 * s)
    have k11 : (M : ℝ) + (∑ a, if a ∈ P i then (1 : ℝ) else 0) * (Φ - 1 - 3 * s) ≤ spread x c := k2
    linarith
  choose π hπ using u2
  have hπ' (i) := near_of_inner (c.norm_eq_one (π i)) (b.norm_eq_one i) ht.le (hπ i)
  have ht2 : t ^ 2 ≤ 1 / 1000 := by nlinarith
  have hinj : Function.Injective π := by
    intro i i' h
    refine axis_unique b (c.norm_eq_one (π i)) ?_ ?_
    · rw [real_inner_comm]; linarith [hπ i]
    · rw [real_inner_comm, h]; linarith [hπ i']
  have hsur : Function.Surjective π := Finite.injective_iff_surjective.1 hinj
  refine ⟨fun a => ?_, fun m => ?_⟩
  · obtain ⟨i, hi⟩ := h1 a
    obtain ⟨σ, hσ, h4⟩ := hπ' i
    refine ⟨π i, ?_⟩
    have := (abs_inner_near (norm_coe (x a)) hσ h4).2
    rw [real_inner_comm, real_inner_comm (b i)] at this
    linarith
  · obtain ⟨i, rfl⟩ := hsur m
    obtain ⟨σ, hσ, h4⟩ := hπ' i
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hR.le) ((h2 i).trans ?_)
    refine Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)
    obtain ⟨σ', hσ', h5⟩ := near_of_inner (b.norm_eq_one i) (norm_coe (x a)) hs0.le (hP.1 ha)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h6 : ‖(x a : E3) - (σ' * σ) • c (π i)‖ ≤ 2 * t := by
      have e : (x a : E3) - (σ' * σ) • c (π i) =
          ((x a : E3) - σ' • b i) + σ' • (b i - σ • c (π i)) := by
        rw [smul_sub, smul_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h7 : ‖σ' • (b i - σ • c (π i))‖ = ‖b i - σ • c (π i)‖ := by
        rw [norm_smul]; rcases hσ' with rfl | rfl <;> simp
      rw [h7]; linarith
    have h8 := inner_of_near (c.norm_eq_one (π i)) (norm_coe (x a))
      (by rcases hσ' with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num) h6
    linarith

end FejesToth.Discrete
