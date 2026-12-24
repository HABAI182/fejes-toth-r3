module

public import FejesToth.NoGoDim4.Expansion

/-!
# The dual certificate inequality

A finite family of weights at interior heights, together with weights at the two poles, pairs
nonnegatively with every positive semidefinite `2 × 2` matrix-valued zonal kernel on the sphere as
soon as finitely many (per mode) `2 × 2` positivity conditions hold.  The weight at the south pole
need not be positive semidefinite: only `Y₀ ± Y_π` matter.
-/

@[expose] public section

open MeasureTheory Set

namespace FejesToth.NoGo

/-- Positivity of the quadratic form `a x ^ 2 + b x y + c y ^ 2`. -/
def QF (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ 4 * a * c

/-- The trace pairing of two positive semidefinite `2 × 2` matrices is nonnegative. -/
lemma QF.pair {a b c s t u : ℝ} (h : QF a b c)
    (hs : ∀ x y : ℝ, 0 ≤ x ^ 2 * s + 2 * x * y * t + y ^ 2 * u) : 0 ≤ a * s + b * t + c * u := by
  obtain ⟨ha, hc, hb⟩ := h
  have h1 : 0 ≤ s := by simpa using hs 1 0
  have h2 : 0 ≤ u := by simpa using hs 0 1
  have h3 : t ^ 2 ≤ s * u := by
    have h4 := hs t (-s)
    have h5 := hs (-u) t
    have h6 := hs 1 (-t)
    rcases h1.eq_or_lt with h0 | h0
    · have h7 := hs (-(u + 1)) t
      rw [← h0] at h7 ⊢
      nlinarith [sq_nonneg t]
    · by_contra hne
      push Not at hne
      nlinarith
  have h4 : (b * t) ^ 2 ≤ (a * s + c * u) ^ 2 := by
    have h5 : (b * t) ^ 2 ≤ 4 * a * c * (s * u) := by
      rw [mul_pow]; exact mul_le_mul hb h3 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (a * s - c * u)]
  have h5 := abs_le_of_sq_le_sq h4 (by positivity)
  linarith [(abs_le.1 h5).1]

/-- **Jump inequality**: `⟨Y₀, J₀⟩ + ⟨Y_π, J_π⟩ ≥ 0` from `Y₀ ± Y_π ⪰ 0` and `J₀ ± J_π ⪰ 0`. -/
lemma jump_nonneg {a b c a' b' c' s t u s' t' u' : ℝ} (hp : QF (a + a') (b + b') (c + c'))
    (hm : QF (a - a') (b - b') (c - c'))
    (hJ : ∀ x y : ℝ, |x ^ 2 * s' + 2 * x * y * t' + y ^ 2 * u'| ≤
      x ^ 2 * s + 2 * x * y * t + y ^ 2 * u) :
    0 ≤ (a * s + b * t + c * u) + (a' * s' + b' * t' + c' * u') := by
  have h1 := hp.pair (s := s + s') (t := t + t') (u := u + u') fun x y => by
    linarith [(abs_le.1 (hJ x y)).1]
  have h2 := hm.pair (s := s - s') (t := t - t') (u := u - u') fun x y => by
    linarith [(abs_le.1 (hJ x y)).2]
  linarith

/-- One interior term of the certificate: the height and the weights on the three entries. -/
structure Term where
  /-- height (cosine of the dihedral angle) -/
  c : ℝ
  /-- weight on the `(0,0)` entry -/
  w0 : ℝ
  /-- total weight on the two off-diagonal entries -/
  w1 : ℝ
  /-- weight on the `(1,1)` entry -/
  w2 : ℝ

/-- **Dual certificate inequality.** -/
theorem dual_nonneg {γ₀ γ₁ γ₂ : ℝ → ℝ} (h₀ : BddMeas γ₀) (h₁ : BddMeas γ₁) (h₂ : BddMeas γ₂)
    (hpsd : ∀ x y : ℝ, IsPSDKernel fun u v : S2 =>
      x ^ 2 * γ₀ (dotS u v) + 2 * x * y * γ₁ (dotS u v) + y ^ 2 * γ₂ (dotS u v))
    {a b c a' b' c' : ℝ} (hp : QF (a + a') (b + b') (c + c')) (hm : QF (a - a') (b - b') (c - c'))
    (T : List Term) (hT : ∀ t ∈ T, t.c ^ 2 < 1)
    (hZ : ∀ m : ℕ, QF (a + (-1) ^ m * a' - (T.map fun t => t.w0 * lgP m t.c).sum)
      (b + (-1) ^ m * b' - (T.map fun t => t.w1 * lgP m t.c).sum)
      (c + (-1) ^ m * c' - (T.map fun t => t.w2 * lgP m t.c).sum)) :
    (T.map fun t => t.w0 * γ₀ t.c + t.w1 * γ₁ t.c + t.w2 * γ₂ t.c).sum ≤
      (a * γ₀ 1 + b * γ₁ 1 + c * γ₂ 1) + (a' * γ₀ (-1) + b' * γ₁ (-1) + c' * γ₂ (-1)) := by
  have hb (x y : ℝ) : BddMeas fun t => x ^ 2 * γ₀ t + 2 * x * y * γ₁ t + y ^ 2 * γ₂ t :=
    ((h₀.const_mul _).add (h₁.const_mul _)).add (h₂.const_mul _)
  have hF (x y : ℝ) : legCoef (fun t => x ^ 2 * γ₀ t + 2 * x * y * γ₁ t + y ^ 2 * γ₂ t) =
      fun m => x ^ 2 * legCoef γ₀ m + 2 * x * y * legCoef γ₁ m + y ^ 2 * legCoef γ₂ m :=
    funext fun m => legCoef_combination h₀ h₁ h₂ _ _ _ m
  have hE (x y : ℝ) := zonal_expansion (hb x y) (hpsd x y)
  simp only [hF] at hE
  -- the individual entries, by polarization
  have e0 (m : ℕ) : legCoef γ₀ m = 1 ^ 2 * legCoef γ₀ m + 2 * 1 * 0 * legCoef γ₁ m +
      0 ^ 2 * legCoef γ₂ m := by ring
  have e2 (m : ℕ) : legCoef γ₂ m = 0 ^ 2 * legCoef γ₀ m + 2 * 0 * 1 * legCoef γ₁ m +
      1 ^ 2 * legCoef γ₂ m := by ring
  have e1 (m : ℕ) : legCoef γ₁ m = 2⁻¹ * ((1 ^ 2 * legCoef γ₀ m + 2 * 1 * 1 * legCoef γ₁ m +
      1 ^ 2 * legCoef γ₂ m) - legCoef γ₀ m - legCoef γ₂ m) := by ring
  have s0 : Summable (legCoef γ₀) := by simpa only [← e0] using (hE 1 0).2.1
  have s2 : Summable (legCoef γ₂) := by simpa only [← e2] using (hE 0 1).2.1
  have s1 : Summable (legCoef γ₁) := by
    rw [funext e1]
    exact (((hE 1 1).2.1.sub s0).sub s2).mul_left _
  have x0 (t : ℝ) (ht : t ^ 2 < 1) : HasSum (fun m => legCoef γ₀ m * lgP m t) (γ₀ t) := by
    have := (hE 1 0).2.2.1 t ht
    simp only [← e0] at this
    convert this using 1; ring
  have x2 (t : ℝ) (ht : t ^ 2 < 1) : HasSum (fun m => legCoef γ₂ m * lgP m t) (γ₂ t) := by
    have := (hE 0 1).2.2.1 t ht
    simp only [← e2] at this
    convert this using 1; ring
  have x1 (t : ℝ) (ht : t ^ 2 < 1) : HasSum (fun m => legCoef γ₁ m * lgP m t) (γ₁ t) := by
    have := ((((hE 1 1).2.2.1 t ht).sub (x0 t ht)).sub (x2 t ht)).mul_left 2⁻¹
    convert this using 1
    · funext m; ring
    · ring
  have hs (s : ℕ → ℝ) (h : Summable s) : Summable fun m => s m * (-1) ^ m :=
    by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one] using h.norm
  -- jumps
  have hJ (x y : ℝ) : |x ^ 2 * (γ₀ (-1) - ∑' m, legCoef γ₀ m * (-1) ^ m) +
      2 * x * y * (γ₁ (-1) - ∑' m, legCoef γ₁ m * (-1) ^ m) +
      y ^ 2 * (γ₂ (-1) - ∑' m, legCoef γ₂ m * (-1) ^ m)| ≤
      x ^ 2 * (γ₀ 1 - ∑' m, legCoef γ₀ m) + 2 * x * y * (γ₁ 1 - ∑' m, legCoef γ₁ m) +
        y ^ 2 * (γ₂ 1 - ∑' m, legCoef γ₂ m) := by
    have h := (hE x y).2.2.2
    have t1 : ∑' m, (x ^ 2 * legCoef γ₀ m + 2 * x * y * legCoef γ₁ m + y ^ 2 * legCoef γ₂ m) =
        x ^ 2 * ∑' m, legCoef γ₀ m + 2 * x * y * ∑' m, legCoef γ₁ m +
          y ^ 2 * ∑' m, legCoef γ₂ m :=
      (((s0.hasSum.mul_left _).add (s1.hasSum.mul_left _)).add (s2.hasSum.mul_left _)).tsum_eq
    have t2 : ∑' m, (x ^ 2 * legCoef γ₀ m + 2 * x * y * legCoef γ₁ m + y ^ 2 * legCoef γ₂ m) *
        (-1) ^ m = x ^ 2 * ∑' m, legCoef γ₀ m * (-1) ^ m +
          2 * x * y * ∑' m, legCoef γ₁ m * (-1) ^ m + y ^ 2 * ∑' m, legCoef γ₂ m * (-1) ^ m := by
      rw [← ((((hs _ s0).hasSum.mul_left _).add ((hs _ s1).hasSum.mul_left _)).add
        ((hs _ s2).hasSum.mul_left _)).tsum_eq]
      exact tsum_congr fun m => by ring
    rw [t1, t2] at h
    calc _ = _ := by congr 1; ring
      _ ≤ _ := h
      _ = _ := by ring
  have hjump := jump_nonneg hp hm hJ
  -- the regular part
  have hsum : HasSum (fun m => (T.map fun t => t.w0 * (legCoef γ₀ m * lgP m t.c) +
      t.w1 * (legCoef γ₁ m * lgP m t.c) + t.w2 * (legCoef γ₂ m * lgP m t.c)).sum)
      (T.map fun t => t.w0 * γ₀ t.c + t.w1 * γ₁ t.c + t.w2 * γ₂ t.c).sum := by
    clear hZ
    induction T with
    | nil => simp
    | cons t T ih =>
      simp only [List.map_cons, List.sum_cons]
      have ht := hT t List.mem_cons_self
      exact ((((x0 _ ht).mul_left _).add ((x1 _ ht).mul_left _)).add
        ((x2 _ ht).mul_left _)).add (ih fun s hs => hT s (List.mem_cons_of_mem _ hs))
  have hpole := (((s0.hasSum.mul_left a).add (s1.hasSum.mul_left b)).add
    (s2.hasSum.mul_left c)).add ((((hs _ s0).hasSum.mul_left a').add
      ((hs _ s1).hasSum.mul_left b')).add ((hs _ s2).hasSum.mul_left c'))
  have hle := hasSum_le (fun m => ?_) hsum hpole
  · linarith
  · have h1 := (hZ m).pair fun x y => (hE x y).1 m
    have h2 : (T.map fun t => t.w0 * (legCoef γ₀ m * lgP m t.c) +
        t.w1 * (legCoef γ₁ m * lgP m t.c) + t.w2 * (legCoef γ₂ m * lgP m t.c)).sum =
        (T.map fun t => t.w0 * lgP m t.c).sum * legCoef γ₀ m +
          (T.map fun t => t.w1 * lgP m t.c).sum * legCoef γ₁ m +
          (T.map fun t => t.w2 * lgP m t.c).sum * legCoef γ₂ m := by
      clear hZ hsum hT h1
      induction T with
      | nil => simp
      | cons t T ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [h2]
    linarith

end FejesToth.NoGo
