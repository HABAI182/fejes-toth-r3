module

public import FejesToth.NoGoDim4.LegendreBounds
public import FejesToth.NoGoDim4.Dual
public import FejesToth.NoGoDim4.Shards.S0
public import FejesToth.NoGoDim4.Shards.S1
public import FejesToth.NoGoDim4.Shards.S2
public import FejesToth.NoGoDim4.Shards.S3

/-!
# Soundness of the integer certificate

`cert_modes`: for every `m`, the `2 × 2` form `Y₀ + (-1) ^ m Y_π - ∑ w P_m(c)` is positive
semidefinite.  Modes `m < 2000` come from the integer loop and `recurrence_stable`; modes
`m ≥ 2000` from the elementary bound `|P_m(c)| ≤ √(π / (2 m)) / √(1 - c ^ 2)`.
-/

@[expose] public section

namespace FejesToth.NoGo

/-! ### The loop -/

/-- The fixed-point Legendre values. -/
def valP (C : ℤ) : ℕ → ℤ
  | 0 => S60
  | 1 => C
  | m + 2 => stepZ m C (valP C m) (valP C (m + 1))

/-- The loop state at mode `m`. -/
def stAt (m : ℕ) (t : Item) : St := ⟨t.C, valP t.C m, valP t.C (m + 1), t.w0, t.w1, t.w2⟩

/-- What the loop checks at mode `m`. -/
def GoodAt (m : ℕ) : Prop :=
  (∀ t ∈ items, |valP t.C m| ≤ 2 * S60) ∧
    good ((-1) ^ m) (items.map fun t => t.w0 * valP t.C m).sum
      (items.map fun t => t.w1 * valP t.C m).sum (items.map fun t => t.w2 * valP t.C m).sum = true

lemma sums_eq (L : List St) : ∀ (x y z : ℤ) (k : ℤ → ℤ → ℤ → Bool), sums L x y z k = true →
    (∀ s ∈ L, |s.a| ≤ 2 * S60) ∧ k (x + (L.map fun s => s.w0 * s.a).sum)
      (y + (L.map fun s => s.w1 * s.a).sum) (z + (L.map fun s => s.w2 * s.a).sum) = true := by
  induction L with
  | nil => intro x y z k h; simpa [sums] using h
  | cons s L ih =>
    intro x y z k h
    simp only [sums, forceI_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih _ _ _ _ h.2
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact abs_le.2 h.1
      · exact h1 t ht
    · simpa only [List.map_cons, List.sum_cons, add_assoc] using h2

lemma adv_eq (m : ℤ) (L : List St) : ∀ k : List St → Bool, adv m L k =
    k (L.map fun s => ⟨s.C, s.b, stepZ m s.C s.a s.b, s.w0, s.w1, s.w2⟩) := by
  induction L with
  | nil => intro k; rfl
  | cons s L ih => intro k; simp [adv, ih]

lemma loop_sound : ∀ (n m : ℕ) (sg : ℤ) (L L' : List St), loop n m sg L L' = true →
    L = items.map (stAt m) → sg = (-1) ^ m →
      (∀ j < n, GoodAt (m + j)) ∧ L' = items.map (stAt (m + n))
  | 0, m, sg, L, L', h, hL, _ => by
    simp only [loop, decide_eq_true_eq] at h
    exact ⟨fun j hj => absurd hj (by omega), by rw [← h, hL, add_zero]⟩
  | n + 1, m, sg, L, L', h, hL, hsg => by
    simp only [loop, Bool.and_eq_true, adv_eq, forceI_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := sums_eq _ _ _ _ _ h1
    have hG : GoodAt m := by
      subst hL hsg
      refine ⟨fun t ht => h3 _ (List.mem_map_of_mem ht), ?_⟩
      simpa only [List.map_map, Function.comp_def, stAt, zero_add] using h4
    have e1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h2
    obtain ⟨h5, h6⟩ := loop_sound n (m + 1) (-sg) _ L' h2
      (by subst hL; rw [List.map_map]; exact List.map_congr_left fun t _ => rfl)
      (by rw [hsg, pow_succ]; ring)
    refine ⟨fun j hj => ?_, by rw [h6]; congr 2; omega⟩
    rcases j with _ | j
    · exact hG
    · have := h5 j (by omega)
      rwa [show m + 1 + j = m + (j + 1) by omega] at this

theorem init_ok : items.map (stAt 0) = state0 := by decide +kernel

theorem goodAt_all {m : ℕ} (hm : m < 2000) : GoodAt m := by
  obtain ⟨g0, e1⟩ := loop_sound 500 0 1 _ _ shard0 init_ok.symm (by norm_num)
  obtain ⟨g1, e2⟩ := loop_sound 500 500 1 _ _ shard1 e1 (by norm_num)
  obtain ⟨g2, e3⟩ := loop_sound 500 1000 1 _ _ shard2 e2 (by norm_num)
  obtain ⟨g3, _⟩ := loop_sound 500 1500 1 _ _ shard3 e3 (by norm_num)
  rcases lt_or_ge m 500 with h | h
  · simpa using g0 m h
  rcases lt_or_ge m 1000 with h' | h'
  · have := g1 (m - 500) (by omega)
    rwa [show 500 + (m - 500) = m by omega] at this
  rcases lt_or_ge m 1500 with h'' | h''
  · have := g2 (m - 1000) (by omega)
    rwa [show 1000 + (m - 1000) = m by omega] at this
  · have := g3 (m - 1500) (by omega)
    rwa [show 1500 + (m - 1500) = m by omega] at this

/-! ### The heights -/

/-- Checks on one item: the certified cosine and the bound on the reciprocal sine. -/
def Item.ok (t : Item) : Bool :=
  t.ex.near t.C && decide (0 < t.J) && decide (t.J ≤ 12000) &&
    decide (|t.C| + 1024 < S60) &&
    decide (1000000 * S60 ^ 2 ≤ (S60 ^ 2 - (|t.C| + 1024) ^ 2) * t.J ^ 2)

theorem items_ok : items.all Item.ok = true := by decide +kernel

lemma S60_eq : ((S60 : ℤ) : ℝ) = 2 ^ 60 := by norm_num

lemma Item.ok_sound {t : Item} (h : t.ok = true) :
    |(t.C : ℝ) / 2 ^ 60 - t.ex.eval| ≤ 1024 / 2 ^ 60 ∧ t.ex.eval ^ 2 < 1 ∧
      1 ≤ √(1 - t.ex.eval ^ 2) * ((t.J : ℝ) / 1000) ∧ 0 < (t.J : ℝ) ∧ (t.J : ℝ) ≤ 12000 := by
  simp only [Item.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hn := Ex.near_sound h1
  set c := t.ex.eval
  have h2' : (0 : ℝ) < t.J := by exact_mod_cast h2
  have h3' : (t.J : ℝ) ≤ 12000 := by exact_mod_cast h3
  have h4' : |(t.C : ℝ)| + 1024 < ((S60 : ℤ) : ℝ) := by exact_mod_cast h4
  have h5' : 1000000 * ((S60 : ℤ) : ℝ) ^ 2 ≤
      (((S60 : ℤ) : ℝ) ^ 2 - (|(t.C : ℝ)| + 1024) ^ 2) * (t.J : ℝ) ^ 2 := by exact_mod_cast h5
  rw [S60_eq] at h4' h5'
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  set S : ℝ := 2 ^ 60 with hS
  have h6 : |c| * S ≤ |(t.C : ℝ)| + 1024 := by
    have e1 : |c| ≤ |(t.C : ℝ) / S| + 1024 / S := by
      have := abs_sub_abs_le_abs_sub c ((t.C : ℝ) / S)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hp, ← add_div, le_div_iff₀ hp] at e1
    exact e1
  have h7 : c ^ 2 * S ^ 2 ≤ (|(t.C : ℝ)| + 1024) ^ 2 := by
    rw [← mul_pow, ← sq_abs (c * S), abs_mul, abs_of_pos hp]
    exact pow_le_pow_left₀ (by positivity) h6 2
  have h8 : c ^ 2 < 1 := by
    have h9 : (|(t.C : ℝ)| + 1024) ^ 2 < S ^ 2 := pow_lt_pow_left₀ h4' (by positivity) two_ne_zero
    by_contra hne
    push Not at hne
    nlinarith [sq_nonneg S]
  refine ⟨hn, h8, ?_, h2', h3'⟩
  have h9 : 1 ≤ (1 - c ^ 2) * ((t.J : ℝ) / 1000) ^ 2 := by
    have h10 : 1000000 * S ^ 2 ≤ ((1 - c ^ 2) * (t.J : ℝ) ^ 2) * S ^ 2 := by
      nlinarith [sq_nonneg (t.J : ℝ)]
    have h11 := le_of_mul_le_mul_right h10 (by positivity)
    rw [div_pow]
    have : (1 - c ^ 2) * ((t.J : ℝ) ^ 2 / 1000 ^ 2) = (1 - c ^ 2) * (t.J : ℝ) ^ 2 / 1000000 := by
      ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (t.J : ℝ) / 1000), ← Real.sqrt_mul (by linarith)]
  exact Real.one_le_sqrt.2 h9

lemma item_ok {t : Item} (ht : t ∈ items) : t.ok = true := List.all_eq_true.1 items_ok t ht

/-- The fixed-point values are close to the Legendre values. -/
lemma valP_close {t : Item} (ht : t ∈ items) {m : ℕ} (hm : m < 2000) :
    |lgP m t.ex.eval - (valP t.C m : ℝ) / 2 ^ 60| ≤ 1 / 2000000 := by
  obtain ⟨hn, hc, hJ, hJ0, hJ1⟩ := Item.ok_sound (item_ok ht)
  set c := t.ex.eval
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  set S : ℝ := 2 ^ 60 with hS
  have hrange (j : ℕ) (hj : j < 2000) : |(valP t.C j : ℝ) / S| ≤ 2 := by
    have h1 := (goodAt_all hj).1 t ht
    have h2 : |(valP t.C j : ℝ)| ≤ 2 * ((S60 : ℤ) : ℝ) := by exact_mod_cast h1
    rw [S60_eq] at h2
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h2
  have hst := recurrence_stable (ε := 4097 / S) hc
    (fun j => (valP t.C j : ℝ) / S - lgP j c) (by
      simp only [valP, lgP_zero, S60_eq, ← hS]; rw [div_self hp.ne', sub_self])
    (by
      simp only [valP, lgP_one]
      exact hn.trans (div_le_div_of_nonneg_right (by norm_num) hp.le)) (M := 1999)
    (fun j hj => by
      set p0 := valP t.C j with hp0
      set p1 := valP t.C (j + 1) with hp1
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hval : valP t.C (j + 2) = ((2 * j + 3) * t.C * p1 - (j + 1) * S60 * p0) /
          ((j + 2) * S60) := rfl
      set N : ℤ := (2 * j + 3) * t.C * p1 - (j + 1) * S60 * p0 with hN
      have hD : (0 : ℤ) < (j + 2) * S60 := by positivity
      have h1 := DIv.div_floor_le (n := N) hD
      have h2 : (N : ℝ) < ((N / ((j + 2) * S60) : ℤ) + 1 : ℝ) * (((j + 2) * S60 : ℤ) : ℝ) := by
        exact_mod_cast Int.lt_ediv_add_one_mul_self N hD
      rw [← hval] at h1 h2
      set v : ℝ := (valP t.C (j + 2) : ℝ) with hv
      have hDr : (((j + 2) * S60 : ℤ) : ℝ) = ((j : ℝ) + 2) * S := by
        rw [Int.cast_mul, S60_eq]; push_cast; ring
      have hNr : (N : ℝ) = (2 * (j : ℝ) + 3) * t.C * p1 - ((j : ℝ) + 1) * S * p0 := by
        rw [hN]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, S60_eq]; push_cast; ring
      rw [hDr] at h1 h2
      have hfl : |v - N / (((j : ℝ) + 2) * S)| ≤ 1 := by
        have h3 : v ≤ N / (((j : ℝ) + 2) * S) := (le_div_iff₀ (by positivity)).2 h1
        have h4 : N / (((j : ℝ) + 2) * S) < v + 1 := (div_lt_iff₀ (by positivity)).2 h2
        rw [abs_le]; constructor <;> linarith
      have hkey : (v / S - lgP (j + 2) c) - ((2 * (j : ℝ) + 3) * c *
          ((p1 : ℝ) / S - lgP (j + 1) c) - (j + 1) * ((p0 : ℝ) / S - lgP j c)) / (j + 2) =
          (v - N / (((j : ℝ) + 2) * S)) / S +
            (2 * (j : ℝ) + 3) / (j + 2) * (((t.C : ℝ) / S - c) * ((p1 : ℝ) / S)) := by
        rw [lgP_rec, hNr]
        field_simp
        ring
      rw [hkey]
      have h5 : (2 * (j : ℝ) + 3) / (j + 2) ≤ 2 := by rw [div_le_iff₀ hj2]; linarith
      have h6 : |((t.C : ℝ) / S - c) * ((p1 : ℝ) / S)| ≤ 1024 / S * 2 := by
        rw [abs_mul]
        exact mul_le_mul hn (hrange _ (by omega)) (abs_nonneg _) (by positivity)
      calc _ ≤ |(v - N / (((j : ℝ) + 2) * S)) / S| +
            |(2 * (j : ℝ) + 3) / (j + 2) * (((t.C : ℝ) / S - c) * ((p1 : ℝ) / S))| :=
            abs_add_le _ _
        _ ≤ 1 / S + 2 * (1024 / S * 2) := by
            refine add_le_add ?_ ?_
            · rw [abs_div, abs_of_pos hp]
              exact div_le_div_of_nonneg_right hfl hp.le
            · rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul h5 h6 (abs_nonneg _) (by norm_num)
        _ = 4097 / S := by ring) m (by omega)
  rw [abs_sub_comm]
  set E := |(valP t.C m : ℝ) / S - lgP m c| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hs : 0 ≤ √(1 - c ^ 2) := Real.sqrt_nonneg _
  have hm' : (m : ℝ) ≤ 2000 := by exact_mod_cast hm.le
  calc E ≤ E * (√(1 - c ^ 2) * ((t.J : ℝ) / 1000)) := le_mul_of_one_le_right hE0 hJ
    _ = E * √(1 - c ^ 2) * ((t.J : ℝ) / 1000) := by ring
    _ ≤ (m * (4097 / S)) * ((t.J : ℝ) / 1000) := mul_le_mul_of_nonneg_right hst (by positivity)
    _ ≤ (2000 * (4097 / S)) * 12 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hm' (by positivity)) ?_ (by positivity)
          (by positivity)
        rw [div_le_iff₀ (by norm_num)]; linarith
    _ ≤ 1 / 2000000 := by rw [hS]; norm_num

lemma lgP_tail {t : Item} (ht : t ∈ items) {m : ℕ} (hm : 2000 ≤ m) :
    |lgP m t.ex.eval| ≤ 281 / 10000 * ((t.J : ℝ) / 1000) := by
  obtain ⟨-, hc, hJ, hJ0, -⟩ := Item.ok_sound (item_ok ht)
  have hm' : (2000 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < √(1 - t.ex.eval ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h1 := abs_lgP_le_laplace (by omega : 0 < m) hc
  have h2 : √(Real.pi / (2 * m)) ≤ 281 / 10000 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2]
  refine h1.trans ((div_le_iff₀ hs).2 ?_)
  nlinarith

/-! ### Assembling the forms -/

lemma list_sum_close {α : Type*} (L : List α) (w f g : α → ℝ) {η : ℝ}
    (h : ∀ t ∈ L, |f t - g t| ≤ η) :
    |(L.map fun t => w t * f t).sum - (L.map fun t => w t * g t).sum| ≤
      (L.map fun t => |w t|).sum * η := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h2 : |w t * f t - w t * g t| ≤ |w t| * η := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h t List.mem_cons_self) (abs_nonneg _)
    calc _ = |(w t * f t - w t * g t) + ((L.map fun t => w t * f t).sum -
          (L.map fun t => w t * g t).sum)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

lemma list_sum_le {α : Type*} (L : List α) (w f b : α → ℝ) (h : ∀ t ∈ L, |f t| ≤ b t) :
    |(L.map fun t => w t * f t).sum| ≤ (L.map fun t => |w t| * b t).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun s hs => h s (List.mem_cons_of_mem _ hs)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h t List.mem_cons_self) (abs_nonneg _)

lemma QF.of_bounds {a b c A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : A ≤ a) (hc : C ≤ c)
    (hb : |b| ≤ B) (h : B ^ 2 ≤ 4 * A * C) : QF a b c := by
  refine ⟨hA.trans ha, hC.trans hc, ?_⟩
  have h1 : b ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h2 : A * C ≤ a * c := mul_le_mul ha hc hC (hA.trans ha)
  linarith

/-- The interior terms with real heights. -/
noncomputable def terms : List Term := items.map fun t => ⟨t.ex.eval, t.w0, t.w1, t.w2⟩

theorem weights_ok : (items.map fun t => |t.w0|).sum ≤ 200000 ∧
    (items.map fun t => |t.w1|).sum ≤ 200000 ∧ (items.map fun t => |t.w2|).sum ≤ 200000 := by
  decide +kernel

lemma cast_sum (L : List Item) (f : Item → ℤ) :
    (((L.map f).sum : ℤ) : ℝ) = (L.map fun t => (f t : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp [ih]

lemma list_sum_div {α : Type*} (L : List α) (f : α → ℝ) (a : ℝ) :
    (L.map fun t => f t / a).sum = (L.map f).sum / a := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

lemma sum_near {m : ℕ} (hm : m < 2000) (w : Item → ℤ)
    (hw : (items.map fun t => |w t|).sum ≤ 200000) :
    |(items.map fun t => (w t : ℝ) * lgP m t.ex.eval).sum -
      (((items.map fun t => w t * valP t.C m).sum : ℤ) : ℝ) / 2 ^ 60| ≤ 1 / 10 := by
  have h1 := list_sum_close items (fun t => (w t : ℝ)) (fun t => lgP m t.ex.eval)
    (fun t => (valP t.C m : ℝ) / 2 ^ 60) fun t ht => valP_close ht hm
  have h2 : (items.map fun t => (w t : ℝ) * ((valP t.C m : ℝ) / 2 ^ 60)).sum =
      (((items.map fun t => w t * valP t.C m).sum : ℤ) : ℝ) / 2 ^ 60 := by
    rw [cast_sum, ← list_sum_div]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    push_cast; ring
  rw [h2] at h1
  have h3 : (items.map fun t => |(w t : ℝ)|).sum ≤ 200000 := by
    have := cast_sum items fun t => |w t|
    simp only [Int.cast_abs] at this
    rw [← this]; exact_mod_cast hw
  exact h1.trans (by nlinarith)

/-- The tail check for one parity. -/
def tailOK (sg : ℤ) : Bool :=
  let x : ℤ := 281 * (items.map fun t => |t.w0| * t.J).sum
  let y : ℤ := 281 * (items.map fun t => |t.w1| * t.J).sum
  let z : ℤ := 281 * (items.map fun t => |t.w2| * t.J).sum
  decide (0 ≤ 10000000 * (12622 + sg * 223) - x) &&
    decide (0 ≤ 10000000 * (12596 + sg * 140) - z) &&
    decide ((10000000 * (7194 + sg * 534) + y) ^ 2 ≤
      4 * (10000000 * (12622 + sg * 223) - x) * (10000000 * (12596 + sg * 140) - z)) &&
    decide (0 ≤ 7194 + sg * 534)

theorem tail_ok : tailOK 1 = true ∧ tailOK (-1) = true := by decide +kernel

lemma tail_sum {m : ℕ} (hm : 2000 ≤ m) (w : Item → ℤ) :
    |(items.map fun t => (w t : ℝ) * lgP m t.ex.eval).sum| ≤
      ((281 * (items.map fun t => |w t| * t.J).sum : ℤ) : ℝ) / 10 ^ 7 := by
  refine (list_sum_le items (fun t => (w t : ℝ)) (fun t => lgP m t.ex.eval) _
    fun t ht => lgP_tail ht hm).trans_eq ?_
  have e : (281 * (items.map fun t => |w t| * t.J).sum : ℤ) =
      (items.map fun t => 281 * (|w t| * t.J)).sum := (List.sum_map_mul_left _ _ _).symm
  rw [e, cast_sum, ← list_sum_div]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  push_cast; ring

/-- **All modes.** -/
theorem cert_modes (m : ℕ) :
    QF (12622 + (-1) ^ m * 223 - (terms.map fun t => t.w0 * lgP m t.c).sum)
      (7194 + (-1) ^ m * 534 - (terms.map fun t => t.w1 * lgP m t.c).sum)
      (12596 + (-1) ^ m * 140 - (terms.map fun t => t.w2 * lgP m t.c).sum) := by
  simp only [terms, List.map_map, Function.comp_def]
  rcases lt_or_ge m 2000 with hm | hm
  · have hg := (goodAt_all hm).2
    have x0 := abs_le.1 (sum_near hm (fun t => t.w0) weights_ok.1)
    have x1 := abs_le.1 (sum_near hm (fun t => t.w1) weights_ok.2.1)
    have x2 := abs_le.1 (sum_near hm (fun t => t.w2) weights_ok.2.2)
    simp only [good, forceI_eq, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
    set X := (items.map fun t => t.w0 * valP t.C m).sum
    set Y := (items.map fun t => t.w1 * valP t.C m).sum
    set Z := (items.map fun t => t.w2 * valP t.C m).sum
    have h1' : (0 : ℝ) ≤
        10 * (((S60 : ℤ) : ℝ) * (12622 + (-1) ^ m * 223) - X) - ((S60 : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : (0 : ℝ) ≤
        10 * (((S60 : ℤ) : ℝ) * (12596 + (-1) ^ m * 140) - Z) - ((S60 : ℤ) : ℝ) := by
      exact_mod_cast h2
    have h3' : (10 * (((S60 : ℤ) : ℝ) * (7194 + (-1) ^ m * 534) - Y) + ((S60 : ℤ) : ℝ)) *
        (10 * (((S60 : ℤ) : ℝ) * (7194 + (-1) ^ m * 534) - Y) + ((S60 : ℤ) : ℝ)) ≤
        4 * (10 * (((S60 : ℤ) : ℝ) * (12622 + (-1) ^ m * 223) - X) - ((S60 : ℤ) : ℝ)) *
          (10 * (((S60 : ℤ) : ℝ) * (12596 + (-1) ^ m * 140) - Z) - ((S60 : ℤ) : ℝ)) := by
      exact_mod_cast h3
    have h4' : (10 * (((S60 : ℤ) : ℝ) * (7194 + (-1) ^ m * 534) - Y) - ((S60 : ℤ) : ℝ)) *
        (10 * (((S60 : ℤ) : ℝ) * (7194 + (-1) ^ m * 534) - Y) - ((S60 : ℤ) : ℝ)) ≤
        4 * (10 * (((S60 : ℤ) : ℝ) * (12622 + (-1) ^ m * 223) - X) - ((S60 : ℤ) : ℝ)) *
          (10 * (((S60 : ℤ) : ℝ) * (12596 + (-1) ^ m * 140) - Z) - ((S60 : ℤ) : ℝ)) := by
      exact_mod_cast h4
    rw [S60_eq] at h1' h2' h3' h4'
    have hp : (0 : ℝ) < 2 ^ 60 := by positivity
    set S : ℝ := 2 ^ 60 with hS
    set u : ℝ := 12622 + (-1) ^ m * 223
    set v : ℝ := 7194 + (-1) ^ m * 534
    set w : ℝ := 12596 + (-1) ^ m * 140
    have eA : u - X / S - 1 / 10 = (10 * (S * u - X) - S) / (10 * S) := by field_simp
    have eC : w - Z / S - 1 / 10 = (10 * (S * w - Z) - S) / (10 * S) := by field_simp
    have hA : 0 ≤ u - X / S - 1 / 10 := by rw [eA]; positivity
    have hC : 0 ≤ w - Z / S - 1 / 10 := by rw [eC]; positivity
    refine QF.of_bounds (A := u - X / S - 1 / 10) (C := w - Z / S - 1 / 10)
      (B := |v - Y / S| + 1 / 10) hA hC (by linarith [x0.2]) (by linarith [x2.2]) ?_ ?_
    · have := abs_add_le (v - Y / S)
        (Y / S - (items.map fun t => (t.w1 : ℝ) * lgP m t.ex.eval).sum)
      have h5 : |Y / S - (items.map fun t => (t.w1 : ℝ) * lgP m t.ex.eval).sum| ≤ 1 / 10 :=
        abs_le.2 ⟨by linarith [x1.2], by linarith [x1.1]⟩
      have h6 : v - Y / S + (Y / S - (items.map fun t => (t.w1 : ℝ) * lgP m t.ex.eval).sum) =
        v - (items.map fun t => (t.w1 : ℝ) * lgP m t.ex.eval).sum := by ring
      rw [h6] at this
      linarith
    · have e1 (s : ℝ) : (v - Y / S + s / 10) ^ 2 =
          ((10 * (S * v - Y) + s * S) * (10 * (S * v - Y) + s * S)) / (10 * S) ^ 2 := by
        field_simp
      have e2 : 4 * (u - X / S - 1 / 10) * (w - Z / S - 1 / 10) =
          (4 * (10 * (S * u - X) - S) * (10 * (S * w - Z) - S)) / (10 * S) ^ 2 := by
        rw [eA, eC]; field_simp
      rw [e2]
      rcases abs_cases (v - Y / S) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, show v - Y / S + 1 / 10 = v - Y / S + (1 : ℝ) / 10 from rfl, e1 1, one_mul]
        exact div_le_div_of_nonneg_right h3' (by positivity)
      · have : (-(v - Y / S) + 1 / 10) ^ 2 = (v - Y / S + (-1 : ℝ) / 10) ^ 2 := by ring
        rw [h, this, e1 (-1)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have e3 : 10 * (S * v - Y) + -1 * S = 10 * (S * v - Y) - S := by ring
        rw [e3]; exact h4'
  · have x0 := tail_sum hm fun t => t.w0
    have x1 := tail_sum hm fun t => t.w1
    have x2 := tail_sum hm fun t => t.w2
    have key (sg : ℤ) (h : tailOK sg = true) (hs : ((-1 : ℝ)) ^ m = sg) :
        QF (12622 + (-1) ^ m * 223 - (items.map fun t => (t.w0 : ℝ) * lgP m t.ex.eval).sum)
          (7194 + (-1) ^ m * 534 - (items.map fun t => (t.w1 : ℝ) * lgP m t.ex.eval).sum)
          (12596 + (-1) ^ m * 140 - (items.map fun t => (t.w2 : ℝ) * lgP m t.ex.eval).sum) := by
      simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hs]
      set x := 281 * (items.map fun t => |t.w0| * t.J).sum
      set y := 281 * (items.map fun t => |t.w1| * t.J).sum
      set z := 281 * (items.map fun t => |t.w2| * t.J).sum
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have h1' : (0 : ℝ) ≤ 10 ^ 7 * (12622 + sg * 223) - x := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ 10 ^ 7 * (12596 + sg * 140) - z := by exact_mod_cast h2
      have h3' : ((10 : ℝ) ^ 7 * (7194 + sg * 534) + y) ^ 2 ≤
        4 * (10 ^ 7 * (12622 + sg * 223) - x) * (10 ^ 7 * (12596 + sg * 140) - z) := by
        exact_mod_cast h3
      have h4' : (0 : ℝ) ≤ 7194 + sg * 534 := by exact_mod_cast h4
      refine QF.of_bounds (A := 12622 + sg * 223 - x / 10 ^ 7) (C := 12596 + sg * 140 - z / 10 ^ 7)
        (B := 7194 + sg * 534 + y / 10 ^ 7) (by linarith) (by linarith)
        (by linarith [(abs_le.1 x0).2]) (by linarith [(abs_le.1 x2).2]) ?_ ?_
      · refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h4']
        linarith
      · have e1 : (7194 + sg * 534 + (y : ℝ) / 10 ^ 7) ^ 2 =
            ((10 : ℝ) ^ 7 * (7194 + sg * 534) + y) ^ 2 / (10 ^ 7) ^ 2 := by field_simp
        have e2 : 4 * (12622 + sg * 223 - (x : ℝ) / 10 ^ 7) * (12596 + sg * 140 - z / 10 ^ 7) =
            4 * (10 ^ 7 * (12622 + sg * 223) - x) * (10 ^ 7 * (12596 + sg * 140) - z) /
              (10 ^ 7) ^ 2 := by field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_right h3' (by positivity)
    rcases neg_one_pow_eq_or ℝ m with h | h
    · exact key 1 tail_ok.1 (by rw [h]; simp)
    · exact key (-1) tail_ok.2 (by rw [h]; simp)

lemma terms_interior : ∀ t ∈ terms, t.c ^ 2 < 1 := by
  intro t ht
  simp only [terms, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact (Item.ok_sound (item_ok hs)).2.1

end FejesToth.NoGo
