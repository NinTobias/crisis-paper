import CrisisDigits

/-!
# The two one-variable inequalities behind Proposition 9

Both are proved by covering the range of the variable by finitely many intervals. On each interval
a rational inequality is checked by the kernel; the unbounded ends are treated by Taylor's formula.
-/

open Real Set

namespace Crisis

/-! ### Covering an interval by slices -/

/-- Consecutive entries of the list satisfy the check `good`. -/
def okChain {β : Type} (good : ℚ → ℚ → β → Bool) : List (ℚ × β) → Bool
  | p :: q :: l => good p.1 q.1 p.2 && okChain good (q :: l)
  | _ => true

def endOf {β : Type} : List (ℚ × β) → ℚ
  | [] => 0
  | [p] => p.1
  | _ :: q :: l => endOf (q :: l)

lemma cover_chain {β : Type} {P : ℝ → Prop} {good : ℚ → ℚ → β → Bool}
    (hg : ∀ s s' x, good s s' x = true → ∀ u : ℝ, (s : ℝ) ≤ u → u ≤ s' → P u) :
    ∀ (l : List (ℚ × β)) (p : ℚ × β), okChain good (p :: l) = true →
      ∀ u : ℝ, (p.1 : ℝ) < u → u ≤ endOf (p :: l) → P u := by
  intro l
  induction l with
  | nil =>
    intro p _ u h1 h2
    simp only [endOf] at h2
    exact absurd h1 (not_lt.mpr h2)
  | cons q l ih =>
    intro p h u h1 h2
    obtain ⟨s, x⟩ := p
    obtain ⟨s', x'⟩ := q
    simp only [okChain, Bool.and_eq_true] at h
    rcases le_or_gt u s' with h3 | h3
    · exact hg s s' x h.1 u h1.le h3
    · exact ih (s', x') h.2 u h3 h2

/-! ### The first inequality -/

/-- Lower Taylor bound for `exp`, used in the checks below. -/
def expLo (q : ℚ) : ℚ := (tay (q / 8) 12).2 ^ 8

lemma expLo_le {q : ℚ} (hq : 0 ≤ q) : (expLo q : ℝ) ≤ exp q :=
  exp_ge_of_check q 8 12 _ ⟨hq, by norm_num, le_rfl⟩

def good1 (s s' x : ℚ) : Bool :=
  decide (0 < s ∧ s' ≤ 1 / 2 ∧ 0 ≤ x ∧ 1 ≤ s * expLo x ∧
    11 / 200 * (39045 / 10000 + (x + 3 / 2 * s' - 13303 / 10000)) ^ 3 *
      (x + 3 / 2 * s' - 13303 / 10000) * (s' * (s' + 2) ^ 2) ≤
      (1 + s) ^ 3 * (2 - 2 * s' - s' ^ 2) ^ 2)

/-- The statement of the first inequality. -/
def Ineq1 (t : ℝ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → D ≤ t - log (log t) - 2.3303 →
    0.055 * (3.9045 + D) ^ 3 * D ≤ (t - 1 / log t) ^ 2 * (t * (t - 1))

lemma log_upper {s : ℝ} (hs : 0 < s) : log (1 + s) ≤ s * (s + 2) / (2 * (1 + s)) := by
  -- `log x ≤ (x - 1/x)/2` for `x ≥ 1`
  have key : ∀ y ∈ Ici (0 : ℝ), 0 ≤ y * (y + 2) / (2 * (1 + y)) - log (1 + y) := by
    have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => y * (y + 2) / (2 * (1 + y)) - log (1 + y))
        (y ^ 2 / (2 * (1 + y) ^ 2)) y := by
      intro y hy
      have hy' : (0 : ℝ) < 1 + y := by have : (0 : ℝ) ≤ y := hy; linarith
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add 1
      have h2 := ((hasDerivAt_id y).mul ((hasDerivAt_id y).add_const 2)).div (h1.const_mul 2)
        (by positivity)
      refine HasDerivAt.congr_deriv (h2.sub (h1.log hy'.ne')) ?_
      simp only [id, Pi.mul_apply]; field_simp; ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y (interior_subset hy)).deriv]; positivity)
    intro y hy
    have := hm (mem_Ici.mpr le_rfl) hy hy
    simpa using this
  linarith [key s hs.le]

lemma log_lower {s : ℝ} (hs : 0 < s) : 2 * s / (2 + s) ≤ log (1 + s) := by
  have key : ∀ y ∈ Ici (0 : ℝ), 0 ≤ log (1 + y) - 2 * y / (2 + y) := by
    have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => log (1 + y) - 2 * y / (2 + y))
        (y ^ 2 / ((1 + y) * (2 + y) ^ 2)) y := by
      intro y hy
      have hy0 : (0 : ℝ) ≤ y := hy
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add 1
      have h1' : HasDerivAt (fun y : ℝ => 2 + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add 2
      have h2 := ((hasDerivAt_id y).const_mul 2).div h1' (by positivity)
      refine HasDerivAt.congr_deriv ((h1.log (by positivity)).sub h2) ?_
      simp only [id]; field_simp; ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have : (0 : ℝ) ≤ y := interior_subset hy
        rw [(hd y (interior_subset hy)).deriv]; positivity)
    intro y hy
    have := hm (mem_Ici.mpr le_rfl) hy hy
    simpa using this
  linarith [key s hs.le]

/-- Bounds for the two sides of `Ineq1` at `t = 1 + s`. -/
lemma near_one_bounds {s x : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hx : 1 ≤ s * exp x) :
    1 + s - log (log (1 + s)) - 2.3303 ≤ x + 3 / 2 * s - 1.3303 ∧
    (1 + s) ^ 3 * (2 - 2 * s - s ^ 2) ^ 2 / (s * (s + 2) ^ 2) ≤
      (1 + s - 1 / log (1 + s)) ^ 2 * ((1 + s) * (1 + s - 1)) := by
  have hl := log_lower hs
  have hu := log_upper hs
  have hl0 : 0 < log (1 + s) := lt_of_lt_of_le (by positivity) hl
  constructor
  · have h1 : log (2 * s / (2 + s)) ≤ log (log (1 + s)) := log_le_log (by positivity) hl
    have h2 : log (2 * s / (2 + s)) = log s - log (1 + s / 2) := by
      rw [← log_div hs.ne' (by positivity)]; congr 1; field_simp
    have h3 : log (1 + s / 2) ≤ s / 2 := by
      have := log_le_sub_one_of_pos (show 0 < 1 + s / 2 by positivity); linarith
    have h4 : -log s ≤ x := by
      have := log_le_log one_pos hx
      rw [log_one, log_mul hs.ne' (exp_pos _).ne', log_exp] at this; linarith
    linarith
  · have h1 : (1 + s) * (2 - 2 * s - s ^ 2) / (s * (s + 2)) ≤ 1 / log (1 + s) - (1 + s) := by
      have : 2 * (1 + s) / (s * (s + 2)) ≤ 1 / log (1 + s) := by
        rw [div_le_div_iff₀ (by positivity) hl0]
        rw [le_div_iff₀ (by positivity)] at hu; linarith
      have e : (1 + s) * (2 - 2 * s - s ^ 2) / (s * (s + 2)) =
          2 * (1 + s) / (s * (s + 2)) - (1 + s) := by field_simp; ring
      linarith
    have h0 : 0 ≤ (1 + s) * (2 - 2 * s - s ^ 2) / (s * (s + 2)) := by
      have : 0 ≤ 2 - 2 * s - s ^ 2 := by nlinarith
      positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    calc (1 + s) ^ 3 * (2 - 2 * s - s ^ 2) ^ 2 / (s * (s + 2) ^ 2)
        = ((1 + s) * (2 - 2 * s - s ^ 2) / (s * (s + 2))) ^ 2 * ((1 + s) * s) := by
          field_simp
      _ ≤ (1 / log (1 + s) - (1 + s)) ^ 2 * ((1 + s) * s) := by gcongr
      _ = _ := by ring

lemma good1_spec (s s' x : ℚ) (h : good1 s s' x = true) (u : ℝ) (h1 : (s : ℝ) ≤ u)
    (h2 : u ≤ s') : Ineq1 (1 + u) := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := of_decide_eq_true h
  have g0' : (0 : ℝ) < s := by exact_mod_cast g0
  have hu : 0 < u := g0'.trans_le h1
  have g1' : (s' : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).mpr g1; push_cast at this; exact this
  have hx : 1 ≤ u * exp (x : ℝ) := by
    have h3 : (1 : ℝ) ≤ s * expLo x := by exact_mod_cast g3
    have h4 := expLo_le g2
    calc (1 : ℝ) ≤ s * expLo x := h3
      _ ≤ s * exp (x : ℝ) := by gcongr
      _ ≤ u * exp (x : ℝ) := by gcongr
  obtain ⟨b1, b2⟩ := near_one_bounds hu (h2.trans g1') hx
  intro D hD0 hD
  refine le_trans ?_ b2
  have g4' : (11 / 200 : ℝ) * (39045 / 10000 + (x + 3 / 2 * s' - 13303 / 10000)) ^ 3 *
      (x + 3 / 2 * s' - 13303 / 10000) * (s' * (s' + 2) ^ 2) ≤
      (1 + s) ^ 3 * (2 - 2 * s' - (s' : ℝ) ^ 2) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr g4; push_cast at this; exact this
  set d : ℝ := x + 3 / 2 * s' - 13303 / 10000 with hd
  have hDd : D ≤ d := by rw [hd]; norm_num at b1 hD ⊢; linarith
  have hd0 : 0 ≤ d := hD0.trans hDd
  have hs' : (0 : ℝ) < s' := hu.trans_le h2
  rw [le_div_iff₀ (by positivity)]
  have hpos : 0 ≤ 2 - 2 * (s' : ℝ) - (s' : ℝ) ^ 2 := by nlinarith
  calc 0.055 * (3.9045 + D) ^ 3 * D * (u * (u + 2) ^ 2)
      ≤ 0.055 * (3.9045 + d) ^ 3 * d * (s' * (s' + 2) ^ 2) := by gcongr
    _ = 11 / 200 * (39045 / 10000 + d) ^ 3 * d * (s' * (s' + 2) ^ 2) := by norm_num
    _ ≤ (1 + s) ^ 3 * (2 - 2 * s' - (s' : ℝ) ^ 2) ^ 2 := g4'
    _ ≤ (1 + u) ^ 3 * (2 - 2 * u - u ^ 2) ^ 2 := by
        gcongr

def slices1 : List (ℚ × ℚ) :=
  [(1/400, 599147/100000), (187/50000, 558867/100000), (7/1250, 518499/100000), (839/100000,
   59759/12500), (629/50000, 87513/20000), (107/6250, 406751/100000), (1079/50000, 383599/100000),
   (641/25000, 366361/100000), (1487/50000, 351527/100000), (3379/100000, 8469/2500),
   (3839/100000, 81499/25000), (4283/100000, 78763/25000), (4779/100000, 152047/50000),
   (1333/25000, 58629/20000), (5949/100000, 56439/20000), (6637/100000, 67813/25000), (1481/20000,
   130151/50000), (4131/50000, 249351/100000), (4609/50000, 119201/50000), (2057/20000,
   227449/100000), (5843/50000, 107339/50000), (6639/50000, 201907/100000), (15087/100000,
   94567/50000), (3501/20000, 174269/100000), (2031/10000, 79703/50000), (4713/20000,
   144541/100000), (13671/50000, 5187/4000), (31067/100000, 116903/100000), (4333/12500,
   105947/100000), (9/25, 0)]

lemma ineq1_mid {u : ℝ} (h1 : 1 / 400 < u) (h2 : u ≤ 9 / 25) : Ineq1 (1 + u) := by
  have hc : okChain good1 slices1 = true := by decide +kernel
  have he : endOf slices1 = 9 / 25 := by decide +kernel
  refine cover_chain (P := fun u => Ineq1 (1 + u)) good1_spec _ _ hc u ?_ ?_
  · push_cast; exact h1
  · refine h2.trans (le_of_eq ?_)
    have := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at this; exact this.symm

/-- Comparison of `exp` with a quartic. -/
lemma exp_quartic {z : ℝ} (hz : 0 ≤ z) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 ≤ exp z := by
  have := sum_le_exp_of_nonneg hz 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this; linarith

lemma ineq1_small {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1 / 400) : Ineq1 (1 + u) := by
  set x := -log u with hx
  have hxu : u * exp x = 1 := by rw [hx, exp_neg, exp_log h0]; field_simp
  have h6 : (5.99 : ℝ) ≤ x := by
    have e : exp (5.99 : ℝ) ≤ 400 := by
      have := exp_le_of_check (599 / 100) 8 12 400 (by decide +kernel)
      push_cast at this; norm_num at this ⊢; linarith
    have := log_le_log h0 h1
    have h3 : log (1 / 400 : ℝ) ≤ -5.99 := by
      rw [one_div, log_inv, neg_le_neg_iff, le_log_iff_exp_le (by norm_num)]; exact e
    rw [hx]; linarith
  obtain ⟨b1, b2⟩ := near_one_bounds h0 (by linarith) hxu.ge
  intro D hD0 hD
  refine le_trans ?_ b2
  have hDd : D ≤ x - 1.32 := by linarith
  have e : exp x = 1 / u := by rw [eq_div_iff h0.ne']; linarith
  have hexp : 390 * (1 + (x - 5.99) + (x - 5.99) ^ 2 / 2 + (x - 5.99) ^ 3 / 6 + (x - 5.99) ^ 4 / 24)
      ≤ exp x := by
    have h2 := exp_quartic (show 0 ≤ x - 5.99 by linarith)
    have h3 : (390 : ℝ) ≤ exp 5.99 := by
      have := exp_ge_of_check (599 / 100) 8 12 390 (by decide +kernel)
      push_cast at this; norm_num at this ⊢; linarith
    have h4 : exp x = exp 5.99 * exp (x - 5.99) := by rw [← exp_add]; congr 1; ring
    rw [h4]
    have h0 : 0 ≤ 1 + (x - 5.99) + (x - 5.99) ^ 2 / 2 + (x - 5.99) ^ 3 / 6 + (x - 5.99) ^ 4 / 24 := by
      have : 0 ≤ x - 5.99 := by linarith
      positivity
    exact mul_le_mul h3 h2 h0 (exp_pos _).le
  have h5 : 0.055 * (3.9045 + D) ^ 3 * D ≤ 0.95 * exp x := by
    calc 0.055 * (3.9045 + D) ^ 3 * D ≤ 0.055 * (3.9045 + (x - 1.32)) ^ 3 * (x - 1.32) := by
          have : 0 ≤ x - 1.32 := by linarith
          gcongr
      _ ≤ 0.95 * (390 * (1 + (x - 5.99) + (x - 5.99) ^ 2 / 2 + (x - 5.99) ^ 3 / 6
            + (x - 5.99) ^ 4 / 24)) := by
          obtain ⟨z, hz⟩ : ∃ z, z = x - 5.99 := ⟨_, rfl⟩
          have hz0 : 0 ≤ z := by linarith
          have e1 : x = z + 5.99 := by linarith
          rw [e1]; ring_nf
          have := pow_nonneg hz0 2; have := pow_nonneg hz0 3; have := pow_nonneg hz0 4
          linarith
      _ ≤ 0.95 * exp x := by gcongr
  refine h5.trans ?_
  rw [e, le_div_iff₀ (by positivity)]
  have : 0.95 * (1 / u) * (u * (u + 2) ^ 2) = 0.95 * (u + 2) ^ 2 := by field_simp
  rw [this]
  have h7 : (0.997 * 2) ^ 2 ≤ (2 - 2 * u - u ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); nlinarith
  have h8 : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
  calc 0.95 * (u + 2) ^ 2 ≤ 1 * (0.997 * 2) ^ 2 := by nlinarith
    _ ≤ (1 + u) ^ 3 * (2 - 2 * u - u ^ 2) ^ 2 := by gcongr

/-! ### The second inequality -/

/-- Upper Taylor bound for `exp` on `[0, 1]`. -/
def expHi (q : ℚ) : ℚ := (tay q 8).2 + (tay q 8).1 * 9 / 8

lemma le_expHi {q : ℚ} (hq : 0 ≤ q) (h1 : q ≤ 1) : exp q ≤ (expHi q : ℝ) := by
  refine exp_le_of_check q 1 8 _ ⟨hq, by norm_num, by norm_num, by simpa using h1, ?_⟩
  simp only [expHi, Nat.cast_one, div_one, pow_one]
  norm_num

def good2 (Z Z' : ℚ) (p : ℚ × ℚ) : Bool :=
  decide (1 ≤ Z ∧ 0 < p.1 ∧ 0 ≤ p.2 ∧ p.1 * expHi (1 / Z) ≤ 1 ∧ Z' ≤ expLo p.2 ∧
    0 ≤ 4 * (20734 / 100000 * (25736 / 10000 + p.2)) - 3 * p.1 ∧
    104 / 100 * (20734 / 100000 * (25736 / 10000 + p.2)) *
      (4 * (20734 / 100000 * (25736 / 10000 + p.2)) - 3 * p.1) * (1 + 2 * p.2) ≤
      p.1 ^ 2 * (p.1 + Z))

/-- The statement of the second inequality, with `s = e^(-1/Z)`. -/
def Ineq2 (Z : ℝ) : Prop :=
  1.04 * (0.20734 * (2.5736 + log Z)) *
    (4 * (0.20734 * (2.5736 + log Z)) - 3 * exp (-(1 / Z))) * (1 + 2 * log Z) ≤
    exp (-(1 / Z)) ^ 2 * (exp (-(1 / Z)) + Z)

/-- Monotonicity step common to all ranges of `Z`. -/
lemma ineq2_of {Z q x : ℝ} (hZ : 1 ≤ Z) (hq0 : 0 < q) (hq : q ≤ exp (-(1 / Z))) (hx : log Z ≤ x)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ Z)
    (h : 1.04 * (0.20734 * (2.5736 + x)) * (4 * (0.20734 * (2.5736 + x)) - 3 * q) * (1 + 2 * x) ≤
      q ^ 2 * (q + Y)) (hpos : 0 ≤ 4 * (0.20734 * (2.5736 + x)) - 3 * q) : Ineq2 Z := by
  have h0 := log_nonneg hZ
  unfold Ineq2
  have h1 : 4 * (0.20734 * (2.5736 + log Z)) - 3 * exp (-(1 / Z)) ≤
      4 * (0.20734 * (2.5736 + x)) - 3 * q := by linarith
  calc 1.04 * (0.20734 * (2.5736 + log Z)) *
        (4 * (0.20734 * (2.5736 + log Z)) - 3 * exp (-(1 / Z))) * (1 + 2 * log Z)
      ≤ 1.04 * (0.20734 * (2.5736 + log Z)) *
        (4 * (0.20734 * (2.5736 + x)) - 3 * q) * (1 + 2 * log Z) := by gcongr
    _ ≤ 1.04 * (0.20734 * (2.5736 + x)) * (4 * (0.20734 * (2.5736 + x)) - 3 * q) * (1 + 2 * x) := by
        have hx0 : 0 ≤ x := h0.trans hx
        have h2 : 0 ≤ 1.04 * (0.20734 * (2.5736 + x)) * (4 * (0.20734 * (2.5736 + x)) - 3 * q) := by
          positivity
        gcongr
    _ ≤ q ^ 2 * (q + Y) := h
    _ ≤ exp (-(1 / Z)) ^ 2 * (exp (-(1 / Z)) + Z) := by gcongr

lemma good2_spec (Z Z' : ℚ) (p : ℚ × ℚ) (h : good2 Z Z' p = true) (u : ℝ) (h1 : (Z : ℝ) ≤ u)
    (h2 : u ≤ Z') : Ineq2 u := by
  obtain ⟨q, x⟩ := p
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := of_decide_eq_true h
  simp only at g1 g2 g3 g4 g5 g6
  have cast : ∀ {y z : ℚ}, y ≤ z → (y : ℝ) ≤ z := fun h => by exact_mod_cast h
  have g0' : (1 : ℝ) ≤ Z := by exact_mod_cast g0
  have g1' : (0 : ℝ) < q := by exact_mod_cast g1
  have hZ0 : (0 : ℝ) < Z := by linarith
  refine ineq2_of (g0'.trans h1) g1' (q := q) (x := x) (Y := Z) ?_ ?_ hZ0.le h1 ?_ ?_
  · have e1 := le_expHi (q := 1 / Z) (by positivity) (by rw [div_le_one (by linarith)]; exact g0)
    have e2 := cast g3
    push_cast at e1 e2
    have e3 : (q : ℝ) * exp (1 / Z) ≤ 1 := le_trans (by gcongr) e2
    have e4 : (q : ℝ) ≤ exp (-(1 / Z)) := by
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]; exact e3
    refine e4.trans (exp_le_exp.mpr ?_)
    have := one_div_le_one_div_of_le hZ0 h1
    linarith
  · rw [log_le_iff_le_exp (by linarith)]
    exact h2.trans ((cast g4).trans (expLo_le g2))
  · have := cast g6; push_cast at this; norm_num at this ⊢; linarith
  · have := cast g5; push_cast at this; norm_num at this ⊢; linarith

def slices2 : List (ℚ × ℚ × ℚ) :=
  [(261/50, 41283/50000, 166639/100000), (5293/1000, 2587/3125, 168269/100000), (269/50,
   83037/100000, 42473/25000), (1367/250, 41643/50000, 85897/50000), (5573/1000, 41787/50000,
   174047/100000), (57/10, 20977/25000, 176679/100000), (1463/250, 21073/25000, 7191/4000),
   (1509/250, 21183/25000, 183419/100000), (313/50, 21309/25000, 93529/50000), (1623/250,
   21431/25000, 47831/25000), (271/40, 86277/100000, 196333/100000), (7123/1000, 86901/100000,
   40439/20000), (7553/1000, 87599/100000, 209063/100000), (809/100, 22093/25000, 21593/10000),
   (1733/200, 891/1000, 44793/20000), (939/100, 89897/100000, 233351/100000), (5157/500,
   90759/100000, 48861/20000), (2877/250, 91677/100000, 257071/100000), (523/40, 23159/25000,
   67983/25000), (1517/100, 4681/5000, 72301/25000), (1803/100, 23651/25000, 312391/100000),
   (4547/200, 5981/6250, 343231/100000), (7737/250, 4841/5000, 11993/3125), (46421/1000,
   24467/25000, 424321/100000), (69631/1000, 49287/50000, 116217/25000), (52223/500, 99047/100000,
   505413/100000), (39167/250, 99363/100000, 545959/100000), (235001/1000, 3983/4000,
   293253/50000), (352501/1000, 24929/25000, 599147/100000), (400, 0, 0)]

lemma ineq2_mid {u : ℝ} (h1 : 5.22 < u) (h2 : u ≤ 400) : Ineq2 u := by
  have hc : okChain good2 slices2 = true := by decide +kernel
  have he : endOf slices2 = 400 := by decide +kernel
  refine cover_chain good2_spec _ _ hc u ?_ ?_
  · push_cast; norm_num at h1 ⊢; linarith
  · refine h2.trans (le_of_eq ?_)
    have := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at this; exact this.symm

lemma ineq2_large {Z : ℝ} (h1 : 400 ≤ Z) : Ineq2 Z := by
  have hZ0 : 0 < Z := by linarith
  have hx : (5.99 : ℝ) ≤ log Z := by
    rw [le_log_iff_exp_le hZ0]
    have := exp_le_of_check (599 / 100) 8 12 400 (by decide +kernel)
    push_cast at this; norm_num at this ⊢; linarith
  have hexp : 390 * (1 + (log Z - 5.99) + (log Z - 5.99) ^ 2 / 2 + (log Z - 5.99) ^ 3 / 6
      + (log Z - 5.99) ^ 4 / 24) ≤ Z := by
    have h2 := exp_quartic (show 0 ≤ log Z - 5.99 by linarith)
    have h3 : (390 : ℝ) ≤ exp 5.99 := by
      have := exp_ge_of_check (599 / 100) 8 12 390 (by decide +kernel)
      push_cast at this; norm_num at this ⊢; linarith
    have h4 : Z = exp 5.99 * exp (log Z - 5.99) := by
      rw [← exp_add]; rw [show 5.99 + (log Z - 5.99) = log Z by ring, exp_log hZ0]
    have h0 : 0 ≤ 1 + (log Z - 5.99) + (log Z - 5.99) ^ 2 / 2 + (log Z - 5.99) ^ 3 / 6
        + (log Z - 5.99) ^ 4 / 24 := by
      have : 0 ≤ log Z - 5.99 := by linarith
      positivity
    calc _ ≤ exp 5.99 * exp (log Z - 5.99) := mul_le_mul h3 h2 h0 (exp_pos _).le
      _ = Z := h4.symm
  have hq : (0.99 : ℝ) ≤ exp (-(1 / Z)) := by
    have := add_one_le_exp (-(1 / Z))
    have h3 : 1 / Z ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  refine ineq2_of (by linarith) (by norm_num) hq le_rfl hZ0.le le_rfl ?_ (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = log Z - 5.99 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by linarith
  have e1 : log Z = z + 5.99 := by linarith
  rw [e1] at hexp ⊢
  rw [show z + 5.99 - 5.99 = z by ring] at hexp
  refine le_trans ?_ (show (0.99 : ℝ) ^ 2 * (0.99 + 390 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) ≤ _
    by gcongr)
  ring_nf
  have := pow_nonneg hz0 2; have := pow_nonneg hz0 3; have := pow_nonneg hz0 4
  linarith

theorem ineq2 {Z : ℝ} (h : 5.22 < Z) : Ineq2 Z :=
  (le_or_gt Z 400).elim (ineq2_mid h) fun h => ineq2_large h.le

end Crisis
