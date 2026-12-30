module

public import CrisisDigits

/-!
# The one-variable inequality behind Proposition 9 near `t = 1`

It is proved by covering the range of the variable by finitely many intervals. On each interval a
rational inequality is checked by the kernel; the end `t → 1` is treated by Taylor's formula.
-/

@[expose] public section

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

/-! ### The inequality -/

/-- Lower Taylor bound for `exp`, used in the checks below. -/
def expLo (q : ℚ) : ℚ := (tay (q / 8) 12).2 ^ 8

lemma expLo_le {q : ℚ} (hq : 0 ≤ q) : (expLo q : ℝ) ≤ exp q :=
  exp_ge_of_check q 8 12 _ ⟨hq, by norm_num, le_rfl⟩

def good1 (s s' x : ℚ) : Bool :=
  decide (0 < s ∧ s' ≤ 1 / 2 ∧ 0 ≤ x ∧ 1 ≤ s * expLo x ∧
    63 / 1000 * (39045 / 10000 + (x + 3 / 2 * s' - 13303 / 10000)) ^ 3 *
      (x + 3 / 2 * s' - 13303 / 10000) * (s' * (s' + 2) ^ 2) ≤
      (1 + s) ^ 3 * (2 - 2 * s' - s' ^ 2) ^ 2)

/-- The statement of the inequality. -/
def Ineq1 (t : ℝ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → D ≤ t - log (log t) - 2.3303 →
    0.063 * (3.9045 + D) ^ 3 * D ≤ (t - 1 / log t) ^ 2 * (t * (t - 1))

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
  have g4' : (63 / 1000 : ℝ) * (39045 / 10000 + (x + 3 / 2 * s' - 13303 / 10000)) ^ 3 *
      (x + 3 / 2 * s' - 13303 / 10000) * (s' * (s' + 2) ^ 2) ≤
      (1 + s) ^ 3 * (2 - 2 * s' - (s' : ℝ) ^ 2) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr g4; push_cast at this; exact this
  set d : ℝ := x + 3 / 2 * s' - 13303 / 10000 with hd
  have hDd : D ≤ d := by rw [hd]; norm_num at b1 hD ⊢; linarith
  have hd0 : 0 ≤ d := hD0.trans hDd
  have hs' : (0 : ℝ) < s' := hu.trans_le h2
  rw [le_div_iff₀ (by positivity)]
  have hpos : 0 ≤ 2 - 2 * (s' : ℝ) - (s' : ℝ) ^ 2 := by nlinarith
  calc 0.063 * (3.9045 + D) ^ 3 * D * (u * (u + 2) ^ 2)
      ≤ 0.063 * (3.9045 + d) ^ 3 * d * (s' * (s' + 2) ^ 2) := by gcongr
    _ = 63 / 1000 * (39045 / 10000 + d) ^ 3 * d * (s' * (s' + 2) ^ 2) := by norm_num
    _ ≤ (1 + s) ^ 3 * (2 - 2 * s' - (s' : ℝ) ^ 2) ^ 2 := g4'
    _ ≤ (1 + u) ^ 3 * (2 - 2 * u - u ^ 2) ^ 2 := by
        gcongr

/-- End points `s` of the slices, each with an upper bound for `ln (1/s)`, in units of `10⁻⁵`. -/
def slices1 : List (ℚ × ℚ) :=
  ([(250, 599148), (526, 524764), (823, 479998), (1108, 450263), (1370, 429037), (1606, 413144),
   (1818, 400745), (2008, 390805), (2178, 382678), (2332, 375846), (2471, 370056), (2597, 365083),
   (2712, 360750), (2818, 356916), (2916, 353497), (3006, 350457), (3090, 347701), (3168, 345208),
   (3241, 342930), (3309, 340854), (3373, 338938), (3434, 337146), (3491, 335500), (3545, 333965),
   (3596, 332536), (3645, 331183), (3692, 329902), (3737, 328690), (3780, 327546), (3821, 326467),
   (3860, 325452), (3898, 324472), (3934, 323553), (3969, 322667), (4003, 321814), (4036, 320993),
   (4068, 320203), (4099, 319444), (4129, 318715), (4158, 318015), (4187, 317320), (4215, 316654),
   (4242, 316015), (4269, 315381), (4295, 314773), (4321, 314170), (4346, 313593), (4371, 313019),
   (4395, 312472), (4419, 311927), (4442, 311408), (4465, 310892), (4488, 310378), (4511, 309867),
   (4533, 309380), (4555, 308896), (4577, 308414), (4599, 307935), (4620, 307479), (4641, 307026),
   (4662, 306574), (4683, 306125), (4704, 305677), (4725, 305232), (4746, 304788), (4767, 304347),
   (4788, 303907), (4809, 303470), (4830, 303034), (4851, 302600), (4872, 302168), (4893, 301738),
   (4914, 301310), (4935, 300883), (4956, 300459), (4977, 300036), (4999, 299595), (5021, 299156),
   (5043, 298718), (5065, 298283), (5087, 297850), (5110, 297399), (5133, 296949), (5156, 296502),
   (5180, 296038), (5204, 295576), (5228, 295116), (5253, 294639), (5278, 294164), (5304, 293672),
   (5330, 293183), (5357, 292678), (5384, 292175), (5412, 291657), (5441, 291122), (5470, 290591),
   (5500, 290044), (5531, 289482), (5563, 288905), (5596, 288313), (5630, 287708), (5665, 287088),
   (5701, 286454), (5738, 285807), (5776, 285147), (5816, 284457), (5857, 283755), (5900, 283023),
   (5945, 282263), (5992, 281476), (6041, 280662), (6092, 279821), (6145, 278955), (6201, 278047),
   (6260, 277101), (6322, 276115), (6388, 275076), (6457, 274002), (6531, 272863), (6609, 271675),
   (6692, 270427), (6781, 269106), (6876, 267715), (6978, 266242), (7088, 264678), (7207, 263013),
   (7336, 261239), (7476, 259349), (7629, 257323), (7796, 255157), (7980, 252825), (8183, 250313),
   (8408, 247600), (8659, 244659), (8940, 241465), (9257, 237981), (9616, 234176), (10025,
   230010), (10494, 225438), (11035, 220411), (11663, 214876), (12396, 208781), (13257, 202066),
   (14272, 194689), (15473, 186609), (16894, 177823), (18571, 168358), (20535, 158305), (22806,
   147816), (25380, 137122), (28220, 126515), (31251, 116313), (34362, 106823), (36000, 0)] : List
   (ℕ × ℕ)).map
    fun p => ((p.1 : ℚ) / 100000, (p.2 : ℚ) / 100000)

lemma ineq1_mid {u : ℝ} (h1 : 1 / 400 < u) (h2 : u ≤ 9 / 25) : Ineq1 (1 + u) := by
  have hc : okChain good1 slices1 = true := by decide +kernel
  have he : endOf slices1 = 9 / 25 := by decide +kernel
  refine cover_chain (P := fun u => Ineq1 (1 + u)) good1_spec _ _ hc u ?_ ?_
  · push_cast; norm_num at h1 ⊢; exact h1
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
  have h5 : 0.063 * (3.9045 + D) ^ 3 * D ≤ 0.95 * exp x := by
    calc 0.063 * (3.9045 + D) ^ 3 * D ≤ 0.063 * (3.9045 + (x - 1.32)) ^ 3 * (x - 1.32) := by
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

end Crisis
