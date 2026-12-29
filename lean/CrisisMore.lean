import Crisis

/-!
# Supplements to `Crisis.lean`

The parts of Theorem 4, Corollary 5 and Theorem 6 that the first file leaves out:

* `crit_iff`: `-1/w` is the only critical point of `f c` on `ℝ \ {0}`
* `tendsto_fixed_all`: Corollary 5 for all starting points in `(-b, -a)`
* `continuousOn_b`, `tendsto_b_zero`, `tendsto_b_c1`: continuity and limits of `b(c)`
* `not_K_invariant`: `f(K) ⊄ K` for `c < c*`
-/

open Real Set Filter Topology

namespace Crisis

variable {a b c t₀ w : ℝ}

lemma IsOmega.unique {x y : ℝ} (X : IsOmega x) (Y : IsOmega y) : x = y := by
  obtain ⟨z, -, hz⟩ := exists_omega
  rw [hz x X, hz y Y]

lemma hasDerivAt_f_ne (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (f c) (c * exp x * (log |x| + 1 / x)) x := by
  have e : f c = fun x => c * exp x * log x := by funext x; simp [f, log_abs]
  rw [e]
  refine HasDerivAt.congr_deriv
    (((hasDerivAt_exp x).const_mul c).mul (hasDerivAt_log hx)) ?_
  rw [log_abs]; ring

/-- `-1/w` is the only critical point. -/
theorem crit_iff (W : IsOmega w) (hc : 0 < c) {x : ℝ} (hx : x ≠ 0) :
    deriv (f c) x = 0 ↔ x = -(1 / w) := by
  constructor
  · intro h
    rw [(hasDerivAt_f_ne c hx).deriv] at h
    have hp : c * exp x ≠ 0 := by have := exp_pos x; positivity
    have h1 : log |x| + 1 / x = 0 := (mul_eq_zero.mp h).resolve_left hp
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg] at h1
      have hy : 0 < -x := by linarith
      have h2 : log (-x) = 1 / (-x) := by rw [one_div_neg_eq_neg_one_div]; linarith
      have hI : IsOmega (1 / (-x)) := by
        refine ⟨by positivity, ?_⟩
        rw [← h2, exp_log hy, h2]; field_simp
      have := hI.unique W
      rw [← this]; field_simp
    · rw [abs_of_pos hpos] at h1
      have h2 := log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
      rw [one_div, log_inv, ← one_div] at h2
      linarith
  · rintro rfl
    exact (hasDerivAt_crit W c).deriv

/-- **Corollary 5** in full. -/
theorem tendsto_fixed_all (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) {s : ℝ}
    (S : IsFixed c s) (H : IsCycle c a b) {x : ℝ} (hx : x ∈ Ioo (-b) (-a)) :
    Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s)) := by
  have hs := S.between hc H
  rcases lt_trichotomy x (-s) with h | h | h
  · have := tendsto_fixed ht hc hc1 S H (x := -x) ⟨by linarith, by linarith [hx.1]⟩
    rwa [neg_neg] at this
  · subst h
    have : ∀ n, (f c)^[n] (-s) = -s := fun n => Function.iterate_fixed S.map n
    simp only [this]; exact tendsto_const_nhds
  · have ha : a < -x := by linarith [hx.2]
    have hxs : -x < s := by linarith
    have h0 := H.a_pos.trans ha
    have e : f c x = -(c * r (-x)) := by have := f_neg c (-x); rwa [neg_neg] at this
    have h1 : s < c * r (-x) := by
      have := mul_lt_mul_of_pos_left (r_strictAnti h0 hxs S.lt_one) hc
      rwa [S.eq] at this
    have h2 : c * r (-x) < b := by
      have := mul_lt_mul_of_pos_left (r_strictAnti H.a_pos ha (hxs.trans S.lt_one)) hc
      rwa [H.eq_b] at this
    have := tendsto_fixed ht hc hc1 S H (x := c * r (-x)) ⟨h1, h2⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    refine this.congr fun n => ?_
    rw [Function.iterate_succ_apply, e]

/-! ### Continuity and limits of `b(c)` -/

/-- Every `y ∈ (t₀, 1)` is the outer point of a 2-cycle for some `c ∈ (0, c₁)`. -/
lemma exists_c_of_b (ht : IsT0 t₀) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) :
    ∃ c ∈ Ioo 0 (c1 t₀), ∃ a, IsCycle c a y := by
  have hy0 := ht.pos.trans hy
  have hr := r_pos hy0 hy1
  have h0 : h 0 = 0 := by simp [h]
  obtain ⟨a, ha, hay⟩ := intermediate_value_Icc ht.pos.le (continuous_h.continuousOn (s := Icc 0 t₀))
    (show h y ∈ Icc (h 0) (h t₀) from
      ⟨by rw [h0]; exact (h_pos hy0 hy1).le, (h_anti_right ht le_rfl hy hy1).le⟩)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (by
    rintro rfl; rw [h0] at hay; linarith [h_pos hy0 hy1])
  have hat : a < t₀ := lt_of_le_of_ne ha.2 (by
    rintro rfl; linarith [h_anti_right ht le_rfl hy hy1])
  have hc : 0 < a / r y := by positivity
  have e : a / r y * r y = a := by field_simp
  have H := isCycle_of_zero ht hc hy hy1 (by rw [e]; exact hat)
    (by unfold F; rw [e, hay]; ring)
  refine ⟨a / r y, ⟨hc, ?_⟩, _, H⟩
  by_contra hcon
  exact no_cycle ht (not_lt.mp hcon) ⟨_, _, H⟩

/-- `B` assigns to every `c ∈ (0, c₁)` the outer point `b(c)` of its 2-cycle. -/
def IsB (t₀ : ℝ) (B : ℝ → ℝ) : Prop := ∀ c ∈ Ioo 0 (c1 t₀), ∃ a, IsCycle c a (B c)

lemma exists_isB (ht : IsT0 t₀) : ∃ B, IsB t₀ B := by
  have : ∀ c, ∃ b, c ∈ Ioo 0 (c1 t₀) → ∃ a, IsCycle c a b := by
    intro c
    by_cases hc : c ∈ Ioo 0 (c1 t₀)
    · obtain ⟨a, b, H⟩ := exists_cycle ht hc.1 hc.2
      exact ⟨b, fun _ => ⟨a, H⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose B hB using this
  exact ⟨B, hB⟩

variable {B : ℝ → ℝ}

lemma IsB.strictAntiOn (ht : IsT0 t₀) (hB : IsB t₀ B) : StrictAntiOn B (Ioo 0 (c1 t₀)) := by
  intro x hx y hy hxy
  obtain ⟨a, H⟩ := hB x hx
  obtain ⟨a', H'⟩ := hB y hy
  exact H.anti ht hx.1 hxy H'

lemma IsB.surj (ht : IsT0 t₀) (hB : IsB t₀ B) {y : ℝ} (hy : t₀ < y) (hy1 : y < 1) :
    ∃ c ∈ Ioo 0 (c1 t₀), B c = y := by
  obtain ⟨c, hc, a, H⟩ := exists_c_of_b ht hy hy1
  obtain ⟨a', H'⟩ := hB c hc
  exact ⟨c, hc, (H'.unique ht hc.1 H).2⟩

lemma IsB.mem (ht : IsT0 t₀) (hB : IsB t₀ B) (hc : c ∈ Ioo 0 (c1 t₀)) : B c ∈ Ioo t₀ 1 := by
  obtain ⟨a, H⟩ := hB c hc
  exact ⟨(H.around ht).2, H.b_lt_one⟩

/-- **Theorem 4**: `b(c)` is continuous. -/
theorem continuousOn_b (ht : IsT0 t₀) (hB : IsB t₀ B) : ContinuousOn B (Ioo 0 (c1 t₀)) := by
  intro c hc
  refine ContinuousAt.continuousWithinAt ?_
  have hm := hB.mem ht hc
  have anti := hB.strictAntiOn ht
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hu hm.1)
    obtain ⟨d, hd, e⟩ := hB.surj ht ((le_max_right _ _).trans_lt hy1) (hy2.trans hm.2)
    have hcd : c < d := by
      by_contra hcon
      have := anti.antitoneOn hd hc (not_lt.mp hcon); rw [e] at this; linarith
    filter_upwards [Ioo_mem_nhds hc.1 hcd] with x hx
    have := anti ⟨hx.1, hx.2.trans hd.2⟩ hd hx.2
    rw [e] at this
    exact ((le_max_left _ _).trans_lt hy1).trans this
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hu hm.2)
    obtain ⟨d, hd, e⟩ := hB.surj ht (hm.1.trans hy1) (hy2.trans_le (min_le_right _ _))
    have hdc : d < c := by
      by_contra hcon
      have := anti.antitoneOn hc hd (not_lt.mp hcon); rw [e] at this; linarith
    filter_upwards [Ioo_mem_nhds hdc hc.2] with x hx
    have := anti hd ⟨hd.1.trans hx.1, hx.2⟩ hx.1
    rw [e] at this
    exact this.trans (hy2.trans_le (min_le_left _ _))

/-- **Theorem 4**: `b(c) → 1` as `c → 0`. -/
theorem tendsto_b_zero (ht : IsT0 t₀) (hB : IsB t₀ B) : Tendsto B (𝓝[>] 0) (𝓝 1) := by
  have h01 : Ioo 0 (c1 t₀) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (c1_pos ht)
  rw [tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hu ht.lt_one)
    obtain ⟨d, hd, e⟩ := hB.surj ht ((le_max_right _ _).trans_lt hy1) hy2
    filter_upwards [Ioo_mem_nhdsGT hd.1] with x hx
    have := hB.strictAntiOn ht ⟨hx.1, hx.2.trans hd.2⟩ hd hx.2
    rw [e] at this
    exact ((le_max_left _ _).trans_lt hy1).trans this
  · intro u hu
    filter_upwards [h01] with x hx
    exact (hB.mem ht hx).2.trans hu

/-- **Theorem 4**: `b(c) → t₀` as `c → c₁`. -/
theorem tendsto_b_c1 (ht : IsT0 t₀) (hB : IsB t₀ B) : Tendsto B (𝓝[<] (c1 t₀)) (𝓝 t₀) := by
  have h01 : Ioo 0 (c1 t₀) ∈ 𝓝[<] (c1 t₀) := Ioo_mem_nhdsLT (c1_pos ht)
  rw [tendsto_order]
  constructor
  · intro u hu
    filter_upwards [h01] with x hx
    exact hu.trans (hB.mem ht hx).1
  · intro u hu
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hu ht.lt_one)
    obtain ⟨d, hd, e⟩ := hB.surj ht hy1 (hy2.trans_le (min_le_right _ _))
    filter_upwards [Ioo_mem_nhdsLT hd.2] with x hx
    have := hB.strictAntiOn ht hd ⟨hd.1.trans hx.1, hx.2⟩ hx.1
    rw [e] at this
    exact this.trans (hy2.trans_le (min_le_left _ _))

/-! ### Position of `β(c)` relative to `b(c)` -/

lemma beta_lt_b (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : cs < c1 t₀) (C : IsCrisis w cs)
    (hc : 0 < c) (hlt : c < cs) (H : IsCycle c a b) : beta w c < b := by
  obtain ⟨a', b', H'⟩ := exists_cycle ht (hc.trans hlt) hcs
  have h1 := C.cycle_eq W ht (hc.trans hlt) H'
  have h2 := H.anti ht hc hlt H'
  have h3 := beta_strictMono W hc.le hlt (by linarith [c1_lt ht])
  linarith

lemma b_le_beta (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) : b ≤ beta w c := by
  rcases hle.lt_or_eq with h | h
  · obtain ⟨a', b', H'⟩ := exists_cycle ht hcs (h.trans hc1)
    have h1 := C.cycle_eq W ht hcs H'
    have h2 := H'.anti ht hcs h H
    have h3 := beta_strictMono W hcs.le h (by linarith [c1_lt ht])
    linarith
  · subst h; exact (C.cycle_eq W ht hcs H).ge

lemma fixed_lt_beta (W : IsOmega w) (ht : IsT0 t₀) (hc : 0 < c) (hc1 : c < c1 t₀) {s : ℝ}
    (S : IsFixed c s) : s < beta w c := by
  have hk := kap_pos W
  have hk2 := kap_lt W
  have hst : s < t₀ := (S.lt_t0_iff ht hc).mpr hc1
  have h1 : 1 ≤ r t₀ := by
    have e := c1_mul_r ht
    have h2 : c1 t₀ ≤ t₀ := by
      unfold c1
      have h3 : (1 - t₀) * exp t₀ ≤ 1 := by
        calc (1 - t₀) * exp t₀ ≤ exp (-t₀) * exp t₀ := by
              gcongr; exact one_sub_le_exp_neg t₀
          _ = 1 := by rw [← exp_add]; simp
      have := ht.pos
      nlinarith
    have h3 := c1_pos ht
    by_contra hcon; push Not at hcon
    nlinarith
  have h2 : r t₀ < r s := r_strictAnti S.pos hst ht.lt_one
  have h3 : kap w * c < s := by rw [← S.eq]; nlinarith
  have h4 : L s < L (kap w * c) := by
    unfold L; linarith [log_lt_log (by positivity : 0 < kap w * c) h3]
  have hLs := L_pos S.pos S.lt_one
  have h5 : 1 ≤ exp (kap w * c) := one_le_exp (by positivity)
  have h6 : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith [S.pos])
  calc s = c * (exp (-s) * L s) := S.eq.symm
    _ ≤ c * (1 * L s) := by gcongr
    _ < c * (1 * L (kap w * c)) := by gcongr
    _ ≤ c * (exp (kap w * c) * L (kap w * c)) := by
        have : 0 < L (kap w * c) := hLs.trans h4
        gcongr
    _ = beta w c := by unfold beta; ring

/-- **Theorem 6 (2)**: for `c < c*` the set `K` is not invariant: the critical value `κ c ∈ K`
is mapped to `-β(c) ∈ (-b, -s)`. -/
theorem not_K_invariant (W : IsOmega w) (ht : IsT0 t₀) {cs : ℝ} (hcs : cs < c1 t₀)
    (C : IsCrisis w cs) (hc : 0 < c) (hlt : c < cs) (H : IsCycle c a b) :
    ∃ x ∈ K w c a b, f c x ∉ K w c a b ∧ f c x ≠ 0 := by
  obtain ⟨s, S, -⟩ := existsUnique_fixed hc
  have h1 := beta_lt_b W ht hcs C hc hlt H
  have h2 := fixed_lt_beta W ht hc (hlt.trans hcs) S
  have h3 := S.between hc H
  have h4 := S.pos
  have hk := kap_pos W
  refine ⟨kap w * c, Or.inr ⟨by positivity, le_rfl⟩, ?_, ?_⟩
  · rw [f_kap W hc]
    rintro ((h | h) | h)
    · linarith [mem_Iic.mp h]
    · linarith [h.1]
    · linarith [h.1]
  · rw [f_kap W hc]; linarith

end Crisis
