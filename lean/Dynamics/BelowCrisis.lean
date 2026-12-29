import Dynamics.Orbits

/-!
# Theorem 13: below the crisis almost every orbit converges to the fixed point
-/

open Real Set Transfer MeasureTheory Filter Topology

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t s q : ℝ}

/-! ### The fixed point `q > 1` -/

lemma f_gt (hx : 1 < t) (c : ℝ) : f c t = c * exp t * log t := by
  unfold f; rw [abs_of_pos (by linarith)]

lemma ratio_strict (hc : 0 < c) : StrictMonoOn (fun x => f c x / x) (Ioi 1) := by
  have hd : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun x => f c x / x)
      (c * exp x * (log x * (x - 1) + 1) / x ^ 2) x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : x ≠ 0 := by linarith
    refine HasDerivAt.congr_deriv ((hasDerivAt_f_ne c hx0).div (hasDerivAt_id x) hx0) ?_
    rw [f_gt hx1, abs_of_pos (by linarith)]; field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx1 : 1 < x := hx
  rw [(hd x hx).deriv]
  have := log_pos hx1
  have : 0 < x - 1 := by linarith
  positivity

/-- There is exactly one fixed point in `(1, ∞)`. -/
theorem existsUnique_q (hc : 0 < c) : ∃! q, 1 < q ∧ f c q = q := by
  have hcont : ContinuousOn (fun x => f c x / x) (Ici 1) := fun x hx => by
    have hx1 : (1 : ℝ) ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    exact ((hasDerivAt_f_ne c hx0).continuousAt.div continuousAt_id hx0).continuousWithinAt
  -- a point where the quotient exceeds `1`
  obtain ⟨X, hX1, hX⟩ : ∃ X, 1 < X ∧ 1 ≤ f c X / X := by
    refine ⟨3 + 2 / c, by have : 0 < 2 / c := by positivity
                          linarith, ?_⟩
    have h0 : 0 < 2 / c := by positivity
    set X := 3 + 2 / c with hX
    have h1 : 1 ≤ log X := one_lt_log_three.le.trans (log_le_log (by norm_num) (by linarith))
    have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ X by linarith)
    have h3 : 2 ≤ c * X := by rw [hX]; field_simp; linarith
    rw [f_gt (by linarith), one_le_div (by linarith)]
    have h4 : 0 < exp X := exp_pos X
    calc X ≤ c * (X ^ 2 / 2) := by nlinarith
      _ ≤ c * exp X := by gcongr; linarith
      _ ≤ c * exp X * log X := le_mul_of_one_le_right (by positivity) h1
  have h1 : f c 1 / 1 = 0 := by unfold f; simp
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc hX1.le (hcont.mono Icc_subset_Ici_self)
    (show (1 : ℝ) ∈ Icc (f c 1 / 1) (f c X / X) from ⟨by rw [h1]; norm_num, hX⟩)
  have hq1 : 1 < q := lt_of_le_of_ne hq.1 fun h => by
    simp only [← h, h1] at e; norm_num at e
  have hfix : ∀ y, 1 < y → (f c y / y = 1 ↔ f c y = y) := fun y hy => div_eq_one_iff_eq (by linarith)
  refine ⟨q, ⟨hq1, (hfix q hq1).mp e⟩, fun y hy => ?_⟩
  exact (ratio_strict hc).injOn hy.1 hq1 (by simp only [e]; exact (hfix y hy.1).mpr hy.2)

lemma f_gt_self (hc : 0 < c) (hq : 1 < q) (hfq : f c q = q) {x : ℝ} (hx : q < x) : x < f c x := by
  have h := ratio_strict hc (mem_Ioi.mpr hq) (mem_Ioi.mpr (hq.trans hx)) hx
  simp only [hfq, div_self (by linarith : q ≠ 0)] at h
  rwa [one_lt_div (by linarith)] at h

lemma f_lt_self (hc : 0 < c) (hq : 1 < q) (hfq : f c q = q) {x : ℝ} (h1 : 1 < x) (hx : x < q) :
    f c x < x := by
  have h := ratio_strict hc (mem_Ioi.mpr h1) (mem_Ioi.mpr hq) hx
  simp only [hfq, div_self (by linarith : q ≠ 0)] at h
  rwa [div_lt_one (by linarith)] at h

lemma continuousAt_f (c : ℝ) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (f c) x :=
  (hasDerivAt_f_ne c hx).continuousAt

/-- Orbits to the right of `q` escape to infinity. -/
theorem tendsto_atTop_of_gt (hc : 0 < c) (hq : 1 < q) (hfq : f c q = q) {x : ℝ} (hx : q < x) :
    Tendsto (fun n => (f c)^[n] x) atTop atTop := by
  have hgt : ∀ n, x ≤ (f c)^[n] x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (f_gt_self hc hq hfq (hx.trans_le ih)).le
  have hmono : Monotone fun n => (f c)^[n] x := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact (f_gt_self hc hq hfq (hx.trans_le (hgt n))).le
  rcases tendsto_atTop_of_monotone hmono with h | ⟨l, hl⟩
  · exact h
  exfalso
  have h1 : x ≤ l := ge_of_tendsto' hl hgt
  have h2 : Tendsto (fun n => (f c)^[n + 1] x) atTop (𝓝 (f c l)) := by
    simp only [Function.iterate_succ_apply']
    exact (continuousAt_f c (by linarith)).tendsto.comp hl
  have h3 := tendsto_nhds_unique h2 ((tendsto_add_atTop_iff_nat 1).mpr hl)
  linarith [f_gt_self hc hq hfq (hx.trans_le h1)]

/-- Orbits that start in `(1, q)` reach `[0, 1]`. -/
lemma reach (hc : 0 < c) (hq : 1 < q) (hfq : f c q = q) {x : ℝ} (h1 : 1 < x) (hx : x < q) :
    ∃ n, (f c)^[n] x ∈ Icc (0 : ℝ) 1 := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ n, (f c)^[n] x ∈ Ioo 1 q := by
    intro n
    induction n with
    | zero => exact ⟨h1, hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 := f_lt_self hc hq hfq ih.1 ih.2
      have h3 : 0 < f c ((f c)^[n] x) := by
        rw [f_gt ih.1]; have := log_pos ih.1; positivity
      have h4 := hcon (n + 1)
      rw [Function.iterate_succ_apply'] at h4
      refine ⟨?_, h2.trans ih.2⟩
      by_contra h5
      exact h4 ⟨h3.le, not_lt.mp h5⟩
  have hanti : Antitone fun n => (f c)^[n] x := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']; exact (f_lt_self hc hq hfq (hin n).1 (hin n).2).le
  have hlim := tendsto_atTop_ciInf hanti ⟨1, by rintro _ ⟨n, rfl⟩; exact (hin n).1.le⟩
  set l := ⨅ n, (f c)^[n] x
  have h2 : 1 ≤ l := ge_of_tendsto' hlim fun n => (hin n).1.le
  have h3 : l ≤ x := le_of_tendsto' hlim fun n => hanti (Nat.zero_le n)
  have h4 : Tendsto (fun n => (f c)^[n + 1] x) atTop (𝓝 (f c l)) := by
    simp only [Function.iterate_succ_apply']
    exact (continuousAt_f c (by linarith)).tendsto.comp hlim
  have h5 := tendsto_nhds_unique h4 ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  rcases h2.eq_or_lt with h6 | h6
  · rw [← h6] at h5; unfold f at h5; simp at h5
  · linarith [f_lt_self hc hq hfq h6 (h3.trans_lt hx)]

/-! ### The exceptional set -/

/-- Points whose orbit does not converge to `-s`. -/
def Bad (c s : ℝ) : Set ℝ := {x | ¬ Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))}

lemma bad_iterate {x : ℝ} (n : ℕ) (h : (f c)^[n] x ∉ Bad c s) : x ∉ Bad c s := by
  simp only [Bad, mem_ofPred_eq, not_not] at *
  refine (tendsto_add_atTop_iff_nat n).mp (h.congr fun m => ?_)
  rw [← Function.iterate_add_apply]

/-- On `(-∞, -b)` the exceptional set is a null set. -/
lemma bad_left (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    (hc : 0 < c) (hlt : c < cs) (H : IsCycle c a b) (Fs : IsFixed c s) :
    volume (Bad c s ∩ Iio (-b)) = 0 := by
  let i : Idx w t₀ cs c := ⟨c, a, b, ⟨W, T0, hcs, C, hc, hlt.le, H⟩, le_rfl⟩
  obtain ⟨ρ, η, hρ, hη, huni⟩ := uniform (w := w) W T0 hcs ⟨hc, hlt.le⟩
  obtain ⟨S, t₁, t₂, R⟩ := exists_isSys i
  obtain ⟨G, hP⟩ := huni i S t₁ t₂ R
  have hb : 0 < b := i.b_pos
  have hb1 := H.b_lt_one
  have hβ : beta w c < b := beta_lt_b W T0 hcs.2 C hc hlt H
  have hw := one_lt_winv W
  -- there is a hole
  have hh : S.q 1 < S.p 2 := by
    rw [R.p, R.q]
    change eta b t₁ < eta b t₂
    refine eta_lt hb (by linarith [R.h1]) (lt_of_le_of_ne (R.h1'.trans R.h2) fun h => ?_)
    have h1 : t₁ = 1 / w := le_antisymm R.h1' (h ▸ R.h2)
    have := R.e1
    rw [h1, tau_crit] at this
    exact hβ.ne this
  have hF : ∀ k, ∀ y ∈ Ioo (0 : ℝ) 1, Fm i (S.σ k y) = y := fun k y hy => R.fwd k y hy
  have h0 := G.mass_tendsto_zero hη hP hh
  set N : Set ℝ := ⋂ n, Surv S (Fm i) n with hN
  have hNv : volume N = 0 := by
    have h1 : Tendsto (fun n => volume (Surv S (Fm i) n)) atTop (𝓝 0) := by
      simp only [G.volume_surv (measurable_Fm i) hF]
      have := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using this
    exact le_antisymm (ge_of_tendsto' h1 fun n => measure_mono (iInter_subset _ n)) bot_le
  have hN' := null_xi i hNv ((iInter_subset _ 0))
  -- a null set of points that meet `-1` or `-b`
  have hE : volume {x | ∃ n, (f c)^[n] x ∈ ({-1, -b} : Set ℝ)} = 0 := by
    have : {x | ∃ n, (f c)^[n] x ∈ ({-1, -b} : Set ℝ)} = ⋃ n, (f c)^[n] ⁻¹' {-1, -b} := by
      ext x; simp
    rw [this]
    exact measure_iUnion_null fun n => preimage_iterate_null W hc ((Set.toFinite _).measure_zero _) n
  refine measure_mono_null ?_ (measure_union_null hN' hE)
  rintro x ⟨hx, hxb⟩
  have hxb' : x < -b := hxb
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨k1, k2⟩ := hcon
  have k2' : ∀ n, (f c)^[n] x ≠ -1 ∧ (f c)^[n] x ≠ -b := fun n =>
    ⟨fun h => k2 ⟨n, Or.inl h⟩, fun h => k2 ⟨n, Or.inr h⟩⟩
  set y := eta b (-x) with hy
  have hy01 : y ∈ Ioo (0 : ℝ) 1 := eta_memO hb (by linarith)
  have hxy : -xi b y = x := by rw [hy, xi_eta hb (by linarith), neg_neg]
  have hyN : y ∉ N := fun h => k1 ⟨y, h, hxy⟩
  -- the time of the exit
  obtain ⟨n, hn, hn'⟩ : ∃ n, y ∈ Surv S (Fm i) n ∧ y ∉ Surv S (Fm i) (n + 1) := by
    by_contra h
    push Not at h
    refine hyN (mem_iInter.mpr fun n => ?_)
    induction n with
    | zero => exact hy01
    | succ n ih => exact h n ih
  have h1 := R.exit hn hn' (by
    change (f c)^[2 * n] (-xi b y) ≠ -1
    rw [hxy]; exact (k2' _).1)
  change (f c)^[2 * (n + 1)] (-xi b y) ∈ Icc (-b) (-beta w c) at h1
  rw [hxy] at h1
  have h2 : (f c)^[2 * (n + 1)] x ∈ Ioo (-b) (-a) := by
    have := a_lt_beta i
    change a < beta w c at this
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm (k2' _).2), by linarith [h1.2]⟩
  exact bad_iterate _ (fun h => h (tendsto_fixed_all T0 hc (hlt.trans hcs.2) Fs H h2)) hx

/-- **Theorem 13.** Let `0 < c < c*`, let `-s` be the fixed point in `(-1,0)` and `q` the fixed point
in `(1,∞)`. For almost every `x < q` the orbit of `x` converges to `-s`. For every `x > q` it tends
to infinity. -/
theorem below_crisis (W : IsOmega w) (T0 : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    (hc : 0 < c) (hlt : c < cs) (Fs : IsFixed c s) (hq : 1 < q) (hfq : f c q = q) :
    (∀ᵐ x : ℝ, x < q → Tendsto (fun n => (f c)^[n] x) atTop (𝓝 (-s))) ∧
    ∀ x > q, Tendsto (fun n => (f c)^[n] x) atTop atTop := by
  refine ⟨?_, fun x hx => tendsto_atTop_of_gt hc hq hfq hx⟩
  obtain ⟨a, b, H⟩ := exists_cycle T0 hc (hlt.trans hcs.2)
  have hw := one_lt_winv W
  have ha0 := H.a_pos; have hab := H.a_lt_b; have hb1 := H.b_lt_one
  have B1 := bad_left W T0 hcs C hc hlt H Fs
  have pt : ∀ x : ℝ, volume ({x} : Set ℝ) = 0 := fun x => by simp
  -- `(-∞, 0)`
  have B2 : volume (Bad c s ∩ Iio 0) = 0 := by
    refine measure_mono_null (t := (Bad c s ∩ Iio (-b)) ∪ ({-b} ∪ {-a}) ∪
      f c ⁻¹' (Bad c s ∩ Iio (-b))) (fun x hx => ?_) (measure_union_null (measure_union_null B1
        (measure_union_null (pt _) (pt _))) (preimage_null W hc B1))
    have hx0 : x < 0 := hx.2
    rcases lt_trichotomy x (-b) with h | h | h
    · exact Or.inl (Or.inl ⟨hx.1, h⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    rcases lt_trichotomy x (-a) with h' | h' | h'
    · exact absurd (tendsto_fixed_all T0 hc (hlt.trans hcs.2) Fs H ⟨h, h'⟩) hx.1
    · exact Or.inl (Or.inr (Or.inr h'))
    · refine Or.inr ⟨fun hcon => bad_iterate 1 (fun h => h hcon) hx.1, ?_⟩
      have := f_anti_mid W hc (⟨by linarith, by linarith⟩ : -a ∈ Ico (-(1 / w)) 0)
        (⟨by linarith, hx0⟩ : x ∈ Ico (-(1 / w)) 0) h'
      rw [H.map_a] at this; exact this
  -- `(0, 1)`
  have B3 : volume (Bad c s ∩ Icc 0 1) = 0 := by
    refine measure_mono_null (t := {0} ∪ {1} ∪ f c ⁻¹' (Bad c s ∩ Iio 0)) (fun x hx => ?_)
      (measure_union_null (measure_union_null (pt _) (pt _)) (preimage_null W hc B2))
    rcases hx.2.1.eq_or_lt with h | h
    · exact Or.inl (Or.inl h.symm)
    rcases hx.2.2.eq_or_lt with h' | h'
    · exact Or.inl (Or.inr h')
    refine Or.inr ⟨fun hcon => bad_iterate 1 (fun h => h hcon) hx.1, ?_⟩
    have h1 : log x < 0 := log_neg h h'
    change f c x < 0
    unfold f; rw [abs_of_pos h]
    exact mul_neg_of_pos_of_neg (by positivity) h1
  rw [ae_iff]
  refine measure_mono_null (t := (Bad c s ∩ Iio 0) ∪ (Bad c s ∩ Icc 0 1) ∪
    ⋃ n, (f c)^[n] ⁻¹' (Bad c s ∩ Icc 0 1)) (fun x hx => ?_) (measure_union_null
      (measure_union_null B2 B3) (measure_iUnion_null fun n => preimage_iterate_null W hc B3 n))
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hxq, hxb⟩ := hx
  rcases lt_or_ge x 0 with h | h
  · exact Or.inl (Or.inl ⟨hxb, h⟩)
  rcases le_or_gt x 1 with h' | h'
  · exact Or.inl (Or.inr ⟨hxb, h, h'⟩)
  · obtain ⟨n, hn⟩ := reach hc hq hfq h' hxq
    exact Or.inr (mem_iUnion.mpr ⟨n, fun hcon => bad_iterate n (fun h => h hcon) hxb, hn⟩)

end Crisis
