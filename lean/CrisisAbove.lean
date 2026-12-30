module

public import CrisisEntropy

/-!
# Theorem 6 for the compactified map

`Kbar_invariant` and `Kbar_not_invariant` say when `fhat c` maps `K̄ = [-∞, -b] ∪ [-a, v]` into
itself. For `c > c*` the closed set `K' = [-∞, -β] ∪ [-φ(β), v]` is forward invariant (`trap_maps`),
it has positive distance from `[-b, -a]` (`trap_apart`), every orbit in `K̄` except the 2-cycle itself
enters it (`trap_enter`), and the distance tends to `0` as `c ↓ c*` (`trap_dist`). Finally,
`crit_meets_iff` says that the critical orbit meets the 2-cycle only for `c = c*`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace Crisis

variable {w t₀ cs a b c t : ℝ}

/-- `K̄ = X ∪ Y`. -/
def Kbar (w c a b : ℝ) : Set EReal := XX b ∪ YY w c a

/-- **Theorem 6 (1)**: for `c* ≤ c < c₁` the set `K̄` is forward invariant. -/
theorem Kbar_invariant (W : IsOmega w) (ht : IsT0 t₀) (hcs : 0 < cs) (C : IsCrisis w cs)
    (hle : cs ≤ c) (hc1 : c < c1 t₀) (H : IsCycle c a b) :
    MapsTo (fhat c) (Kbar w c a b) (Kbar w c a b) := by
  have S : Setup w c a b := ⟨W, hcs.trans_le hle, H⟩
  rintro x (hx | hx)
  · exact Or.inr (S.maps_XY hx)
  · exact Or.inl (S.maps_YX (b_le_beta W ht hcs C hle hc1 H) hx)

/-- **Theorem 6 (2)**: for `c < c*` it is not. -/
theorem Kbar_not_invariant (W : IsOmega w) (ht : IsT0 t₀) (hcs : cs < c1 t₀) (C : IsCrisis w cs)
    (hc : 0 < c) (hlt : c < cs) (H : IsCycle c a b) :
    ¬ MapsTo (fhat c) (Kbar w c a b) (Kbar w c a b) := by
  have S : Setup w c a b := ⟨W, hc, H⟩
  have h1 := beta_lt_b W ht hcs C hc hlt H
  have h2 := a_lt_beta W ht hc (hlt.trans hcs) H
  intro hm
  have h3 := hm (show ((kap w * c : ℝ) : EReal) ∈ Kbar w c a b from
    Or.inr ⟨EReal.coe_le_coe_iff.mpr (by linarith [S.v_pos, H.a_pos]), le_rfl⟩)
  rw [S.val_v] at h3
  rcases h3 with h3 | h3
  · linarith [EReal.coe_le_coe_iff.mp h3.2]
  · linarith [EReal.coe_le_coe_iff.mp h3.1]

/-! ### Above the crisis -/

/-- `K' = [-∞, -β] ∪ [-φ(β), v]` with `φ(t) = c r(t)`. -/
def Trap (w c : ℝ) : Set EReal :=
  Icc ⊥ ((-beta w c : ℝ) : EReal) ∪
    Icc ((-(c * r (beta w c)) : ℝ) : EReal) ((kap w * c : ℝ) : EReal)

lemma isClosed_Trap : IsClosed (Trap w c) := isClosed_Icc.union isClosed_Icc

lemma b_lt_beta (W : IsOmega w) (ht : IsT0 t₀) (hcs : 0 < cs) (C : IsCrisis w cs)
    (hlt : cs < c) (hc1 : c < c1 t₀) (H : IsCycle c a b) : b < beta w c := by
  obtain ⟨a', b', H'⟩ := exists_cycle ht hcs (hlt.trans hc1)
  have h1 := C.cycle_eq W ht hcs H'
  have h2 := H'.anti ht hcs hlt H
  have h3 := beta_strictMono W hcs.le hlt (by linarith [c1_lt ht])
  linarith

/-- The second iterate moves points of `(-1, -b)` away from `-b`: `φ(φ(t)) > t` on `(b, 1)`. -/
lemma lt_second (ht : IsT0 t₀) (hc : 0 < c) (H : IsCycle c a b) (h1 : b < t) (h2 : t < 1) :
    t < c * r (c * r t) := by
  have hb := H.a_pos.trans H.a_lt_b
  have h3 := F_pos_of_zero ht hc (H.around ht).2 (by rw [H.eq_a]; exact (H.around ht).1) H.zero h1 h2
  have hr := r_pos (hb.trans h1) h2
  unfold F h at h3
  have h4 : r t * t < r t * (c * r (c * r t)) := by linarith
  exact lt_of_mul_lt_mul_left h4 hr.le

/-- `φ(t) < a` for `t > b`. -/
lemma first_lt (hc : 0 < c) (H : IsCycle c a b) (h1 : b < t) (h2 : t < 1) : c * r t < a := by
  rw [← H.eq_a]
  exact mul_lt_mul_of_pos_left (r_strictAnti (H.a_pos.trans H.a_lt_b) h1 h2) hc

/-- `K'` is separated from `[-b, -a]`. -/
theorem trap_apart (W : IsOmega w) (ht : IsT0 t₀) (hcs : 0 < cs) (C : IsCrisis w cs)
    (hlt : cs < c) (hc1 : c < c1 t₀) (H : IsCycle c a b) :
    b < beta w c ∧ c * r (beta w c) < a := by
  have hc := hcs.trans hlt
  have h1 := b_lt_beta W ht hcs C hlt hc1 H
  exact ⟨h1, first_lt hc H h1 (beta_lt_one W hc (hc1.trans (c1_lt ht)))⟩

/-- **Theorem 6 (3)**: `K'` is forward invariant. -/
theorem trap_maps (W : IsOmega w) (ht : IsT0 t₀) (hcs : 0 < cs) (C : IsCrisis w cs)
    (hlt : cs < c) (hc1 : c < c1 t₀) (H : IsCycle c a b) :
    MapsTo (fhat c) (Trap w c) (Trap w c) := by
  have hc := hcs.trans hlt
  have S : Setup w c a b := ⟨W, hc, H⟩
  have hw := one_lt_winv W
  have hb := S.b_pos
  obtain ⟨h1, h2⟩ := trap_apart W ht hcs C hlt hc1 H
  have hβ1 := beta_lt_one W hc (hc1.trans (c1_lt ht))
  have hβ0 := hb.trans h1
  have hp0 : 0 < c * r (beta w c) := mul_pos hc (r_pos hβ0 hβ1)
  have h3 := lt_second ht hc H h1 hβ1
  have anti := (fhat_anti2 W hc).antitoneOn
  have co : ∀ {x y : ℝ}, x ≤ y → ((x : ℝ) : EReal) ≤ y := fun h => EReal.coe_le_coe_iff.mpr h
  have eβ : fhat c ((-beta w c : ℝ) : EReal) = ((-(c * r (beta w c)) : ℝ) : EReal) := by
    rw [fhat_coe (by linarith), f_neg]
  have ep : fhat c ((-(c * r (beta w c)) : ℝ) : EReal) =
      ((-(c * r (c * r (beta w c))) : ℝ) : EReal) := by rw [fhat_coe (by linarith), f_neg]
  rintro x (hx | hx)
  · right
    rcases le_total x ((-1 : ℝ) : EReal) with h | h
    · have h4 : fhat c x ∈ Icc ((0 : ℝ) : EReal) ((kap w * c : ℝ) : EReal) := by
        rcases le_total x ((-(1 / w) : ℝ) : EReal) with h' | h'
        · exact S.maps1 ⟨hx.1, h'⟩
        · exact S.maps2 ⟨h', h⟩
      exact ⟨(co (by linarith)).trans h4.1, h4.2⟩
    · have m1 : ((-1 : ℝ) : EReal) ∈ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
        ⟨co (by linarith), co (by norm_num)⟩
      have m2 : x ∈ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
        ⟨m1.1.trans h, hx.2.trans (co (by linarith))⟩
      have m3 : ((-beta w c : ℝ) : EReal) ∈ Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
        ⟨co (by linarith), co (by linarith)⟩
      have k1 := anti m2 m3 hx.2
      have k2 := anti m1 m2 h
      rw [eβ] at k1; rw [S.val_neg_one] at k2
      exact ⟨k1, k2.trans (co S.v_pos.le)⟩
  · left
    refine ⟨bot_le, ?_⟩
    rcases le_total x ((0 : ℝ) : EReal) with h | h
    · have m1 : ((-(c * r (beta w c)) : ℝ) : EReal) ∈
          Icc ((-(1 / w) : ℝ) : EReal) ((0 : ℝ) : EReal) :=
        ⟨co (by linarith [H.a_lt_b, H.b_lt_one]), co (by linarith)⟩
      have k1 := anti m1 ⟨m1.1.trans hx.1, h⟩ hx.1
      rw [ep] at k1
      exact k1.trans (co (by linarith))
    · exact (S.maps5 ⟨h, hx.2⟩).2

/-- Points of `(-β, -b)` reach `[-∞, -β]`. -/
lemma trap_reach (ht : IsT0 t₀) (hc : 0 < c) (H : IsCycle c a b) (hβ : beta w c < 1)
    (h1 : b < t) (h2 : t ≤ beta w c) :
    ∃ n, (fhat c)^[n] ((-t : ℝ) : EReal) ∈ Trap w c := by
  have hb := H.a_pos.trans H.a_lt_b
  set g : ℝ → ℝ := fun s => c * r (c * r s) with hg
  -- on `[t, β]` the gain `g s - s` has a positive minimum `m`
  have hsub : ∀ s ∈ Icc t (beta w c), 0 < s ∧ s < 1 ∧ b < s := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : ContinuousOn (fun s => g s - s) (Icc t (beta w c)) := by
    intro s hs
    obtain ⟨p1, p2, -⟩ := hsub s hs
    have q1 : ContinuousAt (fun s => c * r s) s := continuousAt_const.mul (continuousAt_r p1)
    have q2 : ContinuousAt (fun s => r (c * r s)) s :=
      ContinuousAt.comp (g := r) (continuousAt_r (mul_pos hc (r_pos p1 p2))) q1
    exact ((continuousAt_const.mul q2).sub continuousAt_id).continuousWithinAt
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h2) hcont
  obtain ⟨m, hm⟩ : ∃ m, m = g s₀ - s₀ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    obtain ⟨-, p2, p3⟩ := hsub s₀ hs₀
    have := lt_second ht hc H p3 p2
    rw [hm]; simp only [hg]; linarith
  by_contra hcon
  push Not at hcon
  -- otherwise the orbit stays in `(-β, -t]` and gains at least `m` at every step
  have key : ∀ n : ℕ, ∃ s : ℝ, (fhat c)^[2 * n] ((-t : ℝ) : EReal) = ((-s : ℝ) : EReal) ∧
      t + n * m ≤ s ∧ s ≤ beta w c := by
    intro n
    induction n with
    | zero => exact ⟨t, rfl, by simp, h2⟩
    | succ n ih =>
      obtain ⟨s, e, p, q⟩ := ih
      have hnm : 0 ≤ n * m := by positivity
      have hs : s ∈ Icc t (beta w c) := ⟨by linarith, q⟩
      obtain ⟨p1, p2, -⟩ := hsub s hs
      have hgain : m ≤ g s - s := by rw [hm]; exact hmin hs
      have p3 := mul_pos hc (r_pos p1 p2)
      have e' : (fhat c)^[2 * (n + 1)] ((-t : ℝ) : EReal) = ((-g s : ℝ) : EReal) := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
          Function.iterate_succ_apply', e, fhat_coe (by linarith), f_neg, fhat_coe (by linarith),
          f_neg]
      refine ⟨g s, e', by push_cast; linarith, ?_⟩
      by_contra hlt
      refine hcon (2 * (n + 1)) (Or.inl ?_)
      rw [e']
      exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by linarith)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((beta w c - t) / m)
  obtain ⟨s, -, p, q⟩ := key n
  rw [div_lt_iff₀ hm0] at hn
  linarith

/-- **Theorem 6 (3)**: every orbit in `K̄` other than the 2-cycle `{-a, -b}` enters `K'`. -/
theorem trap_enter (W : IsOmega w) (ht : IsT0 t₀) (hcs : 0 < cs) (C : IsCrisis w cs)
    (hlt : cs < c) (hc1 : c < c1 t₀) (H : IsCycle c a b) {x : EReal} (hx : x ∈ Kbar w c a b)
    (hxa : x ≠ ((-a : ℝ) : EReal)) (hxb : x ≠ ((-b : ℝ) : EReal)) :
    ∃ n, (fhat c)^[n] x ∈ Trap w c := by
  have hc := hcs.trans hlt
  have hβ1 := beta_lt_one W hc (hc1.trans (c1_lt ht))
  obtain ⟨h1, h2⟩ := trap_apart W ht hcs C hlt hc1 H
  have hb := H.a_pos.trans H.a_lt_b
  rcases hx with hx | hx
  · rcases le_or_gt x ((-beta w c : ℝ) : EReal) with h | h
    · exact ⟨0, Or.inl ⟨bot_le, h⟩⟩
    · obtain ⟨y, rfl, hy1, hy2⟩ := real_of_mem ⟨h.le, hx.2⟩
      have hy3 : y < -b := lt_of_le_of_ne hy2 fun e => hxb (by rw [e])
      have := trap_reach (w := w) ht hc H hβ1 (t := -y) (by linarith) (by linarith)
      rwa [neg_neg] at this
  · rcases le_or_gt ((-(c * r (beta w c)) : ℝ) : EReal) x with h | h
    · exact ⟨0, Or.inr ⟨h, hx.2⟩⟩
    · obtain ⟨y, rfl, hy1, hy2⟩ := real_of_mem ⟨hx.1, h.le⟩
      have hy3 : -a < y := lt_of_le_of_ne hy1 fun e => hxa (by rw [e])
      have hp0 : 0 < c * r (beta w c) := mul_pos hc (r_pos (hb.trans h1) hβ1)
      have hy0 : 0 < -y := by linarith
      have ha1 := H.a_lt_b.trans H.b_lt_one
      have e : fhat c (y : EReal) = ((-(c * r (-y)) : ℝ) : EReal) := by
        rw [fhat_coe (by linarith)]
        have := f_neg c (-y); rw [neg_neg] at this; rw [this]
      have h3 : b < c * r (-y) := by
        rw [← H.eq_b]
        exact mul_lt_mul_of_pos_left (r_strictAnti hy0 (by linarith) ha1) hc
      rcases le_or_gt (c * r (-y)) (beta w c) with h4 | h4
      · obtain ⟨n, hn⟩ := trap_reach (w := w) ht hc H hβ1 h3 h4
        exact ⟨n + 1, by rw [Function.iterate_succ_apply, e]; exact hn⟩
      · exact ⟨1, Or.inl ⟨bot_le, by
          rw [Function.iterate_one, e]; exact EReal.coe_le_coe_iff.mpr (by linarith)⟩⟩

/-- **Theorem 6 (3)**: both gaps between `K'` and `[-b, -a]` close as `c ↓ c*`. -/
theorem trap_dist (W : IsOmega w) (ht : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    {B : ℝ → ℝ} (hB : IsB t₀ B) :
    Tendsto (fun c => beta w c - B c) (𝓝[>] cs) (𝓝 0) ∧
      Tendsto (fun c => c * r (B c) - c * r (beta w c)) (𝓝[>] cs) (𝓝 0) := by
  obtain ⟨a, H⟩ := hB cs hcs
  have hb := H.a_pos.trans H.a_lt_b
  have e := C.cycle_eq W ht hcs.1 H
  have c1' : ContinuousAt B cs := (continuousOn_b ht hB).continuousAt (Ioo_mem_nhds hcs.1 hcs.2)
  have c2 : ContinuousAt (beta w) cs := (continuous_beta W).continuousAt
  have c3 : ContinuousAt (fun c => r (B c)) cs := ContinuousAt.comp (g := r) (continuousAt_r hb) c1'
  have c4 : ContinuousAt (fun c => r (beta w c)) cs :=
    ContinuousAt.comp (g := r) (continuousAt_r (by rw [e]; exact hb)) c2
  have c5 : ContinuousAt (fun c => beta w c - B c) cs := c2.sub c1'
  have c6 : ContinuousAt (fun c => c * r (B c) - c * r (beta w c)) cs :=
    (continuousAt_id.mul c3).sub (continuousAt_id.mul c4)
  constructor
  · have := c5.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi cs))
    simpa only [e, sub_self] using this
  · have := c6.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi cs))
    simpa only [e, sub_self] using this

/-! ### The critical orbit meets the 2-cycle for one parameter only -/

/-- An orbit of `f c` either reaches the value `0` or agrees with the orbit of `fhat c`. -/
lemma iterate_zero_or (c x : ℝ) (n : ℕ) :
    (f c)^[n] x = 0 ∨ (fhat c)^[n] (x : EReal) = (((f c)^[n] x : ℝ) : EReal) := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases h : (f c)^[n] x = 0
    · left; rw [h]; simp [f]
    · right; rw [ih.resolve_left h, fhat_coe h]

/-- `f c` maps `(-b, -a)` into itself. -/
lemma maps_basin (hc : 0 < c) (H : IsCycle c a b) :
    MapsTo (f c) (Ioo (-b) (-a)) (Ioo (-b) (-a)) := by
  intro x hx
  have ha := H.a_pos
  have h1 : a < -x := by linarith [hx.2]
  have h2 : -x < b := by linarith [hx.1]
  have e : f c x = -(c * r (-x)) := by have := f_neg c (-x); rwa [neg_neg] at this
  have h3 := mul_lt_mul_of_pos_left (r_strictAnti ha h1 (h2.trans H.b_lt_one)) hc
  have h4 := mul_lt_mul_of_pos_left (r_strictAnti (ha.trans h1) h2 H.b_lt_one) hc
  rw [H.eq_b] at h3; rw [H.eq_a] at h4
  rw [e]; exact ⟨by linarith, by linarith⟩

/-- The critical orbit meets the 2-cycle, at whatever time, only for `c = c*`. -/
theorem crit_meets_iff (W : IsOmega w) (ht : IsT0 t₀) (hcs : cs ∈ Ioo 0 (c1 t₀)) (C : IsCrisis w cs)
    (hc : c ∈ Ioo 0 (c1 t₀)) (H : IsCycle c a b) :
    (∃ n, (f c)^[n] (-(1 / w)) = -a ∨ (f c)^[n] (-(1 / w)) = -b) ↔ c = cs := by
  have hw := one_lt_winv W
  have ha := H.a_pos
  have hab := H.a_lt_b
  have hb1 := H.b_lt_one
  constructor
  · rintro ⟨n, hn⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- below: from the second step on the orbit is in `(-b, -a)`
      have key : ∀ k, (f c)^[k + 2] (-(1 / w)) ∈ Ioo (-b) (-a) := by
        intro k
        rw [Function.iterate_add_apply]
        refine (maps_basin hc.1 H).iterate k ?_
        change f c (f c (-(1 / w))) ∈ _
        rw [f_f_crit W hc.1]
        exact ⟨by linarith [beta_lt_b W ht hcs.2 C hc.1 h H], by linarith [a_lt_beta W ht hc.1 hc.2 H]⟩
      match n, hn with
      | 0, hn => rcases hn with hn | hn <;> simp only [Function.iterate_zero, id] at hn <;> linarith
      | 1, hn =>
        have := mul_pos (kap_pos W) hc.1
        rcases hn with hn | hn <;> rw [Function.iterate_one, f_crit W] at hn <;> linarith
      | k + 2, hn =>
        have := key k
        rcases hn with hn | hn <;> rw [hn] at this
        · exact lt_irrefl _ this.2
        · exact lt_irrefl _ this.1
    · -- above: the orbit stays in the trap
      obtain ⟨h1, h2⟩ := trap_apart W ht hcs.1 C h hc.2 H
      have hβ := beta_lt_one W hc.1 (hc.2.trans (c1_lt ht))
      have h3 : ((-(1 / w) : ℝ) : EReal) ∈ Trap w c :=
        Or.inl ⟨bot_le, EReal.coe_le_coe_iff.mpr (by linarith)⟩
      have h4 := (trap_maps W ht hcs.1 C h hc.2 H).iterate n h3
      have key : ∀ x : ℝ, a ≤ x → x ≤ b → ((-x : ℝ) : EReal) ∉ Trap w c := by
        rintro x hx1 hx2 (hx | hx)
        · linarith [EReal.coe_le_coe_iff.mp hx.2]
        · linarith [EReal.coe_le_coe_iff.mp hx.1]
      rcases iterate_zero_or c (-(1 / w)) n with h5 | h5
      · rcases hn with hn | hn <;> rw [h5] at hn <;> linarith
      · rw [h5] at h4
        rcases hn with hn | hn <;> rw [hn] at h4
        · exact key a le_rfl hab.le h4
        · exact key b hab.le le_rfl h4
  · rintro rfl
    refine ⟨2, Or.inr ?_⟩
    change f c (f c (-(1 / w))) = -b
    rw [f_f_crit W hc.1, C.cycle_eq W ht hc.1 H]

end Crisis
