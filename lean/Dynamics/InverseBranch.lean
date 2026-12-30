module

public import Dynamics.Transfer
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The inverse branch of an expanding full branch
-/

@[expose] public section

open Set MeasureTheory Filter Topology

noncomputable section

namespace Transfer

/-- What is needed of an inverse branch. The end points of `[p,q]` are `σ 0 = u`, `σ 1 = v`. -/
structure Inv (s s' : ℝ → ℝ) (p q r u v : ℝ) (σ : ℝ → ℝ) : Prop where
  meas : Measurable σ
  maps : MapsTo σ (Icc 0 1) (Icc p q)
  mapsO : MapsTo σ (Ioo 0 1) (Ioo p q)
  surj : SurjOn σ (Icc 0 1) (Icc p q)
  mono : MonotoneOn σ (Ioo 0 1) ∨ AntitoneOn σ (Ioo 0 1)
  contr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |σ x - σ y| ≤ r * |x - y|
  zero : σ 0 = u
  one : σ 1 = v
  right : ∀ y ∈ Ioo (0 : ℝ) 1, s (σ y) = y
  left : ∀ x ∈ Ioo p q, σ (s x) = x

lemma exists_inv_mono {s s' : ℝ → ℝ} {p q r : ℝ} (hpq : p < q)
    (hd : ∀ x ∈ Ioo p q, HasDerivAt s (s' x) x) (hlow : ∀ x ∈ Ioo p q, 1 ≤ r * s' x) (hr : 0 < r)
    (hm : MapsTo s (Ioo p q) (Ioo 0 1)) (hs : SurjOn s (Ioo p q) (Ioo 0 1)) :
    ∃ σ, Inv s s' p q r p q σ := by
  classical
  have hs'0 : ∀ x ∈ Ioo p q, 0 < s' x := fun x hx => by
    by_contra h
    have := hlow x hx
    have : r * s' x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp h)
    linarith
  -- the forward map expands
  have hexp : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, x ≤ y → y - x ≤ r * (s y - s x) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope s s' hxy
      (fun u hu => (hd u ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩).continuousAt.continuousWithinAt)
      fun u hu => hd u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    have h1 := hlow ξ ⟨hx.1.trans hξ.1, hξ.2.trans hy.2⟩
    have h2 : 0 < y - x := by linarith
    rw [eq_div_iff h2.ne'] at e
    rw [← e, ← mul_assoc]; exact le_mul_of_one_le_left h2.le h1
  have hlt : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, s x ≤ s y → x ≤ y := by
    intro x hx y hy h
    by_contra hcon
    have h1 := hexp y hy x hx (not_le.mp hcon).le
    have : r * (s x - s y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
    linarith [not_le.mp hcon]
  have hs2 : ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 → ∃ x : ℝ, x ∈ Ioo p q ∧ s x = y := fun y hy => hs hy
  choose! inv hinv using hs2
  have hinv1 : ∀ y ∈ Ioo (0 : ℝ) 1, inv y ∈ Ioo p q := fun y hy => (hinv y hy).1
  have hinv2 : ∀ y ∈ Ioo (0 : ℝ) 1, s (inv y) = y := fun y hy => (hinv y hy).2
  set σ : ℝ → ℝ := fun y => if y ≤ 0 then p else if y < 1 then inv y else q with hσ
  have s0 : ∀ y ≤ 0, σ y = p := fun y hy => by simp [hσ, hy]
  have s1 : ∀ y, 1 ≤ y → σ y = q := fun y hy => by
    simp [hσ, not_le.mpr (lt_of_lt_of_le one_pos hy), not_lt.mpr hy]
  have sm : ∀ y ∈ Ioo (0 : ℝ) 1, σ y = inv y := fun y hy => by
    simp [hσ, not_le.mpr hy.1, hy.2]
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x ≤ y →
      0 ≤ σ y - σ x ∧ σ y - σ x ≤ r * (y - x) := by
    intro x hx y hy hxy
    rw [sm x hx, sm y hy]
    have h1 := hlt _ (hinv1 x hx) _ (hinv1 y hy) (by rw [hinv2 x hx, hinv2 y hy]; exact hxy)
    have h2 := hexp _ (hinv1 x hx) _ (hinv1 y hy) h1
    rw [hinv2 x hx, hinv2 y hy] at h2
    exact ⟨by linarith, h2⟩
  have hlo : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ σ y - p ∧ σ y - p ≤ r * y := by
    intro y hy
    rw [sm y hy]
    have h1 := hinv1 y hy
    refine ⟨by linarith [h1.1], le_of_forall_pos_le_add fun ε hε => ?_⟩
    have hx : p + min ε (inv y - p) / 2 ∈ Ioo p q := by
      have : 0 < min ε (inv y - p) := lt_min hε (by linarith [h1.1])
      have := min_le_right ε (inv y - p)
      constructor <;> linarith [h1.2]
    have hle : p + min ε (inv y - p) / 2 ≤ inv y := by
      have := min_le_right ε (inv y - p); linarith [h1.1]
    have h2 := hexp _ hx _ h1 hle
    rw [hinv2 y hy] at h2
    have h3 := (hm hx).1
    have h4 := min_le_left ε (inv y - p)
    nlinarith
  have hhi : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ q - σ y ∧ q - σ y ≤ r * (1 - y) := by
    intro y hy
    rw [sm y hy]
    have h1 := hinv1 y hy
    refine ⟨by linarith [h1.2], le_of_forall_pos_le_add fun ε hε => ?_⟩
    have hx : q - min ε (q - inv y) / 2 ∈ Ioo p q := by
      have : 0 < min ε (q - inv y) := lt_min hε (by linarith [h1.2])
      have := min_le_right ε (q - inv y)
      constructor <;> linarith [h1.1]
    have hle : inv y ≤ q - min ε (q - inv y) / 2 := by
      have := min_le_right ε (q - inv y); linarith [h1.2]
    have h2 := hexp _ h1 _ hx hle
    rw [hinv2 y hy] at h2
    have h3 := (hm hx).2
    have h4 := min_le_left ε (q - inv y)
    nlinarith
  have hall : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      0 ≤ σ y - σ x ∧ σ y - σ x ≤ r * (y - x) := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [s0 0 le_rfl, sub_zero]
      rcases hy.1.eq_or_lt with rfl | hy0
      · rw [s0 0 le_rfl]; simp
      rcases hy.2.eq_or_lt with rfl | hy1
      · have h1 := hlo (1 / 2) ⟨by norm_num, by norm_num⟩
        have h2 := hhi (1 / 2) ⟨by norm_num, by norm_num⟩
        rw [s1 1 le_rfl]; constructor <;> linarith
      · exact hlo y ⟨hy0, hy1⟩
    rcases hy.2.eq_or_lt with rfl | hy1
    · rw [s1 1 le_rfl]
      rcases hx.2.eq_or_lt with rfl | hx1
      · rw [s1 1 le_rfl]; simp
      · exact hhi x ⟨hx0, hx1⟩
    · exact hin x ⟨hx0, hxy.trans_lt hy1⟩ y ⟨hx0.trans_le hxy, hy1⟩ hxy
  have hrange : ∀ y, p ≤ σ y ∧ σ y ≤ q := by
    intro y
    rcases le_or_gt y 0 with h | h
    · rw [s0 y h]; exact ⟨le_rfl, hpq.le⟩
    rcases lt_or_ge y 1 with h' | h'
    · rw [sm y ⟨h, h'⟩]; have := hinv1 y ⟨h, h'⟩; exact ⟨this.1.le, this.2.le⟩
    · rw [s1 y h']; exact ⟨hpq.le, le_rfl⟩
  have hmono : Monotone σ := by
    intro x y hxy
    rcases le_or_gt x 0 with h | h
    · rw [s0 x h]; exact (hrange y).1
    rcases le_or_gt 1 y with h' | h'
    · rw [s1 y h']; exact (hrange x).2
    · have := hin x ⟨h, hxy.trans_lt h'⟩ y ⟨h.trans_le hxy, h'⟩ hxy; linarith [this.1]
  refine ⟨σ, hmono.measurable, fun y _ => hrange y, fun y hy => by rw [sm y hy]; exact hinv1 y hy,
    fun x hx => ?_, Or.inl (hmono.monotoneOn _), fun x hx y hy => ?_, s0 0 le_rfl, s1 1 le_rfl,
    fun y hy => by rw [sm y hy, hinv2 y hy], fun x hx => ?_⟩
  · rcases hx.1.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, s0 0 le_rfl⟩
    rcases hx.2.eq_or_lt with rfl | h'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, s1 1 le_rfl⟩
    · have h1 := hm ⟨h, h'⟩
      refine ⟨s x, Ioo_subset_Icc_self h1, ?_⟩
      rw [sm _ h1]
      have e := hinv2 _ h1
      exact le_antisymm (hlt _ (hinv1 _ h1) _ ⟨h, h'⟩ e.le) (hlt _ ⟨h, h'⟩ _ (hinv1 _ h1) e.ge)
  · rcases le_total x y with h | h
    · have := hall x hx y hy h
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
    · have := hall y hy x hx h
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
  · have h1 := hm hx
    rw [sm _ h1]
    have e := hinv2 _ h1
    exact le_antisymm (hlt _ (hinv1 _ h1) _ hx e.le) (hlt _ hx _ (hinv1 _ h1) e.ge)

lemma exists_inv_anti {s s' : ℝ → ℝ} {p q r : ℝ} (hpq : p < q)
    (hd : ∀ x ∈ Ioo p q, HasDerivAt s (s' x) x) (hlow : ∀ x ∈ Ioo p q, 1 ≤ r * -s' x) (hr : 0 < r)
    (hm : MapsTo s (Ioo p q) (Ioo 0 1)) (hs : SurjOn s (Ioo p q) (Ioo 0 1)) :
    ∃ σ, Inv s s' p q r q p σ := by
  have flip : ∀ y ∈ Ioo (0 : ℝ) 1, 1 - y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have flip' : ∀ y ∈ Icc (0 : ℝ) 1, 1 - y ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨σ, h⟩ := exists_inv_mono (s := fun x => 1 - s x) (s' := fun x => -s' x) hpq
    (fun x hx => (hd x hx).const_sub 1) hlow hr (fun x hx => flip _ (hm hx)) (fun y hy => by
      obtain ⟨x, hx, e⟩ := hs (flip y hy)
      exact ⟨x, hx, by simp only [e]; ring⟩)
  refine ⟨fun y => σ (1 - y), h.meas.comp (measurable_const.sub measurable_id),
    fun y hy => h.maps (flip' y hy), fun y hy => h.mapsO (flip y hy), fun x hx => ?_, ?_,
    fun x hx y hy => ?_, by simp [h.one], by simp [h.zero], fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := h.surj hx
    exact ⟨1 - y, flip' y hy, by simp only [sub_sub_cancel, e]⟩
  · rcases h.mono with g | g
    · exact Or.inr fun x hx y hy hxy => g (flip y hy) (flip x hx) (by linarith)
    · exact Or.inl fun x hx y hy hxy => g (flip y hy) (flip x hx) (by linarith)
  · refine (h.contr _ (flip' x hx) _ (flip' y hy)).trans (le_of_eq ?_)
    rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  · have := h.right _ (flip y hy); linarith
  · have := h.left x hx; simpa using this

/-- Change of variables along a branch. -/
lemma Inv.cv {s s' σ g : ℝ → ℝ} {p q r u v : ℝ} (h : Inv s s' p q r u v σ) (hpq : p < q)
    (hd : ∀ x ∈ Ioo p q, HasDerivAt s (s' x) x) (hm : MapsTo s (Ioo p q) (Ioo 0 1))
    (hg : ∀ x ∈ Ioo p q, |s' x| * g x = 1) (φ : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..1, g (σ y) * φ (σ y) = ∫ x in p..q, φ x := by
  have himg : s '' Ioo p q = Ioo 0 1 := by
    refine Subset.antisymm (image_subset_iff.mpr hm) fun y hy => ⟨σ y, h.mapsO hy, h.right y hy⟩
  have hinj : InjOn s (Ioo p q) := fun x hx y hy e => by
    rw [← h.left x hx, ← h.left y hy, e]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hpq.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (hd x hx).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [smul_eq_mul]
  rw [h.left x hx, ← mul_assoc, hg x hx, one_mul]

end Transfer
