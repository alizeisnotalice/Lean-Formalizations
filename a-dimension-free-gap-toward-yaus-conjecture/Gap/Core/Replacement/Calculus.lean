module
public import Gap.Core.Replacement.Data

/-! # Differentiation and Green comparison for positive-time spherical integrals -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

variable {F D : ℝ → Amb n → ℝ}

theorem PositiveJoint.spatial (h : PositiveJoint F) (ht : 0 < t) :
    ContinuousOn (F t) (shell n) :=
  ContinuousOn.comp (f := fun x : Amb n => (t,x)) (g := fun z : ℝ × Amb n => F z.1 z.2)
    h (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)

theorem PositiveJoint.integrable (h : PositiveJoint F) (ht : 0 < t) :
    Integrable (F t) (round n) := shell_integrable (h.spatial ht)

theorem PositiveJoint.deriv_integral (h : PositiveJoint F) (hD : PositiveJoint D)
    (hd : ∀ r > 0, ∀ z ∈ shell n, HasDerivAt (fun v => F v z) (D r z) r) (ht : 0 < t) :
    HasDerivAt (fun v => ∫ z, F v z ∂round n) (∫ z, D t z ∂round n) t := by
  let a := t/2
  let b := t+1
  have ha : 0 < a := half_pos ht
  have hs : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (lt_add_one _)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact_shell n)).exists_bound_of_continuousOn
    ((show ContinuousOn _ _ from hD).mono
      (show Icc a b ×ˢ shell n ⊆ Ioi 0 ×ˢ shell n from fun _ hp => ⟨ha.trans_le hp.1.1,hp.2⟩))
  have hM : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (round n) :=
    (eventually_mem_set.mpr hs).mono fun r hr => (h.integrable (ha.trans hr.1)).aestronglyMeasurable
  have hB : ∀ᵐ z ∂round n, ∀ r ∈ Ioo a b, ‖D r z‖ ≤ C :=
    (round_support n).mono fun z hz r hr => hC (r,z) ⟨Ioo_subset_Icc_self hr,hz⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hM (h.integrable ht)
    (hD.integrable ht).aestronglyMeasurable hB (integrable_const C)
    ((round_support n).mono fun z hz r hr => hd r (ha.trans hr.1) z hz)).2

theorem green_comparison (hn : 0 < n) {u a lhs rhs : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hl : Integrable lhs (round n)) (hr : Integrable rhs (round n))
    (he : ∀ᵐ x ∂round n, lhs x + (a x * lapS u x + ⟪gradS u x,gradS a x⟫_ℝ) ≤ rhs x) :
    (∫ z, lhs z ∂round n) ≤ ∫ z, rhs z ∂round n := by
  have h1 : Integrable (fun z => a z * lapS u z) (round n) :=
    round_int hn (ha.continuous.mul (contDiff_lapS hu).continuous)
  have h2 : Integrable (fun z => ⟪gradS u z,gradS a z⟫_ℝ) (round n) :=
    round_int hn ((contDiff_gradS hu).continuous.inner (contDiff_gradS ha).continuous)
  have hc := integral_mono_ae (hl.add (h1.add h2)) hr he
  erw [integral_add hl (h1.add h2),integral_add h1 h2,round_green hn hu ha,add_neg_cancel,add_zero] at hc
  exact hc

theorem power_deriv (a : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => r^a) (a*t^a/t) t := by
  convert Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne') using 1
  rw [Real.rpow_sub_one ht.ne']
  ring

theorem time_compare {F D : ℝ → ℝ} (hd : ∀ r > 0, HasDerivAt F (D r) r)
    (hD : ∀ r > 0, r ≤ 1 → 0 ≤ D r) : MonotoneOn F (Ioc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ioc 0 1)
    (fun _ hr => (hd _ hr.1).continuousAt.continuousWithinAt) ?_ ?_
  · exact fun r hr => (hd r (interior_subset hr).1).hasDerivWithinAt
  · exact fun r hr => hD _ (interior_subset hr).1 (interior_subset hr).2

end YauGap.Replacement
