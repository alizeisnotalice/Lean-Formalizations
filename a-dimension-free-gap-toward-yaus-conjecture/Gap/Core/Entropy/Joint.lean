module
public import Gap.Core.Entropy.Positive

/-! # Differentiation of spectral heat functionals on the physical sphere -/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Set
open scoped ContDiff Topology
namespace YauGap.Entropy
variable {n : ℕ} {u : Amb n → ℝ} {t : ℝ} {F D : ℝ → Amb n → ℝ}

def Joint (F : ℝ → Amb n → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Amb n => F p.1 p.2) (Ici 0 ×ˢ shell n)

theorem shell_integrable (hu : ContinuousOn u (shell n)) : Integrable u (round n) := by
  have hi := hu.integrableOn_compact (μ := round n) (compact_shell n)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂round n, z ∈ shell n from
    round_support n)] at hi

theorem Joint.spatial (hF : Joint F) (ht : 0 ≤ t) : ContinuousOn (F t) (shell n) :=
  ContinuousOn.comp (f := fun x : Amb n => (t,x)) (g := fun z : ℝ × Amb n => F z.1 z.2) hF (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)

theorem Joint.integrable (hF : Joint F) (ht : 0 ≤ t) : Integrable (F t) (round n) :=
  shell_integrable (hF.spatial ht)

theorem Joint.bound (hF : Joint F) (T : ℝ) :
    ∃ C, ∀ r ∈ Icc 0 T, ∀ x ∈ shell n, ‖F r x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (compact_shell n)).exists_bound_of_continuousOn
    ((show ContinuousOn _ _ from hF).mono
      (show Icc 0 T ×ˢ shell n ⊆ Ici 0 ×ˢ shell n from fun _ hp => ⟨hp.1.1,hp.2⟩))
  exact ⟨C,fun r hr x hx => hC (r,x) ⟨hr,hx⟩⟩

theorem Joint.continuous_integral (hF : Joint F) :
    ContinuousOn (fun r => ∫ z, F r z ∂round n) (Ici 0) := by
  intro t ht
  obtain ⟨C,hC⟩ := hF.bound (t+1)
  have hJ : ∀ᶠ r in 𝓝[Ici 0] t, r ∈ Icc (0:ℝ) (t+1) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t < t+1 by linarith))] with r hr hr'
    exact ⟨hr,(mem_Iio.mp hr').le⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (hJ.mono fun r hr => (hF.integrable hr.1).aestronglyMeasurable)
    (hJ.mono fun r hr => (round_support n).mono fun x hx => hC r hr x hx)
    (integrable_const _) ?_
  filter_upwards [round_support n] with x hx
  have hc : ContinuousOn (fun r => F r x) (Ici 0) :=
    ContinuousOn.comp hF (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,hx⟩)
  exact hc t ht

theorem Joint.derivative_integral (hF : Joint F) (hD : Joint D)
    (h : ∀ r > 0, ∀ x ∈ shell n, HasDerivAt (fun s => F s x) (D r x) r) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ z, F s z ∂round n) (∫ z, D t z ∂round n) t := by
  obtain ⟨C,hC⟩ := hD.bound (t+1)
  have hs : Ioo 0 (t+1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
  have hM : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (round n) :=
    (eventually_mem_set.mpr hs).mono fun r hr => (hF.integrable hr.1.le).aestronglyMeasurable
  have hB : ∀ᵐ x ∂round n, ∀ r ∈ Ioo 0 (t+1), ‖D r x‖ ≤ C :=
    (round_support n).mono fun x hx r hr => hC r (Ioo_subset_Icc_self hr) x hx
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hM (hF.integrable ht.le)
    (hD.integrable ht.le).aestronglyMeasurable hB (integrable_const C)
    ((round_support n).mono fun x hx r hr => h r hr.1 x hx)).2

end YauGap.Entropy
