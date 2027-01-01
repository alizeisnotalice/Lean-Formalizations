module

public import Gap.Geometry.WeakRotationPair
public import Gap.Recovery.RotationTimeKernel

/-! # The weak rotation pairing has the actual heat kernel and time mixture -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace YauGap.Recovery ProbabilityTheory
open scoped InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem weakRotationVolumePair_continuous_expand (K : TensorRotationGroup n → E →L[ℝ] E)
    (hCont : Continuous (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    {u v : Amb n → E} (hu : Continuous u) (hv : Continuous v)
    {U V : Lp E 2 (round n)} (hU : U =ᵐ[round n] u) (hV : V =ᵐ[round n] v) :
    weakRotationVolumePair K hCont.measurable hK μ U V =
      ∫ x,⟪u x,∫ g,K g (v ((g : End n) x)) ∂μ⟫_ℝ ∂round n := by
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  rw [weakRotationVolumePair_eq K hCont.measurable hK μ hU hV]
  let H (q : Amb n × TensorRotationGroup n) := K q.2 (v ((q.2 : End n) q.1))
  have hG : Continuous (fun q : Amb n × TensorRotationGroup n => (q.2 : End n) q.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  have hH : Continuous H := hCont.comp (continuous_snd.prodMk (hv.comp hG))
  let F (q : Amb n × TensorRotationGroup n) := ⟪u q.1,H q⟫_ℝ
  have hF : Continuous F := (hu.comp continuous_fst).inner hH
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ q ∂(round n).prod μ, q ∈ S ×ˢ (univ : Set (TensorRotationGroup n)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
      ((round_support n).mono fun _ hx => ae_of_all _ fun g => ⟨mem_sphere_zero_iff_norm.mpr hx,mem_univ g⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := (round n).prod μ) (hS.prod isCompact_univ)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  change (∫ g,∫ x,F (x,g) ∂round n ∂μ) = _
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let L := innerSL ℝ (u x)
  change (∫ g,L (H (x,g)) ∂μ) = L (∫ g,H (x,g) ∂μ)
  have hC : Continuous (fun g : TensorRotationGroup n => H (x,g)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  exact L.integral_comp_comm (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem weakRotationVolumePair_interval (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (u v : Lp E 2 (round n)) :
    weakRotationVolumePair K hMeas hK (rotationTimeMixture hn a b) u v =
      ∫ t in a..b,weakRotationVolumePair K hMeas hK (tensorHeatLaw n hn (Real.toNNReal t)) u v := by
  let μ := volume.restrict (Ioc a b)
  let κ := rotationTimeKernel n hn
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc a b
  have hi := weakRotationIntegrand_integrable K hMeas hK (rotationTimeMixture hn a b) u v
  have hm : rotationTimeMixture hn a b = (κ ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  unfold weakRotationVolumePair
  change (∫ g,⟪u,rotationVolumeL2 K g v⟫_ℝ ∂rotationTimeMixture hn a b) =
    ∫ t in a..b,∫ g,⟪u,rotationVolumeL2 K g v⟫_ℝ ∂tensorHeatLaw n hn (Real.toNNReal t)
  rw [hm] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply,intervalIntegral.integral_of_le hab]
  rfl

theorem weakRotationVolumePair_interval_integrable (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    (K : TensorRotationGroup n → E →L[ℝ] E)
    (hMeas : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2)) (hK : ∀ g, Isometry (K g))
    (u v : Lp E 2 (round n)) :
    IntervalIntegrable (fun t => weakRotationVolumePair K hMeas hK (tensorHeatLaw n hn (Real.toNNReal t)) u v)
      volume a b := by
  let μ := volume.restrict (Ioc a b)
  let κ := rotationTimeKernel n hn
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc a b
  have hi := weakRotationIntegrand_integrable K hMeas hK (rotationTimeMixture hn a b) u v
  have hm : rotationTimeMixture hn a b = (κ ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [hm] at hi
  have hI := hi.integral_comp
  rw [Kernel.const_apply] at hI
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  unfold weakRotationVolumePair
  exact hI

end YauGap.Geometry
