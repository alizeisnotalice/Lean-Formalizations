module
public import R532.ActualAnnularBroadUniform
public import R532.ActualCFJLZBroadMeasure

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Interval
noncomputable section

/-- Actual sharp broad set of the parent paper in terms of literal
Fourier integrals in dyadic cells of [-2,2). -/
def annularSharpBroad (φ:ℝ→ℝ)(h:ℝ→ℂ)(Q:Set Plane)(K β ζ:ℝ):Set Plane:=
  {z∈Q|∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-β)→
    ‖annularFreqIntegral (physicalPhaseDensity φ h z) j k‖≤
      (annularFreqWidth j)^ζ*‖actualPhaseEvolution φ h (fun _=>1) z‖}

theorem annularSharpBroad_measurable (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hInt:Integrable h)(Q:Set Plane)(hQ:MeasurableSet Q)(K β ζ:ℝ):
    MeasurableSet (annularSharpBroad φ h Q K β ζ):=by
  have hCont (j k:ℕ):Continuous (fun z=>annularFreqIntegral (physicalPhaseDensity φ h z) j k):=by
    have H:=actualPhaseEvolution_continuous φ h hφ hh hInt ((annularFreqCell j k).indicator (fun _:ℝ=>(1:ℂ)))
      (measurable_const.indicator (annularFreqCell_measurable j k)) (D:=1) (by norm_num) (fun x=>by
        by_cases hx:x∈annularFreqCell j k <;> simp [hx])
    convert H using 1
    funext z
    unfold annularFreqIntegral actualPhaseEvolution
    rw[←integral_indicator (annularFreqCell_measurable j k)]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      by_cases hx:x∈annularFreqCell j k <;> simp [hx]
  have hOne:=actualPhaseEvolution_continuous φ h hφ hh hInt (fun _=>1) measurable_const
    (D:=1) (by norm_num) (by simp)
  let S:Set Plane:=⋂(j:ℕ),⋂(k:ℕ),⋂(_hk:k<2^j),⋂(_hl:K^(-100:ℝ)≤annularFreqWidth j),
    ⋂(_hu:annularFreqWidth j≤K^(-β)),{z|‖annularFreqIntegral (physicalPhaseDensity φ h z) j k‖≤
      (annularFreqWidth j)^ζ*‖actualPhaseEvolution φ h (fun _=>1) z‖}
  have hS:IsClosed S:=isClosed_iInter fun j=>isClosed_iInter fun k=>isClosed_iInter fun _=>
    isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_le (hCont j k).norm (continuous_const.mul hOne.norm)
  have he:annularSharpBroad φ h Q K β ζ=Q∩S:=by ext z;simp [annularSharpBroad,S]
  rw[he]
  exact hQ.inter hS.measurableSet

/-- The original sharp broad condition implies every true CFJLZ smooth
test on the high-value set. The threshold is the actual frequency L¹
mass, uniformly in z. -/
theorem annularSharpBroad_high_subset (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hInt:Integrable h)(hSupp:∀ᵐ ξ∂volume,ξ∈Ico (-2:ℝ) 2∨h ξ=0)
    (Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)(Q:Set Plane)
    (ζ γ b:ℝ)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)(hγ1:γ≤1)(hb:0<b)(hb1:b<1):
    ∃K₀≥2,∀K≥K₀,
      {z∈annularSharpBroad φ h Q K (b/2) ζ|
        ∫ξ,‖physicalPhaseDensity φ h z ξ‖≤K^5*‖actualPhaseEvolution φ h (fun _=>1) z‖}
        ⊆actualBroadSet φ h Q K b γ Ctest:=by
  let C:=max (Ctest 0) (Ctest 1)
  have hC0:0<C:=(hC 0).trans_le (le_max_left _ _)
  obtain ⟨K₀,hK₀,hK⟩:=annular_broad_largeK C ζ γ b hζ hγζ hb
  refine ⟨K₀,hK₀,?_⟩
  intro K hK' z hz
  have hK2:2≤K:=hK₀.trans hK'
  have hK0:0<K:=by linarith
  obtain ⟨hSharp,hNorm⟩:=hz
  refine ⟨hSharp.1,?_⟩
  intro m r hm
  let F:=physicalPhaseDensity φ h z
  have hFM:Measurable F:=(physicalPhaseDensity_measurable φ h hφ hh).comp (measurable_const.prodMk measurable_id)
  have hFI:Integrable F:=by
    apply (hInt.norm.div_const (2*Real.pi)).mono' hFM.aestronglyMeasurable
    exact ae_of_all _ fun ξ=>by rw[physicalPhaseDensity_norm]
  have hM:∀ξ,‖m ξ‖≤C:=fun ξ=> (by simpa using hm.derivativeSup 0 ξ : ‖m ξ‖≤Ctest 0).trans (le_max_left _ _)
  have hMI:Integrable (fun ξ=>m ξ*F ξ):=by
    apply (hFI.norm.const_mul C).mono' (hm.smooth.continuous.measurable.mul hFM).aestronglyMeasurable
    filter_upwards with ξ
    change ‖m ξ*F ξ‖≤C*‖F ξ‖
    rw[norm_mul]
    exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
  have hm1:ContDiff ℝ 1 m:=hm.smooth.of_le (by simp)
  have hmI:Integrable (deriv m):=by simpa [iteratedDeriv_one] using (hm.derivativeL1 0).1
  have hmTV:∫ξ,‖deriv m ξ‖≤C:= (by simpa [iteratedDeriv_one] using (hm.derivativeL1 0).2 : _≤Ctest 0).trans (le_max_left _ _)
  let L:ℝ≥0:=⟨C*K,mul_nonneg hC0.le hK0.le⟩
  have hML:LipschitzWith L m:=by
    apply lipschitzWith_of_nnNorm_deriv_le (hm1.differentiable (by norm_num))
    intro ξ
    have H:‖deriv m ξ‖≤Ctest 1*K:=by simpa [iteratedDeriv_one] using hm.derivativeSup 1 ξ
    exact_mod_cast H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hK0.le)
  obtain ⟨a,ha⟩:=hm.support
  obtain ⟨hKlarg,hKlarg1,hKlarg2⟩:=hK K hK'
  have H:=annular_sharp_to_smooth_high m F hFI hMI hm1 hmI L hML
    K a r C ‖actualPhaseEvolution φ h (fun _=>1) z‖ ζ γ b hK2 hb hb1 hC0.le (norm_nonneg _) hζ hγ hγζ hγ1
    hm.scaleLower hm.scaleUpper ha hM hmTV (le_rfl) hNorm hKlarg hKlarg1 hKlarg2 (fun j k hk hl hu=>hSharp.2 j k hk hl (by simpa only [neg_div] using hu))
  have he:actualPhaseEvolution φ h m z=∫ξ in Ico (-2:ℝ) 2,m ξ*F ξ:=by
    unfold actualPhaseEvolution
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [hSupp] with ξ Hξ
    rcases Hξ with hξ|hξ
    · simp[hξ,F]
    · by_cases H:ξ∈Ico (-2:ℝ) 2 <;> simp[H,F,physicalPhaseDensity,hξ]
  rw[he]
  exact H

end
end R532.CFJLZSelection
