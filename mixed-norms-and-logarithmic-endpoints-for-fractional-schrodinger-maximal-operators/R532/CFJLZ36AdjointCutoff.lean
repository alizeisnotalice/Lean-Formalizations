module
public import R532.CFJLZ36AdjointPair
public import R532.Gliding.ShortTimeDualFinite

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-- Smooth compact truncation of a Schwartz test in the normalized
frequency coordinate. -/
def adjointCutTest (R:ℝ)(hR:0<R)(v:GlideSchwartz):GlideSchwartz:=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support (fun η:ℝ=>glideCutoffFn R η*v η)⊆Icc (-2*R) (2*R) from
      fun η hη=>glideCutoffFn_support hR (fun hzero=>hη (by simp [hzero])))).toSchwartzMap
    ((glideCutoffFn_smooth R).mul (v.smooth ⊤))

theorem adjointCutTest_apply {R:ℝ}(hR:0<R)(v:GlideSchwartz)(η:ℝ):
    adjointCutTest R hR v η=glideCutoffFn R η*v η:=rfl

theorem adjointCut_norm (R η:ℝ):‖glideCutoffFn R η‖≤1:=by
  unfold glideCutoffFn
  rw [Complex.norm_real,Real.norm_of_nonneg (glideCutoff_bounds _).1]
  exact (glideCutoff_bounds _).2

theorem adjointCutTest_norm {R:ℝ}(hR:0<R)(v:GlideSchwartz):
    eLpNorm (adjointCutTest R hR v) 2 volume≤eLpNorm v 2 volume:=by
  apply eLpNorm_mono (adjointCutTest R hR v).continuous.aestronglyMeasurable
  intro η
  rw [adjointCutTest_apply,norm_mul]
  exact (mul_le_mul_of_nonneg_right (adjointCut_norm R η) (norm_nonneg _)).trans_eq (one_mul _)

/-- Physical adjoint cutoff energy, obtained by genuine Schwartz density
duality rather than assuming a Fourier L² norm for the uncut adjoint. -/
theorem adjointFrequency_cut_square {α σ R:ℝ}(hα:0<α)(hR:0<R)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)
    (S:ℝ≥0∞)
    (hPair:∀v:GlideSchwartz,‖∫η,(starRingEnd ℂ (adjointFrequency α σ T g η))*v η‖ₑ≤S*eLpNorm v 2 volume):
    (∫⁻η in Icc (-R) R,‖adjointFrequency α σ T g η‖ₑ^(2:ℝ))≤S^(2:ℝ):=by
  let Z:=adjointFrequency α σ T g
  let K:=fun η:ℝ=>glideCutoffFn R η*(starRingEnd ℂ (Z η))
  have hK:Continuous K:=(glideCutoffFn_smooth R).continuous.mul (Complex.continuous_conj.comp (adjointFrequency_continuous hα σ hT hg hI))
  have hSupp:HasCompactSupport K:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support K⊆Icc (-2*R) (2*R) from fun η hη=>glideCutoffFn_support hR (fun hzero=>hη (by simp [K,hzero])))
  have hMem:MemLp K (ENNReal.ofReal (2:ℝ)) volume:=hK.memLp_of_hasCompactSupport hSupp
  have hBound:∀v:GlideSchwartz,‖∫η,K η*v η‖ₑ≤S*eLpNorm v 2 volume:=by
    intro v
    have H:=hPair (adjointCutTest R hR v)
    have hE:(∫η,K η*v η)=∫η,(starRingEnd ℂ (Z η))*adjointCutTest R hR v η:=by
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by dsimp only;rw [adjointCutTest_apply];unfold K;ring
    rw [hE]
    exact H.trans (mul_le_mul_right (adjointCutTest_norm hR v) S)
  have hConj:Real.HolderConjugate 2 2:=by rw [Real.holderConjugate_iff];norm_num
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (2:ℝ)) (2:ℝ≥0∞):=by simpa only [ENNReal.ofReal_ofNat] using hConj.ennrealOfReal
  have H:=shortDual_finite_exact hK.measurable (b:=2) (by norm_num) hMem S hBound
  have Hsq:=ENNReal.rpow_le_rpow H (by norm_num:0≤(2:ℝ))
  rw [←ENNReal.rpow_mul,show (1/(2:ℝ))*2=1 by norm_num,ENNReal.rpow_one] at Hsq
  calc
    _=(∫⁻η in Icc (-R) R,‖K η‖ₑ^(2:ℝ)):=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with η hη
      have hAbs:|η/R|≤1:=by rw [abs_div,abs_of_pos hR,div_le_one hR];exact abs_le.mpr hη
      unfold K glideCutoffFn
      rw [glideCutoff_one hAbs,Complex.ofReal_one,one_mul]
      simp only [←ofReal_norm,Complex.norm_conj,Z]
    _≤∫⁻η,‖K η‖ₑ^(2:ℝ):=lintegral_mono' Measure.restrict_le_self le_rfl
    _≤_:=Hsq

theorem adjointWeak2_frequency_square {α σ:ℝ}(hα:0<α)(hσ:0<σ)
    (hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y,|T y|≤1)→∀{g:ℝ→ℂ},Measurable g→Integrable g→
      (∫⁻η,‖adjointFrequency α σ T g η‖ₑ^(2:ℝ))≤ENNReal.ofReal C*(lorentzLayer (fun y=>‖g y‖))^(2:ℝ):=by
  obtain ⟨C,hC,hPair⟩:=adjointWeak2_frequency_test hα hσ hWeak
  refine ⟨C^2,by positivity,?_⟩
  intro T hT hTime g hg hI
  let Z:=adjointFrequency α σ T g
  let S:=ENNReal.ofReal C*lorentzLayer (fun y=>‖g y‖)
  have hCut:∀R:ℝ,0<R→(∫⁻η in Icc (-R) R,‖Z η‖ₑ^(2:ℝ))≤S^(2:ℝ):=
    fun R hR=>adjointFrequency_cut_square hα hR hT hg hI S (hPair hT hTime hg hI)
  let F:=fun n:ℕ=>(Icc (-(n:ℝ)-1) ((n:ℝ)+1)).indicator (fun η:ℝ=>‖Z η‖ₑ^(2:ℝ))
  have hF:∀n,Measurable (F n):=fun n=>((adjointFrequency_continuous hα σ hT hg hI).measurable.enorm.pow_const _).indicator measurableSet_Icc
  have hMono:Monotone F:=by
    intro i j hij η
    apply Set.indicator_le_indicator_of_subset (f:=fun η:ℝ=>‖Z η‖ₑ^(2:ℝ))
    · intro x hx
      have H:(i:ℝ)≤j:=by exact_mod_cast hij
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · intro x;exact bot_le
  have hEq:(fun η:ℝ=>‖Z η‖ₑ^(2:ℝ))=fun η=>⨆n:ℕ,F n η:=by
    funext η
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt |η|
      have H:η∈Icc (-(n:ℝ)-1) ((n:ℝ)+1):=⟨by linarith [neg_abs_le η],by linarith [le_abs_self η]⟩
      have HE:F n η=‖Z η‖ₑ^(2:ℝ):=Set.indicator_of_mem H _
      rw [←HE]
      exact le_iSup (fun n:ℕ=>F n η) n
    · apply iSup_le
      intro n
      unfold F
      by_cases h:η∈Icc (-(n:ℝ)-1) ((n:ℝ)+1) <;> simp [h]
  have H:(∫⁻η,‖Z η‖ₑ^(2:ℝ))≤S^(2:ℝ):=by
    rw [hEq,lintegral_iSup hF hMono]
    apply iSup_le
    intro n
    unfold F
    rw [lintegral_indicator measurableSet_Icc,show -(n:ℝ)-1= -((n:ℝ)+1) by ring]
    exact hCut ((n:ℝ)+1) (by positivity)
  refine H.trans_eq ?_
  unfold S
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num),Real.rpow_two]

end
end R532.CFJLZ36
