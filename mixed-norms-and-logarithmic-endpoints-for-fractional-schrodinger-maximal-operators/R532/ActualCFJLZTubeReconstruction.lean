module
public import R532.ActualCFJLZTubeOverlap

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def cfjlzSingleModeFrequency (H ν:ℝ)(j:ℤ)(ξ:ℝ):ℂ:=
  cfjlzTubeCutoff (H*(ξ-ν))*cfjlzFourierMode j (H*(ξ-ν))

def cfjlzTubePairTest (φ:ℝ→ℝ)(m:ℝ→ℂ)(H ν:ℝ)(z:Plane)(s:ℝ):ℂ:=
  cfjlzTubeCutoff s*m (ν+s/H)*
    Complex.exp (Complex.I*((z.1*(ν+s/H)+z.2*φ (ν+s/H):ℝ):ℂ))/(2*(Real.pi:ℂ)*(H:ℂ))

theorem cfjlzTubePairTest_memLp (φ:ℝ→ℝ)(hφ:Measurable φ)(m:ℝ→ℂ)(hm:Continuous m)
    {H:ℝ}(hH:0<H)(ν:ℝ)(z:Plane):
    MemLp (cfjlzTubePairTest φ m H ν z) 2 (volume.restrict (Ioc (-2:ℝ) 2)):=by
  have hQ:Measurable cfjlzTubeCutoff:=cfjlzTubeCutoff_smooth.continuous.measurable
  have hM:Measurable (cfjlzTubePairTest φ m H ν z):=by unfold cfjlzTubePairTest;fun_prop
  have hc:Continuous (fun s:ℝ=>‖m (ν+s/H)‖):=by fun_prop
  obtain ⟨s,hs,hMax⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (-2:ℝ) 2).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  apply MemLp.of_bound hM.aestronglyMeasurable (‖m (ν+s/H)‖/(2*Real.pi*H))
  rw [ae_restrict_iff' measurableSet_Ioc]
  apply ae_of_all
  intro u hu
  have hNorm:‖Complex.exp (Complex.I*((z.1*(ν+u/H)+z.2*φ (ν+u/H):ℝ):ℂ))‖=1:=by
    rw [Complex.norm_exp];simp [Complex.mul_re]
  unfold cfjlzTubePairTest
  rw [norm_div,norm_mul,norm_mul,hNorm,mul_one,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg hH.le,Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right (cfjlzTubeCutoff_norm u) (norm_nonneg _)).trans_eq (one_mul _) |>.trans
    (hMax (Ioc_subset_Icc_self hu))

theorem cfjlzSingleMode_evolution (φ:ℝ→ℝ)(m:ℝ→ℂ){H:ℝ}(hH:0<H)(ν:ℝ)(j:ℤ)(z:Plane):
    actualPhaseEvolution φ (cfjlzSingleModeFrequency H ν j) m z=
      ∫s in (-2:ℝ)..2,cfjlzFourierMode j s*cfjlzTubePairTest φ m H ν z s:=by
  let f:=fun ξ=>m ξ*physicalPhaseDensity φ (cfjlzSingleModeFrequency H ν j) z ξ
  have he:∀s,cfjlzFourierMode j s*cfjlzTubePairTest φ m H ν z s=
      (H:ℂ)⁻¹*f (ν+s/H):=by
    intro s
    have hh:H*(ν+s/H-ν)=s:=by field_simp [hH.ne'];ring
    unfold cfjlzTubePairTest f physicalPhaseDensity cfjlzSingleModeFrequency
    rw [hh]
    have hHC:(H:ℂ)≠0:=by exact_mod_cast hH.ne'
    field_simp [hHC,show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
  have hS:Function.support (fun s=>cfjlzFourierMode j s*cfjlzTubePairTest φ m H ν z s)⊆Ioc (-2:ℝ) 2:=by
    intro s hs
    have hq:cfjlzTubeCutoff s≠0:=fun H=>hs (by simp [cfjlzTubePairTest,H])
    have hq':actualLocalCutoff (s/2)≠0:=fun he=>hq (by simp [cfjlzTubeCutoff,localFrequencyCutoff,he])
    have H:=actualLocalCutoff_support hq'
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hS]
  simp_rw [he]
  rw [integral_const_mul,real_affine_frequency_integral _ _ hH,Complex.real_smul]
  change _=(H:ℂ)⁻¹*((H:ℂ)*∫ξ,f ξ)
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hH.ne'),one_mul]
  rfl

theorem cfjlzTubePair_target (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)(m:ℝ→ℂ)
    (i:ℕ)(z:Plane):
    ∫s in (-2:ℝ)..2,cfjlzTubeProfile T h i s*cfjlzTubePairTest φ m T.H (T.freq i) z s=
      actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z:=by
  let f:=fun ξ=>m ξ*physicalPhaseDensity φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) z ξ
  have he:∀s,cfjlzTubeProfile T h i s*cfjlzTubePairTest φ m T.H (T.freq i) z s=
      (T.H:ℂ)⁻¹*f (T.freq i+s/T.H):=by
    intro s
    have hHC:(T.H:ℂ)≠0:=by exact_mod_cast T.H_pos.ne'
    have hh:T.H*(T.freq i+s/T.H-T.freq i)=s:=by field_simp [T.H_pos.ne'];ring
    by_cases hs:s∈Icc (-1:ℝ) 1
    · have hq:=cfjlzTubeCutoff_one (abs_le.mpr hs)
      unfold cfjlzTubePairTest f physicalPhaseDensity cfjlzTubeProfile
      dsimp only
      rw [hh,hq,one_mul]
      field_simp [hHC,show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
    · have hq:cfjlzPartition s=0:=by by_contra! H;exact hs (cfjlzPartition_support H)
      unfold cfjlzTubeProfile f physicalPhaseDensity
      dsimp only
      rw [hh,hq]
      simp
  have hS:Function.support (fun s=>cfjlzTubeProfile T h i s*cfjlzTubePairTest φ m T.H (T.freq i) z s)⊆Ioc (-2:ℝ) 2:=by
    intro s hs
    have h1:s∈Icc (-1:ℝ) 1:=by by_contra! H;exact hs (by simp [cfjlzTubeProfile_zero H])
    exact ⟨by linarith [h1.1],by linarith [h1.2]⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hS]
  simp_rw [he]
  rw [integral_const_mul,real_affine_frequency_integral _ _ T.H_pos,Complex.real_smul]
  change (T.H:ℂ)⁻¹*((T.H:ℂ)*∫ξ,f ξ)=_
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast T.H_pos.ne'),one_mul]
  rfl

end R532.CFJLZSelection
