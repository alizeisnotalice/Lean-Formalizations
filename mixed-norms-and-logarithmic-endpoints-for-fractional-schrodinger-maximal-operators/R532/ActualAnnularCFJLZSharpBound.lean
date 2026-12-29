module
public import R532.ActualAnnularCFJLZBroadExplicit

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- A priori L¹ frequency norm on a finite actual compact band. -/
theorem annularCompact_L1 (h:ℝ→ℂ)(hh:Measurable h)(hL:MemLp h 2 volume)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Ico (-2:ℝ) 2∨h ξ=0):
    ∫ξ,‖h ξ‖≤2*Real.sqrt (∫ξ,‖h ξ‖^2):=by
  let U:=Ico (-2:ℝ) 2
  let μ:=volume.restrict U
  haveI:IsFiniteMeasure μ:=⟨by simp [μ,U]⟩
  have hL':MemLp h 2 μ:=hL.mono_measure Measure.restrict_le_self
  have h1:MemLp (fun _:ℝ=>(1:ℂ)) 2 μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (show MemLp h (ENNReal.ofReal 2) μ by simpa using hL')
    (show MemLp (fun _:ℝ=>(1:ℂ)) (ENNReal.ofReal 2) μ by simpa using h1)
  simp only [norm_one,one_mul,mul_one,Real.rpow_two,Real.one_rpow,integral_const] at H
  have hMass:μ.real univ=4:=by unfold μ U Measure.real;norm_num [Real.volume_Ico]
  rw[smul_eq_mul,hMass,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  norm_num at H
  rw[mul_comm] at H
  have hEq:(∫ξ,‖h ξ‖)=(∫ξ,‖h ξ‖∂μ):=by
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [hSupp] with ξ hx
    rcases hx with H|H
    · simp [U,H]
    · by_cases H':ξ∈Ico (-2:ℝ) 2 <;> simp [H,H']
  have hEq2:(∫ξ,‖h ξ‖^2)=(∫ξ,‖h ξ‖^2∂μ):=by
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [hSupp] with ξ hx
    rcases hx with H|H
    · simp [U,H]
    · by_cases H':ξ∈Ico (-2:ℝ) 2 <;> simp [H,H']
  rw[hEq,hEq2]
  exact H

/-- Exact sharp interval version of the external broad estimate,
conditional only on the genuine external ActualBroadBound statement,
not on any sharpened or localized estimate. -/
theorem annularSharpBroad_of_smooth (Cphase Ctest:ℕ→ℝ)(hC:∀n,0<Ctest n)
    (D γ b Cb c ζ:ℝ)(hD:0≤D)(hCb:0<Cb)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)
    (hγ1:γ≤1)(hb:0<b)(hb1:b<1)
    (hBroad:ActualBroadBound (9/8) D γ b Cb Cphase Ctest c):
    ∃K₀≥2,∀K≥K₀,∀o:Plane,∀μ:Measure Plane,IsFiniteMeasure μ→
      (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
      ∀φ h (hφ:Measurable φ),ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∀ᵐ ξ∂volume,ξ∈Icc (-9/8:ℝ) (9/8)∨h ξ=0)→
      (∫z in annularSharpBroad φ h (halfOpenSquare o (K^2)) K (b/2) ζ,
        ‖actualPhaseEvolution φ h (fun _=>1) z‖^3∂μ) ≤
      (Cb*K^D*(∫ξ,‖h ξ‖^2))^(3/2:ℝ)+8*(K^(-13:ℝ))*((∫ξ,‖h ξ‖^2)^(3/2:ℝ)):=by
  -- Uniform large K is independent of φ,h,Q; select parameters directly.
  let C:=max (Ctest 0) (Ctest 1)
  obtain ⟨K₀,hK₀,hKlarge⟩:=annular_broad_largeK C ζ γ b hζ hγζ hb
  refine ⟨K₀,hK₀,?_⟩
  intro K hK' o μ hμ hGrowth φ h hφ hPhase hh hL hSup
  letI:IsFiniteMeasure μ:=hμ
  have hK:2≤K:=hK₀.trans hK'
  have hK0:0<K:=by linarith
  let Q:=halfOpenSquare o (K^2)
  let S:=annularSharpBroad φ h Q K (b/2) ζ
  let F:=actualPhaseEvolution φ h (fun _=>1)
  let L:=∫ξ,‖h ξ‖^2
  let H1:=∫ξ,‖h ξ‖
  have hL0:0≤L:=integral_nonneg fun _=>sq_nonneg _
  have hSupp:∀ᵐ ξ∂volume,ξ∈Ico (-2:ℝ) 2∨h ξ=0:=by
    filter_upwards [hSup] with ξ H
    exact H.imp_left (fun hξ=>⟨by linarith[hξ.1],by linarith[hξ.2]⟩)
  have hSup':∀ᵐ ξ∂volume,ξ∈Icc (-(9/8:ℝ)) (9/8)∨h ξ=0:=by simpa [neg_div] using hSup
  have hI:=compact_frequency_integrable h hL hSup'
  have hFcont:=actualPhaseEvolution_continuous φ h hφ hh hI (fun _=>1) measurable_const
    (D:=1) (by norm_num) (by simp)
  have hH1: H1≤2*Real.sqrt L:=annularCompact_L1 h hh hL hSupp
  have hNorm (z:Plane):∫ξ,‖physicalPhaseDensity φ h z ξ‖=H1/(2*Real.pi):=by
    simp_rw[physicalPhaseDensity_norm,integral_div]
    rfl
  let A:=S∩{z|H1/(2*Real.pi)≤K^5*‖F z‖}
  let B:=S\A
  have hQM:MeasurableSet Q:=by unfold Q halfOpenSquare;exact measurableSet_Ico.prod measurableSet_Ico
  have hSM:MeasurableSet S:=annularSharpBroad_measurable φ h hφ hh hI Q hQM K (b/2) ζ
  have hAM:MeasurableSet A:=hSM.inter (measurableSet_le measurable_const (measurable_const.mul hFcont.norm.measurable))
  have hBM:MeasurableSet B:=hSM.diff hAM
  -- use the same exact conversion, with the explicit large-K bounds.
  have hAin:A⊆actualBroadSet φ h Q K b γ Ctest:=by
    obtain ⟨h0,h1,h2⟩:=hKlarge K hK'
    intro z hz
    apply annularSharpBroad_high_explicit φ h hφ hh hI hSupp Ctest hC Q ζ γ b
      hζ hγ hγζ hγ1 hb hb1 K hK h0 h1 h2
    exact ⟨hz.1,by rw[hNorm];exact hz.2⟩
  have hFbound:∀z,‖F z‖≤H1/(2*Real.pi):=by
    intro z
    unfold F actualPhaseEvolution
    simp only [one_mul]
    exact (norm_integral_le_integral_norm _).trans_eq (hNorm z)
  have hFintegrable:Integrable (fun z=>‖F z‖^3) μ:=Integrable.of_bound
    (hFcont.norm.pow 3).aestronglyMeasurable ((H1/(2*Real.pi))^3) (ae_of_all _ fun z=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFbound z) _)
  have hBmass:μ.real B≤K^2:=by
    have H:μ.real (closedSquare o (K^2))≤K^2:=hGrowth o (K^2) (by nlinarith)
    apply (measureReal_mono ?_).trans H
    intro z hz
    have H:z∈Q:=hz.1.1
    exact ⟨Ico_subset_Icc_self H.1,Ico_subset_Icc_self H.2⟩
  have hAint:(∫z in A,‖F z‖^3∂μ)≤(Cb*K^D*L)^(3/2:ℝ):=by
    have H:=hBroad K hK o μ (hGrowth) φ h hφ hPhase hh hL hSup'
    have h0:0≤∫z in actualBroadSet φ h Q K b γ Ctest,‖F z‖^3∂μ:=
      integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)
    have HH:=Real.rpow_le_rpow (Real.rpow_nonneg h0 _) H (by norm_num :0≤(3/2:ℝ))
    rw[←Real.rpow_mul h0] at HH
    norm_num at HH
    exact (setIntegral_mono_set hFintegrable.integrableOn (ae_of_all _ fun _=>pow_nonneg (norm_nonneg _) _) (ae_of_all _ hAin)).trans HH
  have hBint:(∫z in B,‖F z‖^3∂μ)≤8*K^(-13:ℝ)*L^(3/2:ℝ):=by
    have hπ:1≤2*Real.pi:=by linarith [Real.two_le_pi]
    have hH1n:0≤H1:=integral_nonneg fun _=>norm_nonneg _
    have hPoint:∀z∈B,‖F z‖≤2*Real.sqrt L/K^5:=by
      intro z hz
      have h0:¬H1/(2*Real.pi)≤K^5*‖F z‖:=fun H=>hz.2 ⟨hz.1,H⟩
      have h1:K^5*‖F z‖≤H1:=(le_of_lt (not_le.mp h0)).trans
        (div_le_self hH1n hπ)
      apply (le_div_iff₀ (by positivity :0<K^5)).mpr
      linarith
    have hBound:∫z in B,‖F z‖^3∂μ≤(2*Real.sqrt L/K^5)^3*μ.real B:=by
      have H:=setIntegral_mono_on hFintegrable.integrableOn (integrable_const _).integrableOn hBM
        (fun z hz=>pow_le_pow_left₀ (norm_nonneg _) (hPoint z hz) 3)
      simpa only [integral_const,smul_eq_mul,mul_comm,Measure.real,Measure.restrict_apply_univ] using H
    refine hBound.trans ((mul_le_mul_of_nonneg_left hBmass (by positivity)).trans_eq ?_)
    have hKpow:(K^5)^3=K^15:=by rw[←pow_mul]
    have hS:Real.sqrt L^3=L^(3/2:ℝ):=by rw[Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hL0];norm_num
    rw[div_pow,mul_pow,hKpow,hS,Real.rpow_neg hK0.le]
    norm_num only [Real.rpow_ofNat]
    field_simp [hK0.ne'] <;> ring
  have hDecomp:S=A∪B:=by ext z;simp [A,B]
  have hAB:Disjoint A B:=disjoint_sdiff_left.symm
  change ∫z in S,‖F z‖^3∂μ≤_
  rw[hDecomp,setIntegral_union hAB hBM hFintegrable.integrableOn hFintegrable.integrableOn]
  exact add_le_add hAint hBint

end
end R532.CFJLZSelection
