module
public import R532.ActualAnnularMixedSummation
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def MixedGlobalMassBound (C:ℕ→ℝ)(c W p:ℝ)(χ:ℝ→ℂ)(J:ℝ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→∀φ:ℝ→ℝ,
    ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫u in E,‖physicalForward φ G χ f u‖)≤J*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*physicalPNorm p f

theorem mixed_global_mass_of_broad (C:ℕ→ℝ)(c W p:ℝ)(hc:0<c)(hW:1≤W)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hBroad:AnnularBroadLaw C c)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,MixedGlobalMassBound C c W p χ J:=by
  obtain ⟨D,B,H,hD,hB,hH,_,hQ⟩:=cubic_cutoff_bounds χ hχ hBand
  obtain ⟨χ₁,hχ₁⟩:=hQ D le_rfl B le_rfl H le_rfl
  have hBand₀:∀ξ∉Icc (-9/8:ℝ) (9/8),localFrequencyCutoff ξ=0:=by
    intro ξ hξ
    by_contra h
    have HH:=localFrequencyCutoff_support h
    exact hξ ⟨by linarith[HH.1],by linarith[HH.2]⟩
  obtain ⟨D₀,B₀,H₀,hD₀,hB₀,hH₀,_,hQ₀⟩:=cubic_cutoff_bounds localFrequencyCutoff localFrequencyCutoff_smooth hBand₀
  obtain ⟨χ₀,hχ₀⟩:=hQ₀ D₀ le_rfl B₀ le_rfl H₀ le_rfl
  let Q:=max 1 (cubicRetainFactor C)
  obtain ⟨T,hT,hTerm⟩:=mixed_terminal_mass C c W Q D B H p hC hc hW (le_max_left _ _) (le_max_right _ _) hD.le hp hp3.le χ₁
  obtain ⟨T₀,hT₀,hTerm₀⟩:=mixed_terminal_mass C c W Q D₀ B₀ H₀ p hC hc hW (le_max_left _ _) (le_max_right _ _) hD₀.le hp hp3.le χ₀
  rw[hχ₀] at hTerm₀
  obtain ⟨η₂,hη₂,hηA₂,J₂,hJ₂,hPair₂⟩:=mixed_pair_of_broad C c W p (-3/4) ((2:ℝ)/2-3/4) hc hW hp hp3 hC hC₀ hC₁ hBroad (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η₃,hη₃,hηA₃,J₃,hJ₃,hPair₃⟩:=mixed_pair_of_broad C c W p (-3/4) ((3:ℝ)/2-3/4) hc hW hp hp3 hC hC₀ hC₁ hBroad (by norm_num) (by norm_num) (by norm_num)
  let A:ℝ:=(1+1/p)/2
  let K:=mixedProjectionConstant p D χ₁.χ
  let U:=fun η:ℝ=>(1-(4:ℝ)^(-η))⁻¹+(1-(4:ℝ)^(-(1-A)))⁻¹
  have hK:0≤K:=mixedProjectionConstant_nonneg _ _ _
  have hA:0<1-A:=by
    have HH:1/p≤1/2:=(div_le_iff₀ (by linarith:0<p)).mpr (by linarith)
    dsimp[A];linarith
  have hU:∀η>0,0≤U η:=by
    intro η hη
    have H1:(4:ℝ)^(-η)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have H2:(4:ℝ)^(-(1-A))<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    unfold U
    exact add_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
  let J:=T+128*T₀*K^(1/p)+256*(2*J₂*(2*K)^(1/p)*U η₂+2*J₃*(2*K)^(1/p)*U η₃)
  have hJ:0≤J:=by unfold J;positivity[hU η₂ hη₂,hU η₃ hη₃]
  refine ⟨J,hJ,?_⟩
  rw[←hχ₁]
  intro E hE hVol G hGW φ hφ hφM hComp f hf
  have hR0:0≤G.R:=by linarith[G.hR]
  have hFactor:0≤G.R^(1/2-1/p)*(volume.real E)^A*physicalPNorm p f:=by positivity[physicalPNorm_nonneg p f]
  by_cases hM:volume.real E=0
  · have hZero:volume E=0:=by
      have H:=ENNReal.ofReal_toReal hVol
      change ENNReal.ofReal (volume.real E)=volume E at H
      rw[hM,ENNReal.ofReal_zero] at H
      exact H.symm
    rw[Measure.restrict_eq_zero.mpr hZero,integral_zero_measure]
    positivity[physicalPNorm_nonneg p f]
  · have hm:0<volume.real E:=lt_of_le_of_ne measureReal_nonneg (Ne.symm hM)
    by_cases hR:G.R≤64
    · have HJ:T≤J:=by
        unfold J
        have H1:0≤128*T₀*K^(1/p):=by positivity
        have H2:0≤256*(2*J₂*(2*K)^(1/p)*U η₂+2*J₃*(2*K)^(1/p)*U η₃):=by positivity[hU η₂ hη₂,hU η₃ hη₃]
        linarith
      refine (hTerm E hE hVol G hGW φ hφ hφM hComp hR f hf).trans ?_
      calc
        _=T*(G.R^(1/2-1/p)*(volume.real E)^A*physicalPNorm p f):=by dsimp[A];ring
        _≤J*(G.R^(1/2-1/p)*(volume.real E)^A*physicalPNorm p f):=mul_le_mul_of_nonneg_right HJ hFactor
        _=_:=by dsimp[A];ring
    · obtain ⟨n,hn,hn'⟩:=mixedScale_exists G.R (by linarith)
      let P:=annularPhaseOfClass C c φ hc hφ
      let F:=fun u=>‖physicalForward φ G χ₁.χ f u‖
      let V:=mixedSingleMax G φ χ₁.χ f (6+n)
      let Z:=fun j u=>mixedPairMax G φ χ₁.χ f (6+(j+1)) 2 u+mixedPairMax G φ χ₁.χ f (6+(j+1)) 3 u
      have hFI:IntegrableOn F E:=cubicForward_norm_integrable hVol P G D B H hD.le χ₁ hφM f
      have hVI:IntegrableOn V E:=mixedSingleMax_integrable hVol G C c hc φ hφ hφM χ₁.χ χ₁.smooth.continuous.measurable χ₁.band f _
      have hZ1:∀j d,IntegrableOn (mixedPairMax G φ χ₁.χ f (6+(j+1)) d) E:=
        fun j d=>mixedPairMax_integrable hVol G C c hc φ hφ hφM χ₁.χ χ₁.smooth.continuous.measurable χ₁.band f _ _
      have hZI:∀j,IntegrableOn (Z j) E:=fun j=>(hZ1 j 2).add (hZ1 j 3)
      have HI:=integral_mono hFI ((hVI.const_mul 128).add ((integrable_finsetSum _ (fun j (_:j∈Finset.range n)=>hZI j)).const_mul 256))
        (fun u=>mixed_physical_pointwise G φ hφM χ₁.χ χ₁.smooth.continuous.measurable D hD.le χ₁.normBound χ₁.band f n u)
      change (∫u in E,F u)≤∫u in E,128*V u+256*∑j∈Finset.range n,Z j u at HI
      rw[integral_add (hVI.const_mul _) ((integrable_finsetSum _ (fun j (_:j∈Finset.range n)=>hZI j)).const_mul _),
        integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _=>hZI j)] at HI
      simp_rw[show ∀j,(∫u in E,Z j u)=(∫u in E,mixedPairMax G φ χ₁.χ f (6+(j+1)) 2 u)+(∫u in E,mixedPairMax G φ χ₁.χ f (6+(j+1)) 3 u) from
        fun j=>integral_add (hZ1 j 2) (hZ1 j 3),Finset.sum_add_distrib] at HI
      have HT:=mixed_dyadic_terminal_bound C c W p T₀ hp hp3 hc hT₀ hC hC₀ hC₁ hE hVol G hGW φ hφ hφM hComp D B H hD.le χ₁ f hf (6+n) (by omega) hn (by linarith) hTerm₀
      have H2:=mixed_pair_sum C c W p η₂ J₂ hp hp3 hc hη₂ hηA₂ hJ₂ hC hC₀ hC₁ hE hVol hm G hGW φ hφ hφM hComp D B H hD.le χ₁ f hf n 2 (Or.inl rfl) hn hPair₂
      have H3:=mixed_pair_sum C c W p η₃ J₃ hp hp3 hc hη₃ hηA₃ hJ₃ hC hC₀ hC₁ hE hVol hm G hGW φ hφ hφM hComp D B H hD.le χ₁ f hf n 3 (Or.inr rfl) hn hPair₃
      change (∫u in E,V u)≤T₀*G.R^(1/2-1/p)*(volume.real E)^A*K^(1/p)*physicalPNorm p f at HT
      change _≤2*J₂*G.R^(1/2-1/p)*(volume.real E)^A*(2*K)^(1/p)*physicalPNorm p f*U η₂ at H2
      change _≤2*J₃*G.R^(1/2-1/p)*(volume.real E)^A*(2*K)^(1/p)*physicalPNorm p f*U η₃ at H3
      refine HI.trans ((add_le_add (mul_le_mul_of_nonneg_left HT (by norm_num)) (mul_le_mul_of_nonneg_left (add_le_add H2 H3) (by norm_num))).trans ?_)
      calc
        _=(J-T)*(G.R^(1/2-1/p)*(volume.real E)^A*physicalPNorm p f):=by unfold J;ring
        _≤J*(G.R^(1/2-1/p)*(volume.real E)^A*physicalPNorm p f):=mul_le_mul_of_nonneg_right (by linarith) hFactor
        _=_:=by ring
end
end R532
