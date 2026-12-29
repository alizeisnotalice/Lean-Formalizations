module
public import R532.ActualAnnularMixedGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def CubicWeakMassBound (C:ℕ→ℝ)(c W q:ℝ)(χ:ℝ→ℂ)(J:ℝ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→∀φ:ℝ→ℝ,
    ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→∀f:LineL2,MemLp (f:ℝ→ℂ) 3→
      (∫u in E,‖physicalForward φ G χ f u‖)≤J*G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*(cubicInputMass f)^(1/3:ℝ)

theorem cubic_weak_mass_of_broad (C:ℕ→ℝ)(c W q:ℝ)(hc:0<c)(hW:1≤W)(hq:3<q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hBroad:AnnularBroadLaw C c)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,CubicWeakMassBound C c W q χ J:=by
  have hq0:0<q:=by linarith
  have hq':1/q<1/3:=(div_lt_iff₀ hq0).mpr (by linarith)
  let ε:=min ((1/3-1/q)/2) (1/40)
  have hε:0<ε:=lt_min (by linarith) (by norm_num)
  have hε1:ε<1/20:=(min_le_right _ _).trans_lt (by norm_num)
  have hExp:2/3+ε≤1-1/q:=by linarith[min_le_left ((1/3-1/q)/2) (1/40)]
  obtain ⟨b,hb,Cb,hCb,K,hAt⟩:=hBroad (ε/8) (ε/20000) (by positivity) (by positivity)
  obtain ⟨J,hJ,hMass⟩:=cubic_global_mass_of_broad C c W (ε/8) b Cb (ε/20000) ε K
    hC hC₀ hC₁ hc hW (by positivity) (by linarith) hb hCb (by positivity) (by linarith) hε hε1 hAt χ hχ hBand
  obtain ⟨L,hL,hSup⟩:=cubic_global_sup C c hC χ hχ hBand
  refine ⟨J+L,by positivity,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf
  have hR:0≤G.R:=by linarith[G.hR]
  let m:=volume.real E
  have hm:0≤m:=measureReal_nonneg
  by_cases hm1:1≤m
  · have HH:=hMass E hE hVol G hGW φ hφ hφM hComp f hf
    have HM:=Real.rpow_le_rpow_of_exponent_le hm1 hExp
    refine HH.trans ?_
    calc
      _≤(J+L)*m^(1-1/q)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) HM (by positivity) (by positivity)) (by positivity)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _)
      _=_:=by dsimp[m];ring
  · obtain ⟨D,B,H,hD,hB,hH,_,hQ⟩:=cubic_cutoff_bounds χ hχ hBand
    obtain ⟨Q,hQ'⟩:=hQ D le_rfl B le_rfl H le_rfl
    let P:=annularPhaseOfClass C c φ hc hφ
    have hI:=cubicForward_norm_integrable hVol P G D B H hD.le Q hφM f
    rw[hQ'] at hI
    haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
    have HH:=setIntegral_mono_on hI (integrable_const _) hE (fun u hu=>hSup E G φ hφ hφM hc f hf u hu)
    rw[setIntegral_const,smul_eq_mul] at HH
    have hPow:m≤m^(1-1/q):=by
      by_cases hz:m=0
      · rw[hz];positivity
      have hmp:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
      have H:0≤1/q:=by positivity
      have HR:=Real.rpow_le_rpow_of_exponent_ge hmp (le_of_not_ge hm1) (show 1-1/q≤1 by linarith)
      simpa only[Real.rpow_one] using HR
    refine HH.trans ?_
    change m*(L*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ))≤_
    exact (mul_le_mul hPow (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show L≤J+L by linarith) (by positivity))
      (Real.rpow_nonneg (cubicInputMass_nonneg f) _)) (by positivity[cubicInputMass_nonneg f]) (by positivity)).trans_eq (by dsimp[m];ring)
end
end R532
