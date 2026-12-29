module
public import R532.ActualAnnularMixedDyadicPair
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixed_dyadic_terminal_bound (C:ℕ→ℝ)(c W p J:ℝ)(hp:2≤p)(hp3:p<3)(hc:0<c)(hJ:0≤J)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(hComp:G.phaseCompatible φ)
    (D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (j:ℕ)(hj:6≤j)(hR:1≤G.R/(mixedScale j)^2)(hRmax:G.R/(mixedScale j)^2≤64)
    (hTerm:MixedTerminalMassBound C c W p localFrequencyCutoff J):
    (∫u in E,mixedMax (2^j-1) (fun k=>mixedAmplitude G φ χ.χ f j k u))≤
      J*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*(mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f:=by
  let S:=mixedScale j
  let n:=2^j-1
  let v:=fun k u=>mixedAmplitude G φ χ.χ f j k u
  let V:=mixedDyadicMass p f χ.χ j
  have hv:∀k,Measurable (v k):=fun k=>mixedAmplitude_measurable G C c hc φ hφ hφM χ.χ χ.smooth.continuous.measurable χ.band f j k
  have hB:∀k,∃B:ℝ,∀u,v k u≤B:=fun k=>mixedAmplitude_bounded G φ χ.χ f j k
  have hp0:0<p:=by linarith
  have hA':1-1/p≤(1+1/p)/2:=by
    have H:1/3≤1/p:=(le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hS:8≤S:=mixedScale_ge j hj
  have hS0:0<S:=by linarith
  have hR0:0≤G.R:=by linarith[G.hR]
  have hV:∀k,0≤V k:=fun k=>mixedDyadicMass_nonneg _ _ _ _ _
  let K:=J*G.R^(1/2-1/p)
  have hK:0≤K:=by unfold K;positivity
  have hN:0<2^j:=by positivity
  have hN':n+1=2^j:=by dsimp[n];omega
  obtain ⟨hI,hSum⟩:=mixedDyadicMass_projection f p hp hp3 hf χ.χ χ.smooth (cubic_cutoff_compact χ) D hD χ.normBound χ.band j
  have hLocal:∀k≤n,∀F⊆E,MeasurableSet F→(∫u in F,v k u)≤K*(volume.real F)^((1+1/p)/2)*(V k)^(1/p):=by
    intro k hk F hSub hF
    let G₁:=G.restrictGraph hSub
    let ν:=annularFreqCenter j k
    have hν:|ν|≤2:=annularFreqCenter_bounds j k (by omega)
    have hVol':volume F≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hSub)
    have h1:=mixedScale_center j k
    have hOne:∀ξ∈Icc (S*(annularFreqLeft j k-ν)) (S*(annularFreqLeft j (k+1)-ν)),localFrequencyCutoff ξ=1:=by
      intro ξ hξ
      change ξ∈Icc (mixedScale j*(annularFreqLeft j k-annularFreqCenter j k)) (mixedScale j*(annularFreqLeft j (k+1)-annularFreqCenter j k)) at hξ
      rw[h1.1,h1.2] at hξ
      unfold localFrequencyCutoff
      rw[actualLocalCutoff_one (by constructor <;> linarith[hξ.1,hξ.2])]
      norm_num
    exact mixed_scaled_single C c W p J hp hJ hC hC₀ hC₁ _ hTerm hF hVol' G₁ hGW φ hφ
      (G.restrictGraph_compatible hSub φ hComp) χ.χ χ.smooth.continuous.measurable D hD χ.normBound f
      (annularFreqLeft j k) (annularFreqLeft j (k+1)) ν S hS hν hR hRmax
      (by dsimp[S,ν];rw[h1.1];norm_num) (by dsimp[S,ν];rw[h1.2];norm_num) hOne (hI k (by omega))
  have HH:=mixed_max_integral hE hVol n v hv (fun k u=>mixedAmplitude_nonneg ..) hB p _ K (by linarith) hA' hK V hV hLocal
  change (∫u in E,mixedMax n (fun k=>v k u))≤_
  refine HH.trans ?_
  rw[hN'] 
  have B0:=Real.rpow_le_rpow (Finset.sum_nonneg (fun k _=>hV k)) hSum (by positivity:0≤1/p)
  refine (mul_le_mul_of_nonneg_left B0 (by positivity)).trans_eq ?_
  rw[Real.mul_rpow (mixedProjectionConstant_nonneg p D χ.χ) (physicalPMass_nonneg _ _)]
  unfold physicalPNorm K
  ring
end
end R532
