module
public import R532.ActualAnnularMixedDyadicMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixed_dyadic_pair_bound (C:ℕ→ℝ)(c W p η J:ℝ)(hp:2≤p)(hp3:p<3)(hc:0<c)
    (hη:0<η)(hηA:η<(1+1/p)/2-(1-1/p))(hJ:0≤J)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(hComp:G.phaseCompatible φ)
    (D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (j d:ℕ)(hj:6≤j)(hd: d=2∨d=3)(hR:1≤G.R/(mixedScale j)^2)
    (hPair:MixedPairBound C c W p η J (mixedCutoff (-3/4)) (mixedCutoff ((d:ℝ)/2-3/4))):
    ∀A∈({1,(1+1/p)/2-η}:Set ℝ),
      (∫u in E,mixedMax (2^j-d-1) (fun k=>min (mixedAmplitude G φ χ.χ f j k u) (mixedAmplitude G φ χ.χ f j (k+d) u)))≤
      2*J*(mixedScale j)^(1+1/p-2*A)*G.R^(1/2-1/p)*(volume.real E)^A*
      (2*mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f:=by
  intro A hA
  let S:=mixedScale j
  let n:=2^j-d-1
  let v:=fun k u=>min (mixedAmplitude G φ χ.χ f j k u) (mixedAmplitude G φ χ.χ f j (k+d) u)
  let V:=fun k=>mixedDyadicMass p f χ.χ j k+mixedDyadicMass p f χ.χ j (k+d)
  have hv:∀k,Measurable (v k):=fun k=>(mixedAmplitude_measurable G C c hc φ hφ hφM χ.χ χ.smooth.continuous.measurable χ.band f j k).min
    (mixedAmplitude_measurable G C c hc φ hφ hφM χ.χ χ.smooth.continuous.measurable χ.band f j (k+d))
  have hB:∀k,∃B:ℝ,∀u,v k u≤B:=by
    intro k
    obtain ⟨B,hB⟩:=mixedAmplitude_bounded G φ χ.χ f j k
    exact ⟨B,fun u=>(min_le_left _ _).trans (hB u)⟩
  have hA':1-1/p≤A:=by
    have hp0:0<p:=by linarith
    rcases hA with h|h
    · rw[h]
      have H:0≤1/p:=by positivity
      linarith
    · rw[show A=(1+1/p)/2-η from h];linarith
  have hS:8≤S:=mixedScale_ge j hj
  have hS0:0<S:=by linarith
  have hR0:0≤G.R:=by linarith[G.hR]
  have hV:∀k,0≤V k:=fun k=>add_nonneg (mixedDyadicMass_nonneg _ _ _ _ _) (mixedDyadicMass_nonneg _ _ _ _ _)
  have hPow:0≤1/p:=by positivity
  let K:=2*J*S^(1+1/p-2*A)*G.R^(1/2-1/p)
  have hK:0≤K:=by unfold K;positivity
  have hN:64≤2^j:=by
    have H:=pow_le_pow_right₀ (by norm_num:1≤(2:ℕ)) hj
    norm_num at H ⊢;exact H
  have hd':d≤3∧2≤d:=by rcases hd with rfl|rfl <;> omega
  have hN' : n+1+d=2^j:=by dsimp[n];omega
  obtain ⟨hI,hSum⟩:=mixedDyadicMass_projection f p hp hp3 hf χ.χ χ.smooth (cubic_cutoff_compact χ) D hD χ.normBound χ.band j
  have hLocal:∀k≤n,∀F⊆E,MeasurableSet F→(∫u in F,v k u)≤K*(volume.real F)^A*(V k)^(1/p):=by
    intro k hk F hSub hF
    let G₁:=G.restrictGraph hSub
    let ν:=mixedPairCenter j k
    have hν:|ν|≤2:=mixedPairCenter_bound j k (by omega)
    have hVol':volume F≠⊤:=ne_top_of_le_ne_top hVol (measure_mono hSub)
    have h1:=mixedPairCenter_first j k
    have h2:=mixedPairCenter_second j k d
    have hdL: -3≤((d:ℝ)-2)/2:=by
      have H:2≤(d:ℝ):=by exact_mod_cast hd'.2
      linarith
    have hdU:((d:ℝ)-1)/2≤3:=by
      have H:(d:ℝ)≤3:=by exact_mod_cast hd'.1
      linarith
    have hOne:∀ξ∈Icc (S*(annularFreqLeft j k-ν)) (S*(annularFreqLeft j (k+1)-ν)),mixedCutoff (-3/4) ξ=1:=by
      intro ξ hξ
      change ξ∈Icc (mixedScale j*(annularFreqLeft j k-mixedPairCenter j k)) (mixedScale j*(annularFreqLeft j (k+1)-mixedPairCenter j k)) at hξ
      rw[h1.1,h1.2] at hξ
      exact mixedCutoff_one _ _ (by constructor <;> linarith[hξ.1,hξ.2])
    have hOne':∀ξ∈Icc (S*(annularFreqLeft j (k+d)-ν)) (S*(annularFreqLeft j (k+d+1)-ν)),mixedCutoff ((d:ℝ)/2-3/4) ξ=1:=by
      intro ξ hξ
      change ξ∈Icc (mixedScale j*(annularFreqLeft j (k+d)-mixedPairCenter j k)) (mixedScale j*(annularFreqLeft j (k+d+1)-mixedPairCenter j k)) at hξ
      rw[h2.1,h2.2] at hξ
      exact mixedCutoff_one _ _ (by constructor <;> linarith[hξ.1,hξ.2])
    have HH:=mixed_scaled_pair C c W p η J hp hc hη hJ hC hC₀ hC₁ _ _ hPair hF hVol' G₁ hGW φ hφ
      (G.restrictGraph_compatible hSub φ hComp) χ.χ χ.smooth.continuous.measurable D hD χ.normBound f
      (annularFreqLeft j k) (annularFreqLeft j (k+1)) (annularFreqLeft j (k+d)) (annularFreqLeft j (k+d+1)) ν S hS hν hR
      (by change -3≤_;dsimp[S,ν];rw[h1.1];norm_num) (by dsimp[S,ν];rw[h1.2];norm_num)
      (by dsimp[S,ν];rw[h2.1];exact hdL) (by dsimp[S,ν];rw[h2.2];exact hdU) hOne hOne'
      (hI k (by omega)) (hI (k+d) (by omega)) A hA
    change (∫u in F,v k u)≤J*S^(1+1/p-2*A)*G.R^(1/2-1/p)*(volume.real F)^A*
      ((mixedDyadicMass p f χ.χ j k)^(1/p)+(mixedDyadicMass p f χ.χ j (k+d))^(1/p)) at HH
    refine HH.trans ?_
    have H1:(mixedDyadicMass p f χ.χ j k)^(1/p)≤(V k)^(1/p):=
      Real.rpow_le_rpow (mixedDyadicMass_nonneg _ _ _ _ _) (le_add_of_nonneg_right (mixedDyadicMass_nonneg _ _ _ _ _)) hPow
    have H2:(mixedDyadicMass p f χ.χ j (k+d))^(1/p)≤(V k)^(1/p):=
      Real.rpow_le_rpow (mixedDyadicMass_nonneg _ _ _ _ _) (le_add_of_nonneg_left (mixedDyadicMass_nonneg _ _ _ _ _)) hPow
    exact (mul_le_mul_of_nonneg_left (add_le_add H1 H2) (by positivity)).trans_eq (by unfold K;ring)
  have HH:=mixed_max_integral hE hVol n v hv (fun k u=>le_min (mixedAmplitude_nonneg ..) (mixedAmplitude_nonneg ..)) hB p A K (by linarith) hA' hK V hV hLocal
  change (∫u in E,mixedMax n (fun k=>v k u))≤_
  refine HH.trans ?_
  have hSum':∑k∈Finset.range (n+1),V k≤2*mixedProjectionConstant p D χ.χ*physicalPMass p f:=
    (mixedDyadicMass_sum p f χ.χ j (n+1) d hN'.le).trans (by linarith)
  have B0:=Real.rpow_le_rpow (Finset.sum_nonneg (fun k _=>hV k)) hSum' hPow
  refine (mul_le_mul_of_nonneg_left B0 (by positivity)).trans_eq ?_
  rw[Real.mul_rpow (by positivity[mixedProjectionConstant_nonneg p D χ.χ]) (physicalPMass_nonneg _ _)]
  unfold physicalPNorm K
  ring
end
end R532
