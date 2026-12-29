module
public import R532.ActualAnnularMixedPointwise
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixedMax_integrable {E:Set ℝ}(hVol:volume E≠⊤)(n:ℕ)(v:ℕ→ℝ→ℝ)
    (hv:∀i,Measurable (v i))(h0:∀i u,0≤v i u)(hB:∀i,∃B:ℝ,∀u,v i u≤B):
    IntegrableOn (fun u=>mixedMax n (fun i=>v i u)) E:=by
  choose B hB using hB
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  obtain ⟨a,ha,har,ham⟩:=mixedMax_arg n v hv
  have hB0:∀i,0≤B i:=fun i=>(h0 i 0).trans (hB i 0)
  apply (integrable_const (∑i∈Finset.range (n+1),B i)).mono' (mixedMax_measurable n v hv).aestronglyMeasurable
  exact ae_of_all _ fun u=>by
    rw[←ham u,Real.norm_of_nonneg (h0 _ _)]
    exact (hB _ _).trans (Finset.single_le_sum (fun i _=>hB0 i) (Finset.mem_range.mpr (by have H:=har u;omega)))

def mixedPairMax {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(j d:ℕ)(u:ℝ):ℝ:=
    mixedMax (2^j-d-1) (fun k=>min (mixedAmplitude G φ χ f j k u) (mixedAmplitude G φ χ f j (k+d) u))

def mixedSingleMax {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(j:ℕ)(u:ℝ):ℝ:=
    mixedMax (2^j-1) (fun k=>mixedAmplitude G φ χ f j k u)

theorem mixedSingleMax_integrable {E:Set ℝ}(hVol:volume E≠⊤)(G:AnnularGraph E)(C:ℕ→ℝ)(c:ℝ)(hc:0<c)(φ:ℝ→ℝ)
    (hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(χ:ℝ→ℂ)(hχ:Measurable χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(f:LineL2)(j:ℕ):
    IntegrableOn (mixedSingleMax G φ χ f j) E:=
  mixedMax_integrable hVol _ _ (fun k=>mixedAmplitude_measurable G C c hc φ hφ hφM χ hχ hBand f j k)
    (fun k u=>mixedAmplitude_nonneg ..) (fun k=>mixedAmplitude_bounded G φ χ f j k)

theorem mixedPairMax_integrable {E:Set ℝ}(hVol:volume E≠⊤)(G:AnnularGraph E)(C:ℕ→ℝ)(c:ℝ)(hc:0<c)(φ:ℝ→ℝ)
    (hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(χ:ℝ→ℂ)(hχ:Measurable χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(f:LineL2)(j d:ℕ):
    IntegrableOn (mixedPairMax G φ χ f j d) E:=by
  apply mixedMax_integrable hVol _ _
  · intro k
    exact (mixedAmplitude_measurable G C c hc φ hφ hφM χ hχ hBand f j k).min
      (mixedAmplitude_measurable G C c hc φ hφ hφM χ hχ hBand f j (k+d))
  · exact fun k u=>le_min (mixedAmplitude_nonneg ..) (mixedAmplitude_nonneg ..)
  · intro k
    obtain ⟨B,hB⟩:=mixedAmplitude_bounded G φ χ f j k
    exact ⟨B,fun u=>(min_le_left _ _).trans (hB u)⟩

theorem mixed_pair_sum (C:ℕ→ℝ)(c W p η J:ℝ)(hp:2≤p)(hp3:p<3)(hc:0<c)
    (hη:0<η)(hηA:η<(1+1/p)/2-(1-1/p))(hJ:0≤J)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)
    {E:Set ℝ}(hE:MeasurableSet E)(hVol:volume E≠⊤)(hm:0<volume.real E)
    (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(hComp:G.phaseCompatible φ)
    (D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (n d:ℕ)(hd: d=2∨d=3)(hR:1≤G.R/(mixedScale (6+n))^2)
    (hPair:MixedPairBound C c W p η J (mixedCutoff (-3/4)) (mixedCutoff ((d:ℝ)/2-3/4))):
    (∑j∈Finset.range n,∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤
      2*J*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*
      (2*mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f*
      ((1-(4:ℝ)^(-η))⁻¹+(1-(4:ℝ)^(-(1-(1+1/p)/2)))⁻¹):=by
  let m:=volume.real E
  let A:ℝ:=(1+1/p)/2
  let K:=2*J*G.R^(1/2-1/p)*(2*mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f
  have hR0:0≤G.R:=by linarith[G.hR]
  have hK:0≤K:=by unfold K;positivity[mixedProjectionConstant_nonneg p D χ.χ,physicalPNorm_nonneg p f]
  let x:=m/256
  have hx:0<x:=by unfold x;positivity
  have hA:0<1-A:=by
    have H:1/p≤1/2:=(div_le_iff₀ (by linarith:0<p)).mpr (by linarith)
    unfold A
    linarith
  have hEach:∀j∈Finset.range n,(∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤
      (K*m^A)*annularMassWeight (1-A) η (x/(4:ℝ)^j):=by
    intro j hj
    have hRj:1≤G.R/(mixedScale (6+(j+1)))^2:=by
      rw[mixedScale_sq] at hR ⊢
      apply (le_div_iff₀ (by positivity)).mpr
      have H:64*(4:ℝ)^(j+1)≤64*(4:ℝ)^n:=mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by norm_num)
      have H':64*(4:ℝ)^n≤G.R:=by
        have h:0<64*(4:ℝ)^n:=by positivity
        simpa only [one_mul] using (le_div_iff₀ h).mp hR
      linarith
    let S:=mixedScale (6+(j+1))
    have Hbase:=mixed_dyadic_pair_bound C c W p η J hp hp3 hc hη hηA hJ hC hC₀ hC₁ hE hVol G hGW φ hφ hφM hComp
      D B H hD χ f hf (6+(j+1)) d (by omega) hd hRj hPair
    have H1:=Hbase 1 (by simp)
    have H2:=Hbase (A-η) (by simp[A])
    change (∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤2*J*S^(1+1/p-2*1)*G.R^(1/2-1/p)*m^(1:ℝ)*
      (2*mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f at H1
    change (∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤2*J*S^(1+1/p-2*(A-η))*G.R^(1/2-1/p)*m^(A-η)*
      (2*mixedProjectionConstant p D χ.χ)^(1/p)*physicalPNorm p f at H2
    have H1':(∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤K*(S^(1+1/p-2*1)*m^(1:ℝ)):=H1.trans_eq (by unfold K;ring)
    have H2':(∫u in E,mixedPairMax G φ χ.χ f (6+(j+1)) d u)≤K*(S^(1+1/p-2*(A-η))*m^(A-η)):=H2.trans_eq (by unfold K;ring)
    have HH:=le_min H1' H2'
    rcases le_total (S^(1+1/p-2*1)*m^(1:ℝ)) (S^(1+1/p-2*(A-η))*m^(A-η)) with h|h
    · rw[min_eq_left (mul_le_mul_of_nonneg_left h hK)] at HH
      rw[←min_eq_left h,mixedScale_weight p η m S (by linarith[mixedScale_ge (6+(j+1)) (by omega)]) hm] at HH
      rw[show m/S^2=x/(4:ℝ)^j by unfold S x;rw[mixedScale_sq,pow_succ];field_simp;ring] at HH
      exact HH.trans_eq (by ring)
    · rw[min_eq_right (mul_le_mul_of_nonneg_left h hK)] at HH
      rw[←min_eq_right h,mixedScale_weight p η m S (by linarith[mixedScale_ge (6+(j+1)) (by omega)]) hm] at HH
      rw[show m/S^2=x/(4:ℝ)^j by unfold S x;rw[mixedScale_sq,pow_succ];field_simp;ring] at HH
      exact HH.trans_eq (by ring)
  apply (Finset.sum_le_sum hEach).trans
  rw[←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (annularMassWeight_sum (1-A) η x hA hη hx n)
    (mul_nonneg hK (Real.rpow_nonneg hm.le _))).trans_eq (by dsimp[K,A,m];ring)
end
end R532
