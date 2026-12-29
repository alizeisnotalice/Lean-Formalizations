module
public import R532.ActualAnnularGlobalBounded
public import R532.ActualAnnularMixedRetain

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem mixed_terminal_bounded_output (C:ℕ→ℝ)(c W Q D B H p:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hp:2≤p)(hp3:p≤3)(χ:CubicCutoff D B H):
    ∃J≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
      (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hComp:G.phaseCompatible φ)(hRmax:G.R≤64)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
      (Xbound:ℝ)(hX:∀u∈E,|G.X u|≤Xbound),
      (∫u in E,‖physicalForward φ G χ.χ f u‖)≤
        J*(volume.real E)^((1+1/p)/2)*G.R^(1/2-1/p)*physicalPNorm p f:=by
  obtain ⟨F,hF,hFar⟩:=mixed_general_far_integral C c p (by linarith) hC χ.χ χ.smooth (cubic_cutoff_compact χ) χ.band
  obtain ⟨K,hK,hWeight⟩:=cubicFarWeight_uniform_sum
  obtain ⟨N,hN⟩:=exists_nat_gt (Q+2)
  let A:=D*(2*Q)^(1/2-1/p)*(256*W)
  let J:=A*(2*(N:ℝ)+1)^(1/p)+F*(256*W)*K^(1/p)
  have hJ:0≤J:=by unfold J;positivity
  refine ⟨J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp hRmax f hf Xbound hX
  let P:=annularPhaseOfClass C c φ hc hφ
  let R:=G.R
  have hR:1≤R:=G.hR
  have hR0:0<R:=by linarith
  obtain ⟨T,hT⟩:=cubicOutputPiece_cover E G.X R hR0 Xbound hX
  let S:=fun l=>cubicOutputPiece E G.X R l
  let m:=fun l=>volume.real (S l)
  let near:=fun l=>cubicGlobalRetain f (cubicGridCenter R l) (Q*R)
  let V:=fun l=>∫y in actualSpatialWindow (cubicGridCenter R l) (Q*R),‖f y‖^p
  let U:=fun l=>∫y,cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^p
  have hSm:∀l,MeasurableSet (S l):=cubicOutputPiece_measurable E hE G.X G.hX R
  have hSsub:∀l,S l⊆E:=fun l=>inter_subset_left
  have hV:∀l,0≤V l:=fun l=>integral_nonneg fun _=>by positivity
  have hU:∀l,0≤U l:=fun l=>integral_nonneg fun y=>mul_nonneg (cubicFarWeight_nonneg _ _ _) (by positivity)
  have hMass:=cubicOutputPiece_mass E hE hVol G.X G.hX R hR0 T hT
  have hVI:=cubic_window_overlap hR0 (show 0≤Q by linarith) N hN T (fun y=>‖f y‖^p) ((show Integrable (fun y=>‖f y‖^p) by simpa [ENNReal.toReal_ofReal (by linarith:0≤p)] using hf.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using (show 0<p by linarith)) ENNReal.ofReal_ne_top)) (fun _=>by positivity)
  have hUI:=mixed_weighted_mass_sum R hR0 T f p (by linarith) hf K (hWeight R hR0 T)
  have hI:=cubicForward_norm_integrable hVol P G D B H hD χ hφM f
  have hEach:∀l∈T,(∫u in S l,‖physicalForward φ G χ.χ f u‖)≤
    A*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(V l)^(1/p)+
      F*(256*W)*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(U l)^(1/p):=by
    intro l hl
    let Gᵢ:=G.restrictGraph (hSsub l)
    let X:=cubicGridCenter R l
    have hVolᵢ:volume (S l)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono (hSsub l))
    have hx:∀u∈S l,|G.X u-X|≤R/2:=fun u hu=>cubicGridCell_center R hR0 l hu.2
    have hMlocal:m l≤4*W*R:=by
      have HH:=Gᵢ.spatial_mass_bound X 1 (by norm_num) (fun u hu=>(hx u hu).trans (by change R/2≤1*R;linarith))
      change volume (S l)≤ENNReal.ofReal (4*G.W*1*R) at HH
      have HT:volume (S l)≤ENNReal.ofReal (4*W*R):=HH.trans (ENNReal.ofReal_le_ofReal (by rw[mul_one];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGW (by norm_num)) hR0.le))
      have HR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top HT
      rwa[ENNReal.toReal_ofReal (by positivity)] at HR
    have hM1:1≤256*W:=by linarith
    have hMmax:m l≤256*W:=hMlocal.trans (by nlinarith [mul_le_mul_of_nonneg_left hRmax (show 0≤4*W by linarith)])
    have hmPow:=cubic_global_mass_power (m l) (256*W) ((1+1/p)/2) measureReal_nonneg hM1 hMmax (by positivity) (by
      have H:1/p≤1:=(div_le_iff₀ (by linarith:0<p)).mpr (by linarith)
      linarith)
    have hL2:=mixed_input_L2_bound (near l) p hp (mixedRetain_memLp f p hf X (Q*R)) X (Q*R) (by positivity) (cubicGlobalRetain_support f _ _)
    unfold physicalPNorm at hL2
    rw[mixedRetain_mass f p (by linarith)] at hL2
    change ‖near l‖≤(2*(Q*R))^(1/2-1/p)*(V l)^(1/p) at hL2
    rw[show 2*(Q*R)=2*Q*R by ring,Real.mul_rpow (by positivity) hR0.le] at hL2
    have hNearPoint:∀u,‖physicalForward φ G χ.χ (near l) u‖≤D*(2*Q)^(1/2-1/p)*R^(1/2-1/p)*(V l)^(1/p):=by
      intro u
      have H:=physicalForward_sup P G χ.χ (near l) χ.band χ.smooth.continuous.measurable hφM D hD χ.normBound u
      exact H.trans ((mul_le_mul_of_nonneg_left hL2 hD).trans_eq (by ring))
    haveI:IsFiniteMeasure (volume.restrict (S l)):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVolᵢ⟩
    have hNear:=setIntegral_mono_on ((cubicForward_norm_integrable hVol P G D B H hD χ hφM (near l)).mono_set (hSsub l))
      (integrable_const _) (hSm l) (fun u _=>hNearPoint u)
    rw[setIntegral_const,smul_eq_mul] at hNear
    change _≤m l*(D*(2*Q)^(1/2-1/p)*R^(1/2-1/p)*(V l)^(1/p)) at hNear
    have hNear':(∫u in S l,‖physicalForward φ G χ.χ (near l) u‖)≤A*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(V l)^(1/p):=
      hNear.trans ((mul_le_mul_of_nonneg_right hmPow (by positivity[hV l])).trans_eq (by unfold A;ring))
    let L:=F*R^(-3-1/p)*(U l)^(1/p)
    have hL:0≤L:=by unfold L; positivity[hU l]
    have hPoint:∀u∈S l,‖physicalForward φ G χ.χ f u‖≤‖physicalForward φ G χ.χ (near l) u‖+L:=by
      intro u hu
      have HF:=hFar φ hφ R hR X (G.planeMap u) (hx u hu) (G.hTime u (hSsub l hu)) Q hQL f hf
      change ‖physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u‖≤L at HF
      have HH:=norm_add_le (physicalForward φ G χ.χ (near l) u) (physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)
      rw[show physicalForward φ G χ.χ (near l) u+(physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)=physicalForward φ G χ.χ f u by abel] at HH
      exact HH.trans (add_le_add_right HF _)
    have hIn:=cubicForward_norm_integrable hVol P G D B H hD χ hφM (near l)
    have hEst:=setIntegral_mono_on (hI.mono_set (hSsub l)) ((hIn.mono_set (hSsub l)).add (integrable_const L)) (hSm l) hPoint
    change (∫x in S l,‖physicalForward P.phi G χ.χ f x‖)≤∫x in S l,‖physicalForward P.phi G χ.χ (near l) x‖+L at hEst
    rw[integral_add (hIn.mono_set (hSsub l)) (integrable_const _),integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,←Measure.real] at hEst
    change _≤(∫u in S l,‖physicalForward φ G χ.χ (near l) u‖)+m l*L at hEst
    have hRp:R^(-3-1/p)≤R^(1/2-1/p):=Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    have hE2:m l*L≤F*(256*W)*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(U l)^(1/p):=by
      calc
        _≤(256*W)*(m l)^((1+1/p)/2)*L:=mul_le_mul_of_nonneg_right hmPow hL
        _=F*(256*W)*(m l)^((1+1/p)/2)*R^(-3-1/p)*(U l)^(1/p):=by unfold L;ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRp (by positivity)) (Real.rpow_nonneg (hU l) _)
    exact hEst.trans (add_le_add hNear' hE2)
  change (∫u in E,‖physicalForward P.phi G χ.χ f u‖)≤_
  rw[congrArg (fun T:Set ℝ=>∫u in T,‖physicalForward P.phi G χ.χ f u‖) hT]
  change (∫u in ⋃l∈T,S l,‖physicalForward P.phi G χ.χ f u‖)≤_
  rw[integral_biUnion_finset T (fun l _=>hSm l) ((cubicOutputPiece_disjoint E G.X R hR0).set_pairwise _) (fun l _=>hI.mono_set (hSsub l))]
  apply (Finset.sum_le_sum hEach).trans
  have hA0:1-1/p≤(1+1/p)/2:=by
    have H:1/3≤1/p:=(le_div_iff₀ (by linarith:0<p)).mpr (by linarith)
    linarith
  have hNsum:=mixed_mass_holder T m V p ((1+1/p)/2) (volume.real E) ((2*(N:ℝ)+1)*physicalPMass p f) (by linarith) hA0
    (fun _ _=>measureReal_nonneg) (fun l _=>hV l) hMass.le hVI
  have hFsum:=mixed_mass_holder T m U p ((1+1/p)/2) (volume.real E) (K*physicalPMass p f) (by linarith) hA0
    (fun _ _=>measureReal_nonneg) (fun l _=>hU l) hMass.le hUI
  have he:(∑l∈T,(A*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(V l)^(1/p)+F*(256*W)*(m l)^((1+1/p)/2)*R^(1/2-1/p)*(U l)^(1/p)))=
    (A*R^(1/2-1/p))*(∑l∈T,(m l)^((1+1/p)/2)*(V l)^(1/p))+
      (F*(256*W)*R^(1/2-1/p))*(∑l∈T,(m l)^((1+1/p)/2)*(U l)^(1/p)):=by
    rw[Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro l hl <;> ring
  rw[he]
  refine (add_le_add (mul_le_mul_of_nonneg_left hNsum (by positivity)) (mul_le_mul_of_nonneg_left hFsum (by positivity))).trans_eq ?_
  unfold J physicalPNorm
  rw[Real.mul_rpow (by positivity) (physicalPMass_nonneg p f),Real.mul_rpow hK (physicalPMass_nonneg p f)]
  ring

end
end R532
