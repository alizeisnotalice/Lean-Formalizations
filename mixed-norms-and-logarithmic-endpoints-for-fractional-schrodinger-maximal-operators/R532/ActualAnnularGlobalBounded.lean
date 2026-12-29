module
public import R532.ActualAnnularGlobalPartition

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem cubicForward_norm_integrable {E:Set ℝ}(hVol:volume E≠⊤)
    (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)
    (hφ:Measurable P.phi)(f:LineL2):
    IntegrableOn (fun u=>‖physicalForward P.phi G χ.χ f u‖) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  apply (integrable_const (D*‖f‖)).mono'
  · exact (physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφ).norm.aestronglyMeasurable
  · exact ae_of_all _ fun u=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφ D hD χ.normBound u

theorem cubic_global_bounded_output (C:ℕ→ℝ)(c W Q D B H ε A:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hε:0<ε)(hε1:ε<1/20)(hA:0≤A)
    (hLocal:∀M:ℝ,CubicLocalBound C c W Q D B H ε A M)(χ:CubicCutoff D B H):
    ∃J≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
      (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hComp:G.phaseCompatible φ)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)
      (Xbound:ℝ)(hX:∀u∈E,|G.X u|≤Xbound),
      (∫u in E,‖physicalForward φ G χ.χ f u‖)≤
        J*(volume.real E)^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
  obtain ⟨F,hF,hFar⟩:=cubic_general_far_integral C c hC χ.χ χ.smooth (cubic_cutoff_compact χ) χ.band
  obtain ⟨K,hK,hWeight⟩:=cubicFarWeight_uniform_sum
  obtain ⟨N,hN⟩:=exists_nat_gt (Q+2)
  let J:=A*(2*(N:ℝ)+1)^(1/3:ℝ)+F*(4*W)*K^(1/3:ℝ)
  have hJ:0≤J:=by unfold J;positivity
  refine ⟨J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf Xbound hX
  let P:=annularPhaseOfClass C c φ hc hφ
  let R:=G.R
  have hR:1≤R:=G.hR
  have hR0:0<R:=by linarith
  obtain ⟨T,hT⟩:=cubicOutputPiece_cover E G.X R hR0 Xbound hX
  let S:=fun l=>cubicOutputPiece E G.X R l
  let m:=fun l=>volume.real (S l)
  let near:=fun l=>cubicGlobalRetain f (cubicGridCenter R l) (Q*R)
  let V:=fun l=>∫y in actualSpatialWindow (cubicGridCenter R l) (Q*R),‖f y‖^3
  let U:=fun l=>∫y,cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^3
  have hSm:∀l,MeasurableSet (S l):=cubicOutputPiece_measurable E hE G.X G.hX R
  have hSsub:∀l,S l⊆E:=fun l=>inter_subset_left
  have hV:∀l,0≤V l:=fun l=>integral_nonneg fun _=>by positivity
  have hU:∀l,0≤U l:=fun l=>integral_nonneg fun y=>mul_nonneg (cubicFarWeight_nonneg _ _ _) (by positivity)
  have hMass:=cubicOutputPiece_mass E hE hVol G.X G.hX R hR0 T hT
  have hVI:=cubic_window_overlap hR0 (show 0≤Q by linarith) N hN T (fun y=>‖f y‖^3) (hf.integrable_norm_pow (by norm_num)) (fun _=>by positivity)
  have hUI:=cubic_weighted_mass_sum R hR0 T f hf K (hWeight R hR0 T)
  have hI:=cubicForward_norm_integrable hVol P G D B H hD χ hφM f
  have hEach:∀l∈T,(∫u in S l,‖physicalForward φ G χ.χ f u‖)≤
    A*(m l)^(2/3+ε)*R^(1/6:ℝ)*(V l)^(1/3:ℝ)+
      F*(4*W)*(m l)^(2/3+ε)*R^(1/6:ℝ)*(U l)^(1/3:ℝ):=by
    intro l hl
    let Gᵢ:=G.restrictGraph (hSsub l)
    let X:=cubicGridCenter R l
    have hVolᵢ:volume (S l)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono (hSsub l))
    have hx:∀u∈S l,|G.X u-X|≤R/2:=fun u hu=>cubicGridCell_center R hR0 l hu.2
    have hNear:=hLocal (m l) (S l) (hSm l) hVolᵢ le_rfl Gᵢ hGW φ hφ hφM hComp χ (near l)
      (cubicGlobalRetain_mem3 f hf X (Q*R)) X X
      (fun u hu=>(hx u hu).trans (by change R/2≤Q*R;nlinarith[mul_le_mul_of_nonneg_right hQ hR0.le]))
      (cubicGlobalRetain_support f X (Q*R))
    rw[cubicGlobalRetain_mass] at hNear
    change (∫u in S l,‖physicalForward φ G χ.χ (near l) u‖)≤A*(m l)^(2/3+ε)*R^(1/6:ℝ)*(V l)^(1/3:ℝ) at hNear
    let L:=F*R^(-10/3:ℝ)*(U l)^(1/3:ℝ)
    have hL:0≤L:=by unfold L; positivity[hU l]
    have hPoint:∀u∈S l,‖physicalForward φ G χ.χ f u‖≤‖physicalForward φ G χ.χ (near l) u‖+L:=by
      intro u hu
      have HF:=hFar φ hφ R hR X (G.planeMap u) (hx u hu) (G.hTime u (hSsub l hu)) Q hQL f hf
      change ‖physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u‖≤L at HF
      have HH:=norm_add_le (physicalForward φ G χ.χ (near l) u) (physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)
      rw[show physicalForward φ G χ.χ (near l) u+(physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)=physicalForward φ G χ.χ f u by abel] at HH
      exact HH.trans (add_le_add_right HF _)
    haveI:IsFiniteMeasure (volume.restrict (S l)):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVolᵢ⟩
    have hIn:=cubicForward_norm_integrable hVol P G D B H hD χ hφM (near l)
    have hEst:=setIntegral_mono_on (hI.mono_set (hSsub l)) ((hIn.mono_set (hSsub l)).add (integrable_const L)) (hSm l) hPoint
    change (∫x in S l,‖physicalForward P.phi G χ.χ f x‖)≤∫x in S l,‖physicalForward P.phi G χ.χ (near l) x‖+L at hEst
    rw[integral_add (hIn.mono_set (hSsub l)) (integrable_const _),integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,←Measure.real] at hEst
    change _≤(∫u in S l,‖physicalForward φ G χ.χ (near l) u‖)+m l*L at hEst
    have hMlocal:m l≤4*W*R:=by
      have HH:=Gᵢ.spatial_mass_bound X 1 (by norm_num) (fun u hu=>(hx u hu).trans (by change R/2≤1*R;linarith))
      change volume (S l)≤ENNReal.ofReal (4*G.W*1*R) at HH
      have HT:volume (S l)≤ENNReal.ofReal (4*W*R):=HH.trans (ENNReal.ofReal_le_ofReal (by rw[mul_one];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGW (by norm_num)) hR0.le))
      have HR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top HT
      rwa[ENNReal.toReal_ofReal (by positivity)] at HR
    have hM1:1≤4*W*R:=by nlinarith[mul_le_mul hW hR (by norm_num:0≤(1:ℝ)) (by linarith)]
    have hmPow:=cubic_global_mass_power (m l) (4*W*R) (2/3+ε) measureReal_nonneg hM1 hMlocal (by linarith) (by linarith)
    have hp:R*R^(-10/3:ℝ)≤R^(1/6:ℝ):=by
      conv_lhs=>enter [1]; rw[←Real.rpow_one R]
      rw[←Real.rpow_add hR0]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have hE2:m l*L≤F*(4*W)*(m l)^(2/3+ε)*R^(1/6:ℝ)*(U l)^(1/3:ℝ):=by
      calc
        _≤(4*W*R)*(m l)^(2/3+ε)*L:=mul_le_mul_of_nonneg_right hmPow hL
        _=F*(4*W)*(m l)^(2/3+ε)*(R*R^(-10/3:ℝ))*(U l)^(1/3:ℝ):=by unfold L;ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.rpow_nonneg (hU l) _)
    exact hEst.trans (add_le_add hNear hE2)
  change (∫u in E,‖physicalForward P.phi G χ.χ f u‖)≤_
  rw[congrArg (fun T:Set ℝ=>∫u in T,‖physicalForward P.phi G χ.χ f u‖) hT]
  change (∫u in ⋃l∈T,S l,‖physicalForward P.phi G χ.χ f u‖)≤_
  rw[integral_biUnion_finset T (fun l _=>hSm l) ((cubicOutputPiece_disjoint E G.X R hR0).set_pairwise _) (fun l _=>hI.mono_set (hSsub l))]
  apply (Finset.sum_le_sum hEach).trans
  have hNsum:=cubic_mass_holder T m V (2/3+ε) (volume.real E) ((2*(N:ℝ)+1)*cubicInputMass f) (by linarith)
    (fun _ _=>measureReal_nonneg) (fun l _=>hV l) hMass.le hVI
  have hFsum:=cubic_mass_holder T m U (2/3+ε) (volume.real E) (K*cubicInputMass f) (by linarith)
    (fun _ _=>measureReal_nonneg) (fun l _=>hU l) hMass.le hUI
  have he:(∑l∈T,(A*(m l)^(2/3+ε)*R^(1/6:ℝ)*(V l)^(1/3:ℝ)+F*(4*W)*(m l)^(2/3+ε)*R^(1/6:ℝ)*(U l)^(1/3:ℝ)))=
    (A*R^(1/6:ℝ))*(∑l∈T,(m l)^(2/3+ε)*(V l)^(1/3:ℝ))+
      (F*(4*W)*R^(1/6:ℝ))*(∑l∈T,(m l)^(2/3+ε)*(U l)^(1/3:ℝ)):=by
    rw[Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro l hl <;> ring
  rw[he]
  refine (add_le_add (mul_le_mul_of_nonneg_left hNsum (by positivity)) (mul_le_mul_of_nonneg_left hFsum (by positivity))).trans_eq ?_
  unfold J
  rw[Real.mul_rpow (by positivity) (cubicInputMass_nonneg f),Real.mul_rpow hK (cubicInputMass_nonneg f)]
  ring

end
end R532
