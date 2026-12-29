module
public import R532.ActualDiagonalLocalPower
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_add_power (a b p:ℝ)(ha:0≤a)(hb:0≤b)(hp:0≤p):
    (a+b)^p≤2^p*(a^p+b^p):=by
  rcases le_total a b with h|h
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (show a+b≤2*b by linarith) hp).trans (by
      rw[Real.mul_rpow (by norm_num) hb];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity))
  · exact (Real.rpow_le_rpow (add_nonneg ha hb) (show a+b≤2*a by linarith) hp).trans (by
      rw[Real.mul_rpow (by norm_num) ha];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity))

theorem diagonalForward_power_integrable {E:Set ℝ}(hVol:volume E≠⊤)
    (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(D B H:ℝ)(hD:0≤D)(χ:CubicCutoff D B H)
    (hφ:Measurable P.phi)(f:LineL2)(p:ℝ)(hp:0<p):
    IntegrableOn (fun u=>‖physicalForward P.phi G χ.χ f u‖^p) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  apply (integrable_const ((D*‖f‖)^p)).mono'
  · exact ((physicalForward_measurable P G χ.χ f χ.band χ.smooth.continuous.measurable hφ).norm.pow_const _).aestronglyMeasurable
  · exact ae_of_all _ fun u=>by
      rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (physicalForward_sup P G χ.χ f χ.band χ.smooth.continuous.measurable hφ D hD χ.normBound u) hp.le

theorem diagonal_graph_bounded_output (C:ℕ→ℝ)(c W Q D B H p q J:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hp:2≤p)(hpq:p<q)(hJ:0≤J)(χ:CubicCutoff D B H)(hMass:ChartMassBound C c W p q χ.χ J):
    ∃A≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)
      (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hComp:G.phaseCompatible φ)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
      (Xbound:ℝ)(hX:∀u∈E,|G.X u|≤Xbound),
      (∫u in E,‖physicalForward φ G χ.χ f u‖^p)≤
        A*G.R^(p/2-p/q)*physicalPMass p f:=by
  obtain ⟨F,hF,hFar⟩:=mixed_general_far_integral C c p (by linarith) hC χ.χ χ.smooth (cubic_cutoff_compact χ) χ.band
  obtain ⟨K,hK,hWeight⟩:=cubicFarWeight_uniform_sum
  obtain ⟨N,hN⟩:=exists_nat_gt (Q+2)
  let A₁:ℝ:=(1+p/(q-p))*J^p*(4*W)^(1-p/q)
  let A₂:ℝ:=4*W*F^p
  let A:=2^p*(A₁*(2*(N:ℝ)+1)+A₂*K)
  have hA1:0≤A₁:=by unfold A₁;positivity
  have hA2:0≤A₂:=by unfold A₂;positivity
  have hA:0≤A:=by unfold A;positivity
  refine ⟨A,hA,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf Xbound hX
  let P:=annularPhaseOfClass C c φ hc hφ
  let R:=G.R
  have hR:1≤R:=G.hR
  have hR0:0<R:=by linarith
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hEexp:0≤1-p/q:=by have H:p/q≤1:=(div_le_iff₀ hq0).mpr (by linarith);linarith
  obtain ⟨T,hT⟩:=cubicOutputPiece_cover E G.X R hR0 Xbound hX
  let S:=fun l=>cubicOutputPiece E G.X R l
  let m:=fun l=>volume.real (S l)
  let near:=fun l=>cubicGlobalRetain f (cubicGridCenter R l) (Q*R)
  let V:=fun l=>∫y in actualSpatialWindow (cubicGridCenter R l) (Q*R),‖f y‖^p
  let U:=fun l=>∫y,cubicFarWeight R (cubicGridCenter R l) y*‖f y‖^p
  have hSm:∀l,MeasurableSet (S l):=cubicOutputPiece_measurable E hE G.X G.hX R
  have hSsub:∀l,S l⊆E:=fun l=>inter_subset_left
  have hV:∀l,0≤V l:=fun l=>integral_nonneg (fun _=>by positivity)
  have hU:∀l,0≤U l:=fun l=>integral_nonneg (fun y=>mul_nonneg (cubicFarWeight_nonneg _ _ _) (by positivity))
  have hVI:=cubic_window_overlap hR0 (show 0≤Q by linarith) N hN T (fun y=>‖f y‖^p)
     (show Integrable (fun y=>‖f y‖^p) by simpa [ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top) (fun _=>by positivity)
  have hUI:=mixed_weighted_mass_sum R hR0 T f p (by linarith) hf K (hWeight R hR0 T)
  have hInt:=diagonalForward_power_integrable hVol P G D B H hD χ hφM f p hp0
  have hEach:∀l∈T,(∫u in S l,‖physicalForward φ G χ.χ f u‖^p)≤
      2^p*(A₁*R^(p/2-p/q)*V l+A₂*R^(p/2-p/q)*U l):=by
    intro l hl
    let Gᵢ:=G.restrictGraph (hSsub l)
    let X:=cubicGridCenter R l
    have hVolᵢ:volume (S l)≠⊤:=ne_top_of_le_ne_top hVol (measure_mono (hSsub l))
    have hx:∀u∈S l,|G.X u-X|≤R/2:=fun u hu=>cubicGridCell_center R hR0 l hu.2
    have hNear:=diagonal_graph_power_local C c W p q hc (by linarith) hpq D B H hD χ J hJ hMass
      (S l) (hSm l) hVolᵢ Gᵢ hGW φ hφ hφM hComp (near l) (mixedRetain_memLp f p hf X (Q*R))
    rw[mixedRetain_mass f p hp0] at hNear
    change (∫u in S l,‖physicalForward φ G χ.χ (near l) u‖^p)≤(1+p/(q-p))*J^p*R^(p/2-1)*(m l)^(1-p/q)*V l at hNear
    have hMlocal:m l≤4*W*R:=by
      have HH:=Gᵢ.spatial_mass_bound X 1 (by norm_num) (fun u hu=>(hx u hu).trans (by change R/2≤1*R;linarith))
      change volume (S l)≤ENNReal.ofReal (4*G.W*1*R) at HH
      have HT:volume (S l)≤ENNReal.ofReal (4*W*R):=HH.trans (ENNReal.ofReal_le_ofReal (by rw[mul_one];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGW (by norm_num)) hR0.le))
      have HR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top HT
      rwa[ENNReal.toReal_ofReal (by positivity)] at HR
    have hNear':(∫u in S l,‖physicalForward φ G χ.χ (near l) u‖^p)≤A₁*R^(p/2-p/q)*V l:=by
      refine hNear.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hMlocal hEexp) (by positivity)) (hV l)).trans_eq ?_)
      unfold A₁
      rw[Real.mul_rpow (by positivity) hR0.le]
      have H:R^(p/2-1)*R^(1-p/q)=R^(p/2-p/q):=by rw[←Real.rpow_add hR0];congr 1;ring
      calc
        _=(1+p/(q-p))*J^p*(4*W)^(1-p/q)*(R^(p/2-1)*R^(1-p/q))*V l:=by ring
        _=_:=by rw[H]
    let L:=F*R^(-3-1/p)*(U l)^(1/p)
    have hL:0≤L:=by unfold L;positivity[hU l]
    have hPoint:∀u∈S l,‖physicalForward φ G χ.χ f u‖≤‖physicalForward φ G χ.χ (near l) u‖+L:=by
      intro u hu
      have HF:=hFar φ hφ R hR X (G.planeMap u) (hx u hu) (G.hTime u (hSsub l hu)) Q hQL f hf
      change ‖physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u‖≤L at HF
      have HH:=norm_add_le (physicalForward φ G χ.χ (near l) u) (physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)
      rw[show physicalForward φ G χ.χ (near l) u+(physicalForward φ G χ.χ f u-physicalForward φ G χ.χ (near l) u)=physicalForward φ G χ.χ f u by abel] at HH
      exact HH.trans (add_le_add_right HF _)
    haveI:IsFiniteMeasure (volume.restrict (S l)):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVolᵢ⟩
    have hIn:IntegrableOn (fun u=>‖physicalForward φ G χ.χ (near l) u‖^p) (S l):=
      (diagonalForward_power_integrable hVol P G D B H hD χ hφM (near l) p hp0).mono_set (hSsub l)
    have hEst:=setIntegral_mono_on (hInt.mono_set (hSsub l)) ((hIn.add (integrable_const (L^p))).const_mul (2^p)) (hSm l)
      (fun u hu=>(Real.rpow_le_rpow (norm_nonneg _) (hPoint u hu) hp0.le).trans (diagonal_add_power _ _ p (norm_nonneg _) hL hp0.le))
    rw[integral_const_mul] at hEst
    change (∫u in S l,‖physicalForward φ G χ.χ f u‖^p)≤2^p*(∫u in S l,‖physicalForward φ G χ.χ (near l) u‖^p+L^p) at hEst
    rw[integral_add hIn (integrable_const _),setIntegral_const,smul_eq_mul] at hEst
    have hLpow:L^p=F^p*R^(-3*p-1)*U l:=by
      unfold L
      rw[Real.mul_rpow (by positivity) (Real.rpow_nonneg (hU l) _),Real.mul_rpow hF (Real.rpow_nonneg hR0.le _),
        ←Real.rpow_mul hR0.le,←Real.rpow_mul (hU l),show (-3-1/p)*p= -3*p-1 by field_simp <;> ring,
        show (1/p)*p=1 by field_simp,Real.rpow_one]
    have hFar':m l*L^p≤A₂*R^(p/2-p/q)*U l:=by
      rw[hLpow]
      have hRp:R^(-3*p)≤R^(p/2-p/q):=Real.rpow_le_rpow_of_exponent_le hR (by nlinarith [mul_nonneg hp0.le hEexp])
      have hRec:R*R^(-3*p-1)=R^(-3*p):=by
        conv_lhs=>enter[1];rw[←Real.rpow_one R]
        rw[←Real.rpow_add hR0];congr 1;ring
      calc
        _≤(4*W*R)*(F^p*R^(-3*p-1)*U l):=mul_le_mul_of_nonneg_right hMlocal (by positivity[hU l])
        _=A₂*(R*R^(-3*p-1))*U l:=by unfold A₂;ring
        _=A₂*R^(-3*p)*U l:=by rw[hRec]
        _≤_:=by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRp hA2) (hU l)
    exact hEst.trans (mul_le_mul_of_nonneg_left (add_le_add hNear' hFar') (by positivity))
  change (∫u in E,‖physicalForward P.phi G χ.χ f u‖^p)≤_
  rw[congrArg (fun T:Set ℝ=>∫u in T,‖physicalForward P.phi G χ.χ f u‖^p) hT]
  rw[integral_biUnion_finset T (fun l _=>hSm l) ((cubicOutputPiece_disjoint E G.X R hR0).set_pairwise _) (fun l _=>hInt.mono_set (hSsub l))]
  apply (Finset.sum_le_sum hEach).trans
  have he:(∑l∈T,2^p*(A₁*R^(p/2-p/q)*V l+A₂*R^(p/2-p/q)*U l))=
    2^p*((A₁*R^(p/2-p/q))*(∑l∈T,V l)+(A₂*R^(p/2-p/q))*(∑l∈T,U l)):=by
      rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  rw[he]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hVI (by positivity)) (mul_le_mul_of_nonneg_left hUI (by positivity))) (by positivity)).trans_eq ?_
  unfold A physicalPMass
  ring
end
end R532
