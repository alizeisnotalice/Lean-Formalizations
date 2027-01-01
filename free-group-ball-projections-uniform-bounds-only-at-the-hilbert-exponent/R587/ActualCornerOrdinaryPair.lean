module
public import R587.ActualCornerTestParameters
public import R587.ActualOrdinaryBallFinite
public import R587.ActualCornerLabelPairing
public import R587.ActualToeplitzPairing
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder ENNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_corner_ordinary_witness {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃ a C₀:ℝ,0<a∧0<C₀∧∃ M₀:ℕ,0<M₀∧
      ∀M≥M₀,∀N:ℕ,C₀*(M:ℝ)^8≤N→∀C∈ballOrdinaryBounds 2 N p,
      a*(M:ℝ)^(1/2-1/p)≤C:=by
  let κ:ℝ:=1/64
  let η:ℝ:=1/1000
  let q:=p/(p-1)
  have hp₀:0<p:=by linarith
  have hp₁:1<p:=by linarith
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hq₀:0<q:=by linarith
  have hpq:1/q+1/p=1:=by dsimp [q];field_simp;ring
  have hκ:0<κ:=by norm_num [κ]
  have hκ1:κ≤1/64:=by norm_num [κ]
  have hη:0<η:=by norm_num [η]
  obtain ⟨B,hB,HB⟩:=actual_corner_Toeplitz_test_norms hp hp4 hκ hκ1
  obtain ⟨C₀,hC₀,M₀,Hcode⟩:=actual_prefix_free_length_coding
    (by norm_num:0<(100000:ℝ)) (by norm_num:0≤(33:ℝ)) hη
  let a:=κ/(25*(2*Real.pi)^2)/(16*B^2)
  refine ⟨a,C₀,by unfold a;positivity,hC₀,max 1000 M₀,by omega,?_⟩
  intro M hM' N hN C hC
  have hM:1000≤M:=le_trans (le_max_left _ _) hM'
  have hM₀:M₀≤M:=le_trans (le_max_right _ _) hM'
  have hMpos:0<M:=by omega
  let k:=codingK 100000 M
  let n:=codingN M
  let h:=cornerPaperH M
  let δ:=h^2
  have hh:0<h:=cornerPaperH_pos hMpos
  have hh1:h≤1/100:=by linarith [cornerPaperH_small hM]
  obtain ⟨hk,hD,Hcode'⟩:=Hcode M hM₀
  obtain ⟨D⟩:=hD
  have hδ:0<δ:=(cornerTest_parameters hM).2.2.2.1
  have hδ1:δ≤1/16:=(cornerTest_parameters hM).2.2.2.2.1
  let α:=paperCornerAlpha M hMpos
  let β:=paperCornerBeta M hMpos
  let wLaw:=paperSkeletonLaw (n:=n) D hδ hδ1 α β
  obtain ⟨c,hc,hBad⟩:=cornerTest_center hM D
  obtain ⟨L,hL,he,hSel,hValid,hBad'⟩:=Hcode' D c N hc hN wLaw hBad
  let e:=prefixLift (prefixFamily n k) (paperExponents L)
  letI : Countable (PaperGroup n k) := he.countable
  let I:=paperTimeI h
  let J:=paperTimeJ M h κ
  obtain ⟨hI,hnI,hsI⟩:=cornerPaperI_time hM
  obtain ⟨hJ,hnJ,hsJ⟩:=cornerPaperJ_time hM hκ (by linarith)
  let X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)):=physicalToeplitzMatrix (k:=k) I (cornerTestTime M hMpos D c)
  let Y:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)):=physicalToeplitzMatrix (k:=k) J (cornerTestTime M hMpos D c)
  have hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0:=
    fun i j=>physicalCornerToeplitz_label_mem D hδ hδ1 α β c I hI hsI i j
  have hY:∀i j,(Y i j:PaperVN n k)∈paperLabelAlgebra n k 0:=
    fun i j=>physicalCornerToeplitz_label_mem D hδ hδ1 α β c J hJ hsJ i j
  let X':GroupVNType FreeRankTwo:=actualSubgroupVN e he (paperLabelledValue D X)
  let Y':GroupVNType FreeRankTwo:=actualSubgroupVN e he (paperLabelledValue D Y)
  let Z:=ballVN 2 N X'
  let z:=paperAmbientCoeff (n:=n) D δ α β
  let r:=fun g:PaperGroup n k=>(paperWordDegree g:ℤ)-c
  let s:=paperWordCodingShift (n:=n) hk L c N
  let w:=fun g=>(k:ℝ)*‖z g‖^2
  have hTrace: (groupVNComplexTrace.complexTrace (star Y'*Z)).im=
      toeplitzScalarWeightedPair k r s w I J:=
    actual_labelled_Toeplitz_pair D hk e he N X Y hX hY z r s I J
      (fun g hg=>paperAmbientCoeff_off_middle D hδ hδ1 α β hg)
      (fun i j g=>physicalCornerToeplitz_coeff D hδ hδ1 α β c I hI hsI i j g)
      (fun i j g=>physicalCornerToeplitz_coeff D hδ hδ1 α β c J hJ hsJ i j g)
      (actual_paper_word_selector D hδ hδ1 α β hk L c N hSel)
  have hMass:HasSum w 1:=by
    have H:=paperCornerTrace_fourier_mass D (paperWaveProduct (n:=n) D δ α β 0)
    rw [paperWaveProduct_trace_sq D hδ hδ1 α β 0] at H
    exact H
  have hPair:κ/(25*(2*Real.pi)^2)*h≤
        (groupVNComplexTrace.complexTrace (star Y'*Z)).im:=by
    rw [hTrace]
    exact actual_toeplitz_coefficient_pairing hk hMpos r s w (fun _=>by unfold w;positivity)
      hMass.summable hMass.tsum_eq hh hh1 (cornerTest_parameters hM).2.2.1
      hη.le (by norm_num [η]) hκ (by linarith)
      (actual_paper_fourier_bad_mass D hδ hδ1 α β hk hMpos L c N η hBad')
  let τ:=groupVNComplexTrace (Γ:=FreeRankTwo)
  let τM:=matrixTracialState (paperCornerTrace n D) hk
  obtain ⟨HX,HY⟩:=HB M k hM D hk (cornerTest_parameters hM).2.1 c
  have HX':freeTracialNorm τ.realTrace X' p≤4*(h^(1/p)*B):=by
    unfold X'
    rw [actualSubgroupVN_Lp e he _ hp₀]
    exact ((actual_paper_label_map D X hX).2.1 p hp₁.le).trans (mul_le_mul_of_nonneg_left HX (by norm_num))
  have HY':freeTracialNorm τ.realTrace Y' q≤4*(h^(1/q)*(B*(M:ℝ)^(1/p-1/2))):=by
    unfold Y'
    rw [actualSubgroupVN_Lp e he _ hq₀]
    exact ((actual_paper_label_map D Y hY).2.1 q hq.le).trans (mul_le_mul_of_nonneg_left HY (by norm_num))
  have HZ:freeTracialNorm τ.realTrace Z p≤C*(4*(h^(1/p)*B)):=by
    have H:=hC.2 (X':GroupOp FreeRankTwo) X'.property
    change groupTracialLp p (Z:GroupOp FreeRankTwo)≤C*groupTracialLp p (X':GroupOp FreeRankTwo) at H
    rw [ordinaryGroupLp_eq_tracialNorm _ hp₀,ordinaryGroupLp_eq_tracialNorm _ hp₀] at H
    exact H.trans (mul_le_mul_of_nonneg_left HX' hC.1)
  have Hholder:=actual_tracial_Holder τ Y' Z hq hp₁ hpq
  have hOrd:=hPair.trans ((Complex.im_le_norm _).trans Hholder)
  have hE:=hOrd.trans (mul_le_mul HY' HZ
    (Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _) (by positivity))
  have hH:h^(1/q)*h^(1/p)=h:=by rw [←Real.rpow_add hh,hpq,Real.rpow_one]
  have heq:4*(h^(1/q)*(B*(M:ℝ)^(1/p-1/2)))*(C*(4*(h^(1/p)*B)))=
      h*(16*B^2*C*(M:ℝ)^(1/p-1/2)):=by
    calc
      _=(h^(1/q)*h^(1/p))*(16*B^2*C*(M:ℝ)^(1/p-1/2)):=by ring
      _=_:=by rw [hH]
  rw [heq,mul_comm _ h] at hE
  have hE':κ/(25*(2*Real.pi)^2)≤16*B^2*C*(M:ℝ)^(1/p-1/2):=
    le_of_mul_le_mul_left hE hh
  have hMp:0<(M:ℝ):=by exact_mod_cast hMpos
  have hPow:(M:ℝ)^(1/p-1/2)*(M:ℝ)^(1/2-1/p)=1:=by
    rw [←Real.rpow_add hMp,show 1/p-1/2+(1/2-1/p)=0 by ring,Real.rpow_zero]
  have hFin:=mul_le_mul_of_nonneg_right hE' (Real.rpow_nonneg hMp.le (1/2-1/p))
  rw [mul_assoc, hPow,mul_one] at hFin
  unfold a
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity:0<16*B^2)).mpr (by linarith)
end PaperGenerator
end R587
