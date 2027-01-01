module
public import R587.ActualCircleBallNorms
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder ENNReal

def circleTestI (M:ℕ)(hM:0<M)(k:ℕ):CStarMatrix (Fin k) (Fin k) PaperVN:=
  physicalToeplitzMatrix (paperTimeI circlePaperH) (circlePaperZ M hM)
def circleTestJ (M:ℕ)(hM:0<M)(k:ℕ)(κ:ℝ):CStarMatrix (Fin k) (Fin k) PaperVN:=
  physicalToeplitzMatrix (paperTimeJ M circlePaperH κ) (circlePaperZ M hM)

theorem actual_circle_CB_pair (M:ℕ)(hM:0<M){N k:ℕ}(hk:0<k)(hN:k≤N){κ η:ℝ}
    (hκ:0<κ)(hκ1:κ≤1/64)(hη:0≤η)(hη1:η≤1/1000)(hkh:1600≤(k:ℝ)*circlePaperH)
    (hMass:12*((M^3:ℕ):ℝ)≤η*k):
    κ/(25*(2*Real.pi)^2)*circlePaperH≤
      ((matrixTracialState groupVNComplexTrace hk).complexTrace
        (star (circleTestJ M hM k κ)*
          circleUnmarkMatrix N (ballMatrix 2 N (circleMarkMatrix N (circleTestI M hM k))))).im:=by
  obtain ⟨hI,hnI,hsI⟩:=circlePaperI_time M hM
  obtain ⟨hJ,hnJ,hsJ⟩:=circlePaperJ_time M hM hκ (by linarith)
  let X:=circleUnmarkMatrix N (ballMatrix 2 N (circleMarkMatrix N (circleTestI M hM k)))
  let Y:=circleTestJ M hM k κ
  have hPair:=actual_toeplitz_amplified_trace_pair (ampEntries X) (ampEntries Y)
     (circlePaperWordCoeff M hM) (fun g:PaperGroup=>(FreeGroup.norm g:ℤ)) (fun _=>0)
     (paperTimeI circlePaperH) (paperTimeJ M circlePaperH κ)
     hI.measure_lt_top hJ.measure_lt_top (circlePaperWordCoeff_mass M hM).summable
     (fun i j g=>by simpa only [X,circleTestI,ampEntries,add_zero,groupVNCoeffCLM_apply] using
       circleMarkedBall_Z M hM hk hN _ hI hnI hsI i j g)
     (fun i j g=>by simpa only [Y,circleTestJ,ampEntries,groupVNCoeffCLM_apply] using
       physicalToeplitzZ_coeff M hM hk _ hJ hnJ hsJ i j g)
  have hTrace: (matrixTracialState groupVNComplexTrace hk).complexTrace (star Y*X)=
      ampVectorTrace (star (ampBlock (ampEntries Y))*ampBlock (ampEntries X)):=by
    rw [←show ampTraceHom Y=ampBlock (ampEntries Y) from rfl,
      ←show ampTraceHom X=ampBlock (ampEntries X) from rfl,←map_star,←map_mul,ampTraceHom_trace]
    rfl
  change _≤((matrixTracialState groupVNComplexTrace hk).complexTrace (star Y*X)).im
  rw [hTrace,hPair]
  exact actual_toeplitz_coefficient_pairing hk hM _ _ _ (fun _=>sq_nonneg _)
    (circlePaperWordCoeff_mass M hM).summable (circlePaperWordCoeff_mass M hM).tsum_eq
    (by unfold circlePaperH;norm_num) (by unfold circlePaperH;norm_num) hkh hη hη1 hκ
    (by linarith) (circlePaperWordCoeff_bad M hM hk hη hMass)

theorem actual_circle_CB_test_lower {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c ∧ ∀M:ℕ,0<M→∀N:ℕ,200000*M^3≤N→
      ∀C∈ballAmplifiedBounds 2 N p,c*(M:ℝ)^(1/2-1/p)≤C:=by
  let κ:ℝ:=1/64
  let η:ℝ:=1/1000
  let h:=circlePaperH
  let q:=p/(p-1)
  have hp₀:0<p:=by linarith
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:1/q+1/p=1:=by dsimp [q];field_simp;ring
  obtain ⟨B,hB,HB⟩:=actual_circle_Toeplitz_test_norms hp hp4 (κ:=κ) (by norm_num [κ]) (by norm_num [κ])
  let c:=κ/(25*(2*Real.pi)^2)*h/(B^2)
  have hc:0<c:=by unfold c κ h circlePaperH;positivity
  refine ⟨c,hc,?_⟩
  intro M hM N hN C hC
  let k:=200000*M^3
  have hk:0<k:=by dsimp [k];positivity
  have hMk:1600≤(k:ℝ)*circlePaperH:=by
    have hM1:1≤((M^3:ℕ):ℝ):=by exact_mod_cast (show 1≤M^3 from Nat.succ_le_of_lt (pow_pos hM _))
    dsimp [k,circlePaperH]
    push_cast at hM1 ⊢
    linarith
  have hMass:12*((M^3:ℕ):ℝ)≤η*k:=by
    dsimp [k,η]
    push_cast
    nlinarith [show (0:ℝ)≤(M:ℝ)^3 by positivity]
  let X:=circleTestI M hM k
  let Y:=circleTestJ M hM k κ
  let Z:=circleUnmarkMatrix N (ballMatrix 2 N (circleMarkMatrix N X))
  let τ:=matrixTracialState (groupVNComplexTrace (Γ:=PaperGroup)) hk
  have Hpair:=actual_circle_CB_pair M hM hk hN (κ:=κ) (η:=η)
    (by norm_num [κ]) (by norm_num [κ]) (by norm_num [η]) (by norm_num [η]) hMk hMass
  have hXY:=HB M hM k hk
  have HX:freeTracialNorm τ.realTrace X p≤B:=hXY.1
  have HY:freeTracialNorm τ.realTrace Y q≤B*(M:ℝ)^(1/p-1/2):=hXY.2
  have HZ:freeTracialNorm τ.realTrace Z p≤C*B:=by
    have hBound:=hC.2 k hk (ampEntries (circleMarkMatrix N X)) (fun i j=>(circleMarkMatrix N X i j).property)
    rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ hp₀,ampTraceHom_Lp hk _ hp₀,
      circleMarkMatrix_norm hk N X hp₀] at hBound
    change freeTracialNorm τ.realTrace (ballMatrix 2 N (circleMarkMatrix N X)) p≤C*freeTracialNorm τ.realTrace X p at hBound
    unfold Z
    rw [circleUnmarkMatrix_norm hk N _ hp₀]
    exact hBound.trans (mul_le_mul_of_nonneg_left HX hC.1)
  have Hholder:=actual_tracial_Holder τ Y Z hq (by linarith:1<p) hpq
  have hOrd:κ/(25*(2*Real.pi)^2)*h≤freeTracialNorm τ.realTrace Y q*freeTracialNorm τ.realTrace Z p:=
    Hpair.trans ((Complex.im_le_norm _).trans Hholder)
  have he:κ/(25*(2*Real.pi)^2)*h≤B*(M:ℝ)^(1/p-1/2)*(C*B):=hOrd.trans
    (mul_le_mul HY HZ (Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _) (by positivity))
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hPow:(M:ℝ)^(1/p-1/2)*(M:ℝ)^(1/2-1/p)=1:=by
    rw [←Real.rpow_add hM',show 1/p-1/2+(1/2-1/p)=0 by ring,Real.rpow_zero]
  have H:=mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hM'.le (1/2-1/p))
  have hR:B*(M:ℝ)^(1/p-1/2)*(C*B)*(M:ℝ)^(1/2-1/p)=C*B^2:=by
    calc
      _=C*B^2*((M:ℝ)^(1/p-1/2)*(M:ℝ)^(1/2-1/p)):=by ring
      _=_:=by rw [hPow,mul_one]
  rw [hR] at H
  unfold c
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (sq_pos_of_pos hB)).mpr H

end R587
