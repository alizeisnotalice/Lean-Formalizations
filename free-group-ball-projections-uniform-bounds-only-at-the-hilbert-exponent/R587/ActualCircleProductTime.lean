module
public import R587.ActualConjugateFreeFactors
public import R587.ActualTimeSets
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped BigOperators CStarAlgebra ComplexOrder

def circlePaperH:ℝ:=1/100

def circlePaperDelta (M:ℕ):ℝ:=paperTimeDelta M circlePaperH

def circlePaperClass (M:ℕ)(hM:0<M)(i:ℕ):Fin M:=⟨i%M,Nat.mod_lt _ hM⟩

theorem circlePaperDelta_pos (M:ℕ)(hM:0<M):0<circlePaperDelta M:=
  paperTimeDelta_pos hM (by unfold circlePaperH;norm_num)

theorem circlePaperDelta_small (M:ℕ)(hM:0<M):circlePaperDelta M≤1/2:=by
  unfold circlePaperDelta paperTimeDelta circlePaperH
  apply (div_le_iff₀ (by exact_mod_cast hM:0<(M:ℝ))).mpr
  have hM':1≤(M:ℝ):=by exact_mod_cast hM
  linarith

def circlePaperFactor (M:ℕ)(hM:0<M)(t:ℝ)(i:ℕ):GroupVNType (FreeGroup TargetLetter):=
  actualCircleFactor (groupLeftUnitary (circleConjugate i)) (circlePaperDelta M)
    (t-paperTimeCenter M circlePaperH (circlePaperClass M hM i))
    (circlePaperDelta_pos M hM) (le_trans (circlePaperDelta_small M hM) (by norm_num))

def circlePaperProduct (M:ℕ)(hM:0<M)(t:ℝ):GroupVNType (FreeGroup TargetLetter):=
  freePrefixProduct (circlePaperFactor M hM t) (M^3)

def circlePaperVarianceSum (M:ℕ)(hM:0<M)(t:ℝ):ℝ:=
  ∑i∈Finset.range (M^3),freeVariance groupVNRealTrace (circlePaperFactor M hM t) i

theorem paperTimeCenter_bounds (M:ℕ)(hM:0<M){h:ℝ}(hh:0<h)(j:Fin M):
    3*h≤paperTimeCenter M h j ∧ paperTimeCenter M h j≤4*h:=by
  have ht:paperTimeCenter M h j∈paperTimeJ M h 0:=by
    refine mem_iUnion.mpr ⟨j,?_⟩
    simp [paperTimeJPiece]
  exact paperTimeJ_subset hM hh (by norm_num:0≤(1/2:ℝ)) ht

theorem circlePaperVariance_eq (M:ℕ)(hM:0<M)(t:ℝ)(i:ℕ):
    freeVariance groupVNRealTrace (circlePaperFactor M hM t) i=
      circleWaveVariance (circlePaperDelta M) (t-paperTimeCenter M circlePaperH (circlePaperClass M hM i))
        (circlePaperDelta_pos M hM) (le_trans (circlePaperDelta_small M hM) (by norm_num)):=
  actualCircleConjugateFactor_variance i _ _ _ _

theorem circlePaperVarianceSum_small (M:ℕ)(hM:0<M){t:ℝ}(ht:t∈paperTimeI circlePaperH):
    circlePaperVarianceSum M hM t≤256*circlePaperH:=by
  have hh:0<circlePaperH:=by unfold circlePaperH;norm_num
  have hhh:circlePaperH≤1/100:=le_rfl
  have hEach:∀i∈Finset.range (M^3),freeVariance groupVNRealTrace (circlePaperFactor M hM t) i≤
      256*circlePaperDelta M^3/circlePaperH^2:=by
    intro i hi
    rw [circlePaperVariance_eq]
    have hT:=paperTimeCenter_bounds M hM hh (circlePaperClass M hM i)
    have ht':0≤t∧t≤circlePaperH:=ht
    have hs₀:t-paperTimeCenter M circlePaperH (circlePaperClass M hM i)≤0:=by linarith [ht'.2,hT.1]
    apply circleWaveVariance_small (circlePaperDelta_pos M hM) (circlePaperDelta_small M hM) hh hhh
    · rw [abs_of_nonpos hs₀];linarith [ht'.2,hT.1]
    · rw [abs_of_nonpos hs₀];linarith [ht'.1,hT.2]
  unfold circlePaperVarianceSum
  refine (Finset.sum_le_sum hEach).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold circlePaperDelta paperTimeDelta
  push_cast
  field_simp [hh.ne',show (M:ℝ)≠0 by exact_mod_cast hM.ne']
  <;> ring

theorem circlePaperCopies_injective (M:ℕ)(hM:0<M)(j:Fin M):
    Function.Injective (fun a:ℕ=>j.val+M*a):=by
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hab)

theorem circlePaperCopies_mem (M:ℕ)(hM:0<M)(j:Fin M){a:ℕ}(ha:a<M^2):
    j.val+M*a<M^3:=by
  calc
    j.val+M*a<M+M*a:=Nat.add_lt_add_right j.isLt _
    _=M*(a+1):=by ring
    _≤M*M^2:=Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr ha)
    _=M^3:=by ring

theorem circlePaperCopies_class (M:ℕ)(hM:0<M)(j:Fin M)(a:ℕ):
    circlePaperClass M hM (j.val+M*a)=j:=by
  apply Fin.ext
  simp [circlePaperClass,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]

theorem circlePaperVarianceSum_large (M:ℕ)(hM:0<M){κ t:ℝ}
    (hκ:0<κ)(hκ1:κ≤1/64)(ht:t∈paperTimeJ M circlePaperH κ):
    (κ*circlePaperH/(2*Real.pi))*(M:ℝ)≤circlePaperVarianceSum M hM t:=by
  obtain ⟨j,hj⟩:=mem_iUnion.mp ht
  let S:Finset ℕ:=(Finset.range (M^2)).image (fun a=>j.val+M*a)
  have hS:S⊆Finset.range (M^3):=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (circlePaperCopies_mem M hM j (Finset.mem_range.mp ha))
  have hCard:S.card=M^2:=by
    unfold S
    rw [Finset.card_image_of_injective _ (circlePaperCopies_injective M hM j),Finset.card_range]
  have hEach:∀i∈S,κ*circlePaperDelta M/(2*Real.pi)≤freeVariance groupVNRealTrace (circlePaperFactor M hM t) i:=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    rw [circlePaperVariance_eq,circlePaperCopies_class]
    apply circleWaveVariance_large (circlePaperDelta_pos M hM) (circlePaperDelta_small M hM) hκ hκ1
    change paperTimeCenter M circlePaperH j-κ*circlePaperDelta M≤t ∧
      t≤paperTimeCenter M circlePaperH j+κ*circlePaperDelta M at hj
    exact abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have H:=Finset.sum_le_sum hEach
  rw [Finset.sum_const,hCard,nsmul_eq_mul] at H
  have he:((M^2:ℕ):ℝ)*(κ*circlePaperDelta M/(2*Real.pi))=(κ*circlePaperH/(2*Real.pi))*(M:ℝ):=by
    unfold circlePaperDelta paperTimeDelta
    push_cast
    field_simp [Real.pi_ne_zero,show (M:ℝ)≠0 by exact_mod_cast hM.ne']
    <;> ring
  rw [he] at H
  unfold circlePaperVarianceSum
  exact H.trans (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi hn=>freeVariance_nonneg _ _ _))

end R587
