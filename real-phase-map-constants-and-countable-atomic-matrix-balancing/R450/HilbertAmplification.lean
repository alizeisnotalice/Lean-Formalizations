module

public import R450.CountableWeights
public import R450.AtomicSeries

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K E:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]
  [NormedAddCommGroup E][InnerProductSpace 𝕜 E][CompleteSpace E]
variable {l k:ℕ}

abbrev HTuple (l:ℕ)(E:Type*)[NormedAddCommGroup E]:=PiLp 2 (fun _:Fin l=>E)

/-- Genuine matrix action on a finite Hilbert tuple. -/
def ampVector (T:H→L[𝕜]K)(W:Matrix (Fin l) (Fin l) 𝕜)(X:HTuple l H):HTuple l K:=
  WithLp.toLp 2 (fun a=>∑b,W a b•T (X b))

def tupleMap (T:H→L[𝕜]K)(X:HTuple l H):HTuple l K:=
  WithLp.toLp 2 (fun a=>T (X a))

def scalarAction (W:Matrix (Fin l) (Fin l) 𝕜)(X:HTuple l E):HTuple l E:=
  WithLp.toLp 2 (fun a=>∑b,W a b•X b)

lemma ampVector_add (T:H→L[𝕜]K)(W:Matrix (Fin l) (Fin l) 𝕜)(X Y:HTuple l H):
    ampVector T W (X+Y)=ampVector T W X+ampVector T W Y:=by
  ext i
  simp [ampVector,smul_add,Finset.sum_add_distrib]

lemma ampVector_smul (T:H→L[𝕜]K)(W:Matrix (Fin l) (Fin l) 𝕜)(a:𝕜)(X:HTuple l H):
    ampVector T W (a•X)=a•ampVector T W X:=by
  ext i
  simp only [ampVector,WithLp.ofLp_toLp,PiLp.smul_apply,map_smul,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

lemma ampVector_smul_matrix (T:H→L[𝕜]K)(W:Matrix (Fin l) (Fin l) 𝕜)(a:𝕜)(X:HTuple l H):
    ampVector T (a•W) X=a•ampVector T W X:=by
  ext i
  simp [ampVector,smul_smul,Finset.smul_sum]

lemma ampVector_zero_matrix (T:H→L[𝕜]K)(X:HTuple l H):
    ampVector T 0 X=0:=by ext i;simp [ampVector]

lemma ampVector_factor_pair (L:EuclideanSpace 𝕜 (Fin k)→L[𝕜]H)
    (R:EuclideanSpace 𝕜 (Fin k)→L[𝕜]K)
    (W:Matrix (Fin l) (Fin l) 𝕜)(X:HTuple l H)(Y:HTuple l K):
    inner 𝕜 Y (ampVector (R ∘L L.adjoint) W X)=
      inner 𝕜 (tupleMap R.adjoint Y) (scalarAction W (tupleMap L.adjoint X)):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change inner 𝕜 (Y a) (∑b,W a b•R (L.adjoint (X b)))=
    inner 𝕜 (R.adjoint (Y a)) (∑b,W a b•L.adjoint (X b))
  simp only [inner_sum,inner_smul_right,ContinuousLinearMap.adjoint_inner_left]

lemma scalarAction_slice (W:Matrix (Fin l) (Fin l) 𝕜)
    (X:HTuple l (EuclideanSpace 𝕜 (Fin k)))(a:Fin l)(j:Fin k):
    scalarAction W X a j=
      matCLM W (WithLp.toLp 2 (fun b=>X b j)) a:=by
  let proj:=PiLp.projₗ (𝕜:=𝕜) 2 (fun _:Fin k=>𝕜) j
  change proj (∑b,W a b•X b)=_
  rw [map_sum,matCLM_mulVec]
  simp [proj,Matrix.mulVec,dotProduct]

lemma scalarAction_contraction (W:Matrix (Fin l) (Fin l) 𝕜)(hW:‖W‖≤1)
    (X:HTuple l (EuclideanSpace 𝕜 (Fin k))):
    ‖scalarAction W X‖≤‖X‖:=by
  have h:‖scalarAction W X‖^2≤‖X‖^2:=by
    simp only [PiLp.norm_sq_eq_of_L2,scalarAction_slice]
    rw [Finset.sum_comm (f:=fun a j=>‖matCLM W (WithLp.toLp 2 (fun b=>X b j)) a‖^2),Finset.sum_comm (f:=fun a j=>‖X a j‖^2)]
    apply Finset.sum_le_sum
    intro j hj
    rw [←PiLp.norm_sq_eq_of_L2 (fun _:Fin l=>𝕜),←show ‖WithLp.toLp 2 (fun b=>X b j)‖^2=∑a,‖X a j‖^2 from PiLp.norm_sq_eq_of_L2 _ _]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((matCLM W).le_opNorm _).trans (by
      change ‖W‖*‖WithLp.toLp 2 (fun b=>X b j)‖≤_
      simpa using mul_le_mul_of_nonneg_right hW (norm_nonneg (WithLp.toLp 2 (fun b=>X b j))))
  nlinarith [norm_nonneg (scalarAction W X),norm_nonneg X]

variable {ks:ℕ→ℕ}

def weightedFactor (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (A:Internal 𝕜 ks)(i:ℕ):EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H:=
  U i ∘L matCLM (msqrt (A i))

lemma weightedFactor_adjoint (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (A:Internal 𝕜 ks)(i:ℕ)(x:H):
    (weightedFactor U A i).adjoint x=matCLM (msqrt (A i)) ((U i).adjoint x):=by
  rw [weightedFactor,ContinuousLinearMap.adjoint_comp,←matCLM_adjoint,msqrt_hermitian]
  rfl

lemma weightedFactor_preserve (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]K)
    {Z:WeightPair 𝕜 ks}(hZ:admissible Z)(i:ℕ):
    weightedFactor V Z.2 i ∘L (weightedFactor U Z.1 i).adjoint=atomOperator U V i:=by
  apply ContinuousLinearMap.ext
  intro x
  change weightedFactor V Z.2 i ((weightedFactor U Z.1 i).adjoint x)=_
  have hA:(Z.1 i).PosDef:=(hZ i).1.posDef_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨Z.2 i,(hZ i).2.2⟩)
  have hB:Z.2 i=(Z.1 i)⁻¹:=(Matrix.inv_eq_right_inv (hZ i).2.2).symm
  rw [weightedFactor_adjoint,weightedFactor,ContinuousLinearMap.comp_apply,←matCLM_comp,
    msqrt_inv_mul hA hB,matCLM_one]
  rfl

lemma tuple_weighted_bound
    (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)(A:Internal 𝕜 ks)
    {M:ℝ}(hA:∀F:Finset ℕ,∀x:H,∑i∈F,‖(weightedFactor U A i).adjoint x‖^2≤M*‖x‖^2)
    (F:Finset ℕ)(X:HTuple l H):
    ∑i∈F,‖tupleMap (weightedFactor U A i).adjoint X‖^2≤M*‖X‖^2:=by
  have he (i:ℕ):‖tupleMap (weightedFactor U A i).adjoint X‖^2=∑a,‖(weightedFactor U A i).adjoint (X a)‖^2:=
    PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [he]
  rw [Finset.sum_comm,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _=>hA F (X a)

theorem finite_weighted_amplification
    (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]K)
    {Z:WeightPair 𝕜 ks}(hZ:admissible Z){M:ℝ}(hM:0≤M)
    (hU:∀F:Finset ℕ,∀x:H,∑i∈F,‖(weightedFactor U Z.1 i).adjoint x‖^2≤M*‖x‖^2)
    (hV:∀F:Finset ℕ,∀y:K,∑i∈F,‖(weightedFactor V Z.2 i).adjoint y‖^2≤M*‖y‖^2)
    (W:ℕ→Matrix (Fin l) (Fin l) 𝕜)(hW:∀i,‖W i‖≤1)(F:Finset ℕ)(X:HTuple l H):
    ‖∑i∈F,ampVector (atomOperator U V i) (W i) X‖≤M*‖X‖:=by
  apply norm_le_unit_re_inner (𝕜:=𝕜) _ (mul_nonneg hM (norm_nonneg _))
  intro Y hY
  rw [inner_sum]
  let A:=fun i=>‖tupleMap (weightedFactor U Z.1 i).adjoint X‖
  let B:=fun i=>‖tupleMap (weightedFactor V Z.2 i).adjoint Y‖
  have hpair (i:ℕ):
      ‖inner 𝕜 Y (ampVector (atomOperator U V i) (W i) X)‖≤A i*B i:=by
    rw [←weightedFactor_preserve U V hZ i,ampVector_factor_pair]
    apply (norm_inner_le_norm (𝕜:=𝕜) _ _).trans
    exact (mul_le_mul_of_nonneg_left (scalarAction_contraction _ (hW i) _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have h1:∑i∈F,A i^2≤M*‖X‖^2:=tuple_weighted_bound U Z.1 hU F X
  have h2:∑i∈F,B i^2≤M*‖Y‖^2:=tuple_weighted_bound V Z.2 hV F Y
  calc
    _≤‖∑i∈F,inner 𝕜 Y (ampVector (atomOperator U V i) (W i) X)‖:=RCLike.re_le_norm _
    _≤∑i∈F,‖inner 𝕜 Y (ampVector (atomOperator U V i) (W i) X)‖:=norm_sum_le _ _
    _≤∑i∈F,A i*B i:=Finset.sum_le_sum fun i _=>hpair i
    _≤√(∑i∈F,A i^2)*√(∑i∈F,B i^2):=Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _≤√(M*‖X‖^2)*√(M*‖Y‖^2):=mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _=_:=by rw [hY,one_pow,mul_one,Real.sqrt_mul hM,Real.sqrt_sq (norm_nonneg _)];rw [mul_comm (√M) ‖X‖,mul_assoc,←pow_two,Real.sq_sqrt hM,mul_comm]

end
end R450
