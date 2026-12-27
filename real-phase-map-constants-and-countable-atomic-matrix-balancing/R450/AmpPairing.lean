module

public import R450.MatrixNorms
public import R450.TraceNorm

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m l p:Type*}[Fintype n][Fintype m][Fintype l][Fintype p]
variable [DecidableEq n][DecidableEq m][DecidableEq l][DecidableEq p]

def flattenMatrix (X:Matrix n l 𝕜):EuclideanSpace 𝕜 (l×n):=
  WithLp.toLp 2 (fun q=>X q.2 q.1)

def unflattenMatrix (x:EuclideanSpace 𝕜 (l×n)):Matrix n l 𝕜 :=
  fun i a=>x (a,i)

@[simp] lemma flatten_unflatten (x:EuclideanSpace 𝕜 (l×n)):
    flattenMatrix (unflattenMatrix x)=x := by
  ext ⟨a,i⟩
  rfl

lemma flattenMatrix_norm_sq (X:Matrix n l 𝕜):
    ‖flattenMatrix X‖^2=frobSq X:=by
  rw [PiLp.norm_sq_eq_of_L2,frobSq_eq_norm_sq]
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ←Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp [flattenMatrix,Fintype.sum_prod_type,Real.rpow_natCast]
  rw [Finset.sum_comm]

lemma unit_flatten_density (X:Matrix n l 𝕜)(h:‖flattenMatrix X‖=1):Density (X*Xᴴ):=by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose X,?_⟩
  have he:=flattenMatrix_norm_sq X
  rw [h,one_pow] at he
  have hreal:rtrace (X*Xᴴ)=1:=by
    rw [rtrace_mul_comm]
    exact he.symm
  have hH: (X*Xᴴ).IsHermitian:= (Matrix.posSemidef_self_mul_conjTranspose X).1
  apply RCLike.ext
  · simpa [rtrace] using hreal
  · have ht:=congrArg Matrix.trace hH.eq
    rw [Matrix.trace_conjTranspose,RCLike.star_def] at ht
    have hi:=congrArg RCLike.im ht
    simp at hi
    simp only [RCLike.one_im]

    linarith

def starVector (x:EuclideanSpace 𝕜 n):EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 (fun i=>star (x i))

lemma norm_starVector (x:EuclideanSpace 𝕜 n):‖starVector x‖=‖x‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp [starVector]

lemma starVector_involution (x:EuclideanSpace 𝕜 n):starVector (starVector x)=x:=by
  ext i
  simp [starVector]

lemma matCLM_star (A:Matrix m n 𝕜)(x:EuclideanSpace 𝕜 n):
    matCLM (A.map star) x=starVector (matCLM A (starVector x)) := by
  ext i
  simp [matCLM_mulVec,starVector,Matrix.mulVec, dotProduct,star_sum,star_mul, mul_comm]

lemma norm_matrix_star (A:Matrix m n 𝕜):‖A.map star‖=‖A‖:=by
  have upper (B:Matrix m n 𝕜):‖B.map star‖≤‖B‖:=by
    change ‖matCLM (B.map star)‖≤‖matCLM B‖
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [matCLM_star,norm_starVector,←norm_starVector x]
    exact (matCLM B).le_opNorm _
  apply le_antisymm (upper A)
  simpa [Matrix.map_map,Function.comp_def] using upper (A.map star)

lemma traceNorm_dual_abs_bound (B W:Matrix m n 𝕜)(hW:‖W‖≤1):
    ‖Matrix.trace (Wᴴ*B)‖≤traceNorm B:=by
  obtain ⟨a,ha,he⟩:=unit_phase_alignment (Matrix.trace (Wᴴ*B))
  have hNorm:‖star a • W‖≤1:=by simpa [norm_smul,ha] using hW
  have hbd:=traceNorm_dual_bound B (star a • W) hNorm
  have hEq:(star a • W)ᴴ*B=a • (Wᴴ*B):=by
    rw [Matrix.conjTranspose_smul,star_star,Matrix.smul_mul]
  rw [hEq,rtrace,Matrix.trace_smul,smul_eq_mul,he,RCLike.ofReal_re] at hbd
  exact hbd

/-- The actual Hilbert space pairing of a Kronecker product. -/
lemma kronecker_pairing (W:Matrix l l 𝕜)(T:Matrix m n 𝕜)
    (X:Matrix n l 𝕜)(Y:Matrix m l 𝕜):
    inner 𝕜 (flattenMatrix Y) (matCLM (W⊗ₖT) (flattenMatrix X))
      =Matrix.trace ((W.map star)ᴴ*(Yᴴ*T*X)):=by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct,matCLM_mulVec]
  simp only [flattenMatrix,WithLp.ofLp_toLp,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.map_apply,star_star,Pi.star_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ a,∑ i,∑ b,∑ j,W a b*T i j*X j b*star (Y i a))
      =∑ a,∑ b,∑ j,∑ i,W a b*T i j*X j b*star (Y i a):=by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b hb
        exact Finset.sum_comm
    _=∑ b,∑ a,∑ j,∑ i,W a b*(star (Y i a)*T i j*X j b):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        ring

lemma traceNorm_density_pair (T:Matrix m n 𝕜)(X:Matrix n l 𝕜)(Y:Matrix m l 𝕜):
    traceNorm (Yᴴ*T*X)=traceNorm (msqrt (Y*Yᴴ)*T*msqrt (X*Xᴴ)) := by
  let S:=msqrt (X*Xᴴ)
  let R:=msqrt (Y*Yᴴ)
  have hS:Sᴴ=S:=msqrt_hermitian _
  have hR:Rᴴ=R:=msqrt_hermitian _
  have hs:S*S=X*Xᴴ:=msqrt_sq (Matrix.posSemidef_self_mul_conjTranspose X)
  have hr:R*R=Y*Yᴴ:=msqrt_sq (Matrix.posSemidef_self_mul_conjTranspose Y)
  calc
    traceNorm (Yᴴ*T*X)=traceNorm (Yᴴ*T*S):=by
      apply traceNorm_eq_of_leftGram
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hS]
      calc
        Yᴴ*T*X*(Xᴴ*(Tᴴ*Y))=Yᴴ*T*(X*Xᴴ)*Tᴴ*Y:=by simp only [Matrix.mul_assoc]
        _=Yᴴ*T*(S*S)*Tᴴ*Y:=by rw [hs]
        _=Yᴴ*T*S*(S*(Tᴴ*Y)):=by simp only [Matrix.mul_assoc]
    _=traceNorm (R*T*S):=by
      apply traceNorm_eq_of_gram
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hS,hR]
      calc
        S*(Tᴴ*Y)*(Yᴴ*T*S)=S*Tᴴ*(Y*Yᴴ)*T*S:=by simp only [Matrix.mul_assoc]
        _=S*Tᴴ*(R*R)*T*S:=by rw [hr]
        _=S*(Tᴴ*R)*(R*T*S):=by simp only [Matrix.mul_assoc]

end
end R450
