module

public import R450.WeightBalance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n:Type*} [Fintype n] [DecidableEq n]

local instance realMatrixNormedAlgebra : NormedAlgebra ℝ (Matrix n n 𝕜) where
  toAlgebra:=inferInstance
  norm_smul_le t A:=by
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),norm_smul,RCLike.norm_ofReal,Real.norm_eq_abs]

open scoped Matrix.Norms.Frobenius in
lemma frobSq_eq_zero {A:Matrix n n 𝕜} (h:frobSq A=0):A=0 := by
  have hh:=frobSq_eq_norm_sq A
  rw [h] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg A])

/-- A path staying positive definite near zero, through congruence by
1+tD. Its derivative gives arbitrary self-adjoint directions when A>0. -/
def congrPath (A D:Matrix n n 𝕜) (t:ℝ):Matrix n n 𝕜 :=
  (1+t • D)*A*(1+t • D)ᴴ

lemma congrPath_zero (A D:Matrix n n 𝕜):congrPath A D 0=A := by
  simp [congrPath]

lemma congrPath_eq (A D:Matrix n n 𝕜) (t:ℝ):
    congrPath A D t=(1+t • D)*A*(1+t • Dᴴ) := by
  unfold congrPath
  simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_add]

lemma congrPath_hasDerivAt (A D:Matrix n n 𝕜):
    HasDerivAt (congrPath A D) (D*A+A*Dᴴ) 0 := by
  have h0:HasDerivAt (fun t:ℝ=>(1:Matrix n n 𝕜)+t • D) D 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const D).const_add (1:Matrix n n 𝕜)
  have h1:HasDerivAt (fun t:ℝ=>(1:Matrix n n 𝕜)+t • Dᴴ) Dᴴ 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const Dᴴ).const_add (1:Matrix n n 𝕜)
  have h:HasDerivAt (fun t:ℝ=>((1:Matrix n n 𝕜)+t • D)*A*(1+t • Dᴴ))
      (D*A+A*Dᴴ) 0:=by
    have hh:=(h0.mul_const A).mul h1
    have he:((fun y:ℝ=>(1+y • D)*A) * fun t:ℝ=>1+t • Dᴴ) =
        (fun t:ℝ=>(1+t • D)*A*(1+t • Dᴴ)):=by funext t;rfl
    rw [he] at hh
    simpa [Matrix.one_mul,Matrix.mul_one] using hh
  rw [show congrPath A D=(fun t=>(1+t • D)*A*(1+t • Dᴴ)) from funext (congrPath_eq A D)]
  exact h

lemma congrPath_eventually_posDef {A:Matrix n n 𝕜}(hA:A.PosDef)(D:Matrix n n 𝕜):
    ∀ᶠ t:ℝ in 𝓝 0,(congrPath A D t).PosDef := by
  let S:ℝ→Matrix n n 𝕜:=fun t=>1+t • D
  have hS:Continuous S:=by unfold S;fun_prop
  have hz:S 0=1:=by simp [S]
  have ht:Tendsto S (𝓝 0) (𝓝 1):=hz ▸ hS.continuousAt
  have hU:∀ᶠ t in 𝓝 (0:ℝ),IsUnit (S t):=ht.eventually (Units.isOpen.mem_nhds (show IsUnit (1:Matrix n n 𝕜) from isUnit_one))
  filter_upwards [hU] with t ht
  exact (ht.posDef_star_right_conjugate_iff).mpr hA

/-- The inverse derivative is that of the actual matrix nonsingular inverse,
identified with the Banach ring inverse on all inputs. -/
lemma matrixInverse_hasDerivAt {f:ℝ→Matrix n n 𝕜}{v:Matrix n n 𝕜}{t:ℝ}
    (hf:HasDerivAt f v t) (hU:IsUnit (f t)):
    HasDerivAt (fun s=>(f s)⁻¹) (-((f t)⁻¹*v*(f t)⁻¹)) t := by
  obtain ⟨u,hu⟩:=hU
  have h:=hasFDerivAt_ringInverse (𝕜:=ℝ) u
  have hdu: (↑u⁻¹:Matrix n n 𝕜)=(f t)⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_left_inv
    rw [←hu]
    exact u.inv_mul
  have h' : HasDerivAt (Ring.inverse ∘ f) ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜) (↑u⁻¹) (↑u⁻¹)) v) t :=
    h.comp_hasDerivAt_of_eq t hf hu
  rw [show Ring.inverse ∘ f = (fun s=>(f s)⁻¹) from funext (fun s=>(Matrix.nonsing_inv_eq_ringInverse (f s)).symm)] at h'
  simpa only [neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,hdu] using h'

lemma congrPath_continuousAt (A D:Matrix n n 𝕜):ContinuousAt (congrPath A D) 0 :=
  (congrPath_hasDerivAt A D).continuousAt

lemma congrPath_inv_continuousAt {A:Matrix n n 𝕜} (hA:A.PosDef) (D:Matrix n n 𝕜):
    ContinuousAt (fun t=>(congrPath A D t)⁻¹) 0 :=
  (matrixInverse_hasDerivAt (congrPath_hasDerivAt A D) (by rw [congrPath_zero];exact hA.isUnit)).continuousAt

def traceCLM : Matrix n n 𝕜→L[ℝ]ℝ where
  toLinearMap:={
    toFun:=rtrace
    map_add':=rtrace_add
    map_smul':=fun t A=>rtrace_smul t A}
  cont:=by unfold rtrace;fun_prop

lemma congrPath_trace_objective_hasDerivAt (A D X Y:Matrix n n 𝕜) (hA:A.PosDef) :
    HasDerivAt (fun t=>rtrace (congrPath A D t*X)+rtrace ((congrPath A D t)⁻¹*Y))
      (rtrace ((D*A+A*Dᴴ)*X) + rtrace ((-(A⁻¹*(D*A+A*Dᴴ)*A⁻¹))*Y)) 0 := by
  have h1:=congrPath_hasDerivAt A D
  have h2:=matrixInverse_hasDerivAt h1 (by rw [congrPath_zero];exact hA.isUnit)
  rw [congrPath_zero] at h2
  exact ((traceCLM (𝕜:=𝕜) (n:=n)).hasFDerivAt.comp_hasDerivAt 0 (h1.mul_const X)).add
    ((traceCLM (𝕜:=𝕜) (n:=n)).hasFDerivAt.comp_hasDerivAt 0 (h2.mul_const Y))

/-- Stationarity along actual congruence paths forces the matrix equation
X = A⁻¹ Y A⁻¹, including singular density compressions. -/
theorem congrPath_stationary (A X Y:Matrix n n 𝕜) (hA:A.PosDef)
    (hX:X.PosSemidef)(hY:Y.PosSemidef)
    (hmin:∀D:Matrix n n 𝕜,IsLocalMin
      (fun t=>rtrace (congrPath A D t*X)+rtrace ((congrPath A D t)⁻¹*Y)) 0):
    Y=A*X*A := by
  let B:=A⁻¹
  have hB:B.PosDef:=Matrix.posDef_inv_iff.mpr hA
  have hAB:A*B=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hBA:B*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  let G:=X-B*Y*B
  have hG:Gᴴ=G:=by
    unfold G
    simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hX.isHermitian.eq,hB.isHermitian.eq,hY.isHermitian.eq,mul_assoc]
  let D:Matrix n n 𝕜:=(1/2:ℝ) • (G*B)
  have hDA:D*A+A*Dᴴ=G:=by
    unfold D
    rw [Matrix.smul_mul,Matrix.mul_assoc,hBA,mul_one,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,hB.isHermitian.eq,hG,Matrix.mul_smul,←mul_assoc,hAB,one_mul]
    rw [←add_smul,star_trivial,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have h:= (hmin D).hasDerivAt_eq_zero (congrPath_trace_objective_hasDerivAt A D X Y hA)
  rw [hDA] at h
  change rtrace (G*X)+rtrace (-(B*G*B)*Y)=0 at h
  have he:rtrace (-(B*G*B)*Y) = -rtrace (G*(B*Y*B)) := by
    rw [neg_mul,show rtrace (-(B*G*B*Y)) = -rtrace (B*G*B*Y) by simp [rtrace]]
    congr 1
    rw [show B*G*B*Y=B*(G*B*Y) by noncomm_ring,rtrace_mul_comm]
    congr 1
    noncomm_ring
  rw [he] at h
  have h0:rtrace (Gᴴ*G)=0:=by rw [hG];change rtrace (G*(X-B*Y*B))=0;rw [mul_sub,rtrace_sub];linarith
  have hn:frobSq G=0:=h0
  have hf: G=0 := frobSq_eq_zero hn
  have hx:X=B*Y*B:=sub_eq_zero.mp hf
  calc
    Y=(A*B)*Y*(B*A):=by rw [hAB,hBA,one_mul,mul_one]
    _=A*(B*Y*B)*A:=by noncomm_ring
    _=A*X*A:=by rw [hx]

end
end R450
