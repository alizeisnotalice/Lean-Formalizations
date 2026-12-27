module

public import R450.CompactQuadrature

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {m n p:Type*}[Fintype m][Fintype n][Fintype p][DecidableEq m][DecidableEq n][DecidableEq p]

lemma traceNorm_one:traceNorm (1:Matrix n n 𝕜)=Fintype.card n:=by
  have h:msqrt (1:Matrix n n 𝕜)=1:=msqrt_unique Matrix.PosSemidef.one (one_mul 1)
  simp [traceNorm,h,rtrace]

lemma traceNorm_nonneg_smul (B:Matrix m n 𝕜){t:ℝ}(ht:0≤t):
    traceNorm (t•B)=t*traceNorm B:=by
  obtain ⟨W,hW,hEq⟩:=traceNorm_dual_attained B
  obtain ⟨V,hV,hEq'⟩:=traceNorm_dual_attained (t•B)
  have h1:=traceNorm_dual_bound (t•B) W hW
  have h2:=traceNorm_dual_bound B V hV
  have h3:rtrace (Wᴴ*(t•B))=t*traceNorm B:=by
    rw [Matrix.mul_smul,rtrace_smul,hEq]
    rfl
  have h4:rtrace (Vᴴ*(t•B))=t*rtrace (Vᴴ*B):=by rw [Matrix.mul_smul,rtrace_smul]
  rw [h3] at h1
  have h5:rtrace (Vᴴ*(t•B))=traceNorm (t•B):=by rw [hEq'];rfl
  rw [h4] at h5
  exact le_antisymm (h5.symm.trans_le (mul_le_mul_of_nonneg_left h2 ht)) h1

lemma traceNorm_left_coisometry_adjoint (A:Matrix p m 𝕜)(B:Matrix p n 𝕜)
    (hA:A*Aᴴ=1):traceNorm (Aᴴ*B)=traceNorm B:=by
  apply traceNorm_eq_of_gram
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    Bᴴ*A*(Aᴴ*B)=Bᴴ*(A*Aᴴ)*B:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hA,Matrix.mul_one]

lemma traceNorm_left_unitary (U:unitary (Matrix m m 𝕜))(B:Matrix m n 𝕜):
    traceNorm (U.val*B)=traceNorm B:=by
  apply traceNorm_eq_of_gram
  simp only [Matrix.conjTranspose_mul]
  calc
    Bᴴ*U.valᴴ*(U.val*B)=Bᴴ*(U.valᴴ*U.val)*B:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [show U.valᴴ*U.val=1 from Unitary.coe_star_mul_self U,Matrix.mul_one]

lemma traceNorm_right_unitary_adjoint (U:unitary (Matrix n n 𝕜))(B:Matrix m n 𝕜):
    traceNorm (B*U.valᴴ)=traceNorm B:=by
  rw [←traceNorm_adjoint (B*U.valᴴ),Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    traceNorm_left_unitary,traceNorm_adjoint]

lemma frameAtom_traceNorm {d e r:ℕ}(hd:r≤d)(he:r≤e)(U:UG 𝕜 d)(V:UG 𝕜 e):
    traceNorm (frameAtom hd he U V)=r:=by
  unfold frameAtom centralAtom
  rw [traceNorm_right_unitary_adjoint,traceNorm_left_unitary,
    traceNorm_left_coisometry_adjoint _ _ (prefixRows_gram he)]
  calc
    _=traceNorm (1:Matrix (Fin r) (Fin r) 𝕜):=traceNorm_eq_of_leftGram (by simp [prefixRows_gram hd])
    _=_:=by simp [traceNorm_one]

def uniformDensity (𝕜:Type*)[RCLike 𝕜](d:ℕ):Matrix (Fin d) (Fin d) 𝕜:=(d:ℝ)⁻¹ • 1

lemma uniformDensity_density [NeZero d]:Density (uniformDensity 𝕜 d):=by
  refine ⟨?_,?_⟩
  · exact Matrix.PosSemidef.one.smul (by positivity)
  · have hd: (d:ℝ)≠0:=by exact_mod_cast NeZero.ne d
    unfold uniformDensity
    rw [Matrix.trace_smul,Matrix.trace_one,RCLike.real_smul_eq_coe_mul]
    push_cast
    simp [RCLike.ofReal_inv,show (d:𝕜)≠0 by exact_mod_cast NeZero.ne d]

lemma uniformDensity_sqrt [NeZero d]:
    msqrt (uniformDensity 𝕜 d)=(√(d:ℝ))⁻¹ • (1:Matrix (Fin d) (Fin d) 𝕜):=by
  apply msqrt_unique (Matrix.PosSemidef.one.smul (by positivity))
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,uniformDensity]
  congr 1
  rw [←mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma frameAtom_density_trace {d e r:ℕ}[NeZero d][NeZero e](hd:r≤d)(he:r≤e)
    (U:UG 𝕜 d)(V:UG 𝕜 e){w:ℝ}(hw:0≤w):
    traceNorm (msqrt (uniformDensity 𝕜 e)*(w•frameAtom hd he U V)*msqrt (uniformDensity 𝕜 d))=
      w*r/(√(d:ℝ)*√(e:ℝ)):=by
  rw [uniformDensity_sqrt,uniformDensity_sqrt,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_one]
  rw [traceNorm_nonneg_smul _ (by positivity),traceNorm_nonneg_smul _ (by positivity),
    traceNorm_nonneg_smul _ hw,frameAtom_traceNorm]
  have hD:0<(d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hE:0<(e:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  field_simp [(Real.sqrt_pos.mpr hD).ne',(Real.sqrt_pos.mpr hE).ne']

end
end R450
