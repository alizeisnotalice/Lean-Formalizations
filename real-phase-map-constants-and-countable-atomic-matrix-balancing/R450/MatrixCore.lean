module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- The actual Euclidean operator of a rectangular matrix. -/
abbrev matCLM (A : Matrix m n 𝕜) :
    EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

/-- Real trace, used on Hermitian matrices and their products. -/
def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace

/-- The positive square root via the actual matrix continuous functional calculus. -/
def msqrt (A : Matrix n n 𝕜) : Matrix n n 𝕜 := CFC.sqrt A

/-- The trace norm is the trace of the positive square root of the Gram matrix. -/
def traceNorm (B : Matrix m n 𝕜) : ℝ := rtrace (msqrt (Bᴴ * B))

/-- A density state is an actual positive semidefinite matrix of trace one. -/
def Density (D : Matrix n n 𝕜) : Prop := D.PosSemidef ∧ D.trace = 1

lemma rtrace_add (A B : Matrix n n 𝕜) : rtrace (A+B) = rtrace A+rtrace B := by
  simp [rtrace]

lemma rtrace_sub (A B : Matrix n n 𝕜) : rtrace (A-B) = rtrace A-rtrace B := by
  simp [rtrace]

lemma rtrace_smul (a : ℝ) (A : Matrix n n 𝕜) : rtrace (a • A) = a*rtrace A := by
  simp [rtrace, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul]

lemma rtrace_sum {ι : Type*} (s:Finset ι) (A:ι→Matrix n n 𝕜) :
    rtrace (∑ i∈s,A i)=∑ i∈s,rtrace (A i) := by simp [rtrace, Matrix.trace_sum]

lemma rtrace_conjTranspose (A : Matrix n n 𝕜) : rtrace Aᴴ = rtrace A := by
  simp [rtrace, Matrix.trace_conjTranspose, RCLike.star_def]

lemma rtrace_mul_comm (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    rtrace (A*B) = rtrace (B*A) := by rw [rtrace,rtrace,Matrix.trace_mul_comm]

lemma rtrace_mul_cycle (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) (C : Matrix p m 𝕜) :
    rtrace (A*B*C) = rtrace (C*A*B) := by
  simp only [rtrace]
  rw [Matrix.trace_mul_comm (A*B) C, Matrix.mul_assoc]

lemma pos_rtrace_nonneg {A : Matrix n n 𝕜} (hA:A.PosSemidef) : 0≤rtrace A :=
  (RCLike.nonneg_iff.mp hA.trace_nonneg).1

lemma msqrt_psd (A : Matrix n n 𝕜) : (msqrt A).PosSemidef :=
  (CFC.sqrt_nonneg A).posSemidef

lemma msqrt_hermitian (A : Matrix n n 𝕜) : (msqrt A)ᴴ = msqrt A :=
  (msqrt_psd A).isHermitian.eq

lemma msqrt_sq {A : Matrix n n 𝕜} (hA:A.PosSemidef) : msqrt A * msqrt A=A := by
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

lemma msqrt_unique {A B : Matrix n n 𝕜} (hB:B.PosSemidef) (h:B*B=A) :
    msqrt A=B := CFC.sqrt_unique h hB.nonneg

lemma msqrt_posDef {A : Matrix n n 𝕜} (hA:A.PosDef) : (msqrt A).PosDef := by
  exact (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef

lemma traceNorm_nonneg (B : Matrix m n 𝕜) : 0≤traceNorm B :=
  pos_rtrace_nonneg (msqrt_psd _)

lemma pos_mul_rtrace_nonneg {A B : Matrix n n 𝕜}
    (hA:A.PosSemidef) (hB:B.PosSemidef) : 0≤rtrace (A*B) := by
  have hh : 0≤rtrace (msqrt A * B * (msqrt A)ᴴ) :=
    pos_rtrace_nonneg (hB.mul_mul_conjTranspose_same (msqrt A))
  rw [msqrt_hermitian,rtrace_mul_cycle,msqrt_sq hA] at hh
  exact hh

lemma rtrace_mul_mono {A B D:Matrix n n 𝕜}
    (h:D.PosSemidef) (hAB:A≤B) : rtrace (A*D)≤rtrace (B*D) := by
  have hh := pos_mul_rtrace_nonneg (Matrix.le_iff.mp hAB) h
  rw [sub_mul,rtrace_sub] at hh
  linarith

lemma norm_mul_self_left (A : Matrix m n 𝕜) :
    ‖A * Aᴴ‖=‖A‖*‖A‖ := by
  simpa only [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] using
    Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ

lemma psd_norm_spectral {A : Matrix n n 𝕜} (hA:A.PosSemidef) :
    ‖A‖=‖(fun i=>((hA.isHermitian.eigenvalues i):𝕜))‖ := by
  let U:=hA.isHermitian.eigenvectorUnitary
  let D:Matrix n n 𝕜:=Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  have H:A=(U:Matrix n n 𝕜)*D*(U:Matrix n n 𝕜)ᴴ := by
    simpa [U,D,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  conv_lhs => rw [H,← Matrix.star_eq_conjTranspose,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  exact Matrix.l2_opNorm_diagonal _

lemma psd_le_scalar_iff {A:Matrix n n 𝕜} (hA:A.PosSemidef) (b:ℝ) :
    A≤b • (1:Matrix n n 𝕜) ↔ ∀i,hA.isHermitian.eigenvalues i≤b := by
  classical
  let U:=hA.isHermitian.eigenvectorUnitary
  let D:Matrix n n 𝕜:=Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  have H:A=(U:Matrix n n 𝕜)*D*(U:Matrix n n 𝕜)ᴴ := by
    simpa [U,D,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  have hU1:(U:Matrix n n 𝕜)ᴴ*U=1:=Unitary.coe_star_mul_self U
  have hU2:(U:Matrix n n 𝕜)*Uᴴ=1:=Unitary.coe_mul_star_self U
  have he:b • (1:Matrix n n 𝕜)-A=(U:Matrix n n 𝕜)*(b • (1:Matrix n n 𝕜)-D)*Uᴴ := by
    conv_lhs => rw [H]
    rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,hU2]
  rw [Matrix.le_iff,he]
  have hiff: ((U:Matrix n n 𝕜)*(b • (1:Matrix n n 𝕜)-D)*Uᴴ).PosSemidef ↔
      (b • (1:Matrix n n 𝕜)-D).PosSemidef := by
    constructor
    · intro h
      have hh:=h.conjTranspose_mul_mul_same (U:Matrix n n 𝕜)
      have hh' : (U:Matrix n n 𝕜)ᴴ*((U:Matrix n n 𝕜)*(b • (1:Matrix n n 𝕜)-D)*Uᴴ)*(U:Matrix n n 𝕜)
          = b • (1:Matrix n n 𝕜)-D := by
        simp only [←mul_assoc,hU1,one_mul]
        rw [Matrix.mul_assoc _ _ (U:Matrix n n 𝕜),hU1,mul_one]
      rwa [hh'] at hh
    · intro h
      exact h.mul_mul_conjTranspose_same (U:Matrix n n 𝕜)
  rw [hiff]
  have hdiag:b • (1:Matrix n n 𝕜)-D=Matrix.diagonal (fun i=>((b-hA.isHermitian.eigenvalues i:ℝ):𝕜)) := by
    ext i j
    by_cases h:i=j
    · subst j; simp [D,RCLike.real_smul_eq_coe_mul]
    · simp [D,Matrix.one_apply,h]
  rw [hdiag,Matrix.posSemidef_diagonal_iff]
  simp only [RCLike.ofReal_nonneg,sub_nonneg]

lemma psd_le_norm_one {A : Matrix n n 𝕜} (hA:A.PosSemidef) :
    A ≤ (‖A‖:ℝ) • (1:Matrix n n 𝕜) := by
  apply (psd_le_scalar_iff hA ‖A‖).mpr
  intro i
  rw [psd_norm_spectral hA]
  simpa [abs_of_nonneg (hA.eigenvalues_nonneg i)] using
    norm_le_pi_norm (fun j=>((hA.isHermitian.eigenvalues j):𝕜)) i

lemma psd_norm_le_of_le_smul {A:Matrix n n 𝕜} (hA:A.PosSemidef) {b:ℝ}
    (hb:0≤b) (h:A≤b • (1:Matrix n n 𝕜)) : ‖A‖≤b := by
  rw [psd_norm_spectral hA]
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  simpa [abs_of_nonneg (hA.eigenvalues_nonneg i)] using (psd_le_scalar_iff hA b).mp h i

lemma psd_norm_mono {A B:Matrix n n 𝕜} (hA:A.PosSemidef) (hB:B.PosSemidef) (h:A≤B) :
    ‖A‖≤‖B‖ := psd_norm_le_of_le_smul hA (norm_nonneg _) (h.trans (psd_le_norm_one hB))

lemma density_trace_bound {A D : Matrix n n 𝕜} (hA:A.PosSemidef) (hD:Density D) :
    rtrace (A*D) ≤ ‖A‖ := by
  have hh := rtrace_mul_mono hD.1 (psd_le_norm_one hA)
  have htr : rtrace D=1 := by simp [rtrace,hD.2]
  simpa [smul_mul_assoc,rtrace_smul,htr] using hh

lemma rtrace_diagonal (d:n→ℝ) :
    rtrace (Matrix.diagonal (fun i => (d i:𝕜)))=∑ i,d i := by
  simp [rtrace, Matrix.trace_diagonal]

lemma norm_unitary_mul (A :Matrix m n 𝕜) (U:unitary (Matrix m m 𝕜)) :
    ‖(U:Matrix m m 𝕜)*A‖=‖A‖ := by
  have he : ((U:Matrix m m 𝕜)*A)ᴴ*((U:Matrix m m 𝕜)*A)=Aᴴ*A := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc ((U:Matrix m m 𝕜)ᴴ),
      ← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hh := congrArg (fun B:Matrix n n 𝕜=>‖B‖) he
  simp only [Matrix.l2_opNorm_conjTranspose_mul_self] at hh
  nlinarith [norm_nonneg ((U:Matrix m m 𝕜)*A),norm_nonneg A]

end
end R450
