module

public import R450.MatrixPolar

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]

lemma traceNorm_adjoint (B:Matrix m n 𝕜) : traceNorm Bᴴ=traceNorm B := by
  obtain ⟨W,hW,hEq⟩:=traceNorm_dual_attained B
  obtain ⟨V,hV,hEq'⟩:=traceNorm_dual_attained Bᴴ
  have h₁:=traceNorm_dual_bound Bᴴ Wᴴ (by simpa [Matrix.l2_opNorm_conjTranspose] using hW)
  have h₂:=traceNorm_dual_bound B Vᴴ (by simpa [Matrix.l2_opNorm_conjTranspose] using hV)
  rw [Matrix.conjTranspose_conjTranspose] at h₁ h₂
  have h₃:rtrace (W*Bᴴ)=rtrace (Wᴴ*B) := by
    rw [← rtrace_conjTranspose (W*Bᴴ),Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      rtrace_mul_comm]
  have h₄:rtrace (V*B)=rtrace (Vᴴ*Bᴴ) := by
    rw [← rtrace_conjTranspose (V*B),Matrix.conjTranspose_mul,rtrace_mul_comm]
  rw [h₃,hEq] at h₁
  rw [h₄,hEq'] at h₂
  exact le_antisymm h₂ h₁

lemma traceNorm_eq_of_gram {B:Matrix m n 𝕜} {C:Matrix p n 𝕜}
    (h:Bᴴ*B=Cᴴ*C) : traceNorm B=traceNorm C := by simp [traceNorm,h]

lemma traceNorm_eq_of_leftGram {B:Matrix m n 𝕜} {C:Matrix m p 𝕜}
    (h:B*Bᴴ=C*Cᴴ) : traceNorm B=traceNorm C := by
  rw [←traceNorm_adjoint B,←traceNorm_adjoint C]
  exact traceNorm_eq_of_gram (by simpa using h)

/-- Polar support invariance with no invertibility assumption on either compressions. -/
theorem traceNorm_product_adjoint (P:Matrix m p 𝕜) (Q:Matrix n p 𝕜) :
    traceNorm (P*Qᴴ)=traceNorm (msqrt (Pᴴ*P)*msqrt (Qᴴ*Q)) := by
  have hP:=Matrix.posSemidef_conjTranspose_mul_self P
  have hQ:=Matrix.posSemidef_conjTranspose_mul_self Q
  let S:=msqrt (Pᴴ*P)
  let T:=msqrt (Qᴴ*Q)
  have hS:Sᴴ=S:=msqrt_hermitian _
  have hT:Tᴴ=T:=msqrt_hermitian _
  have hs:S*S=Pᴴ*P:=msqrt_sq hP
  have ht:T*T=Qᴴ*Q:=msqrt_sq hQ
  calc
    traceNorm (P*Qᴴ)=traceNorm (S*Qᴴ) := by
      apply traceNorm_eq_of_gram
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hS]
      calc
        Q*Pᴴ*(P*Qᴴ)=Q*(Pᴴ*P)*Qᴴ := by simp only [Matrix.mul_assoc]
        _=Q*(S*S)*Qᴴ := by rw [hs]
        _=Q*S*(S*Qᴴ) := by simp only [Matrix.mul_assoc]
    _=traceNorm (S*T) := by
      apply traceNorm_eq_of_leftGram
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hS,hT]
      calc
        S*Qᴴ*(Q*S)=S*(Qᴴ*Q)*S := by simp only [Matrix.mul_assoc]
        _=S*(T*T)*S := by rw [ht]
        _=S*T*(T*S) := by simp only [Matrix.mul_assoc]

/-- Exact trace norm at the stationary positive weight, including singular X. -/
theorem active_traceNorm {X Y A:Matrix n n 𝕜} (hX:X.PosSemidef)
    (hY:Y.PosSemidef) (hA:A.PosSemidef) (h:Y=A*X*A) :
    traceNorm (msqrt Y*msqrt X)=rtrace (A*X) := by
  let S:=msqrt X
  let T:=msqrt Y
  have hS:Sᴴ=S:=msqrt_hermitian _
  have hT:Tᴴ=T:=msqrt_hermitian _
  have hs:S*S=X:=msqrt_sq hX
  have ht:T*T=Y:=msqrt_sq hY
  have hP:(S*A*S).PosSemidef := by
    simpa only [hS] using hA.mul_mul_conjTranspose_same S
  have hSq:(S*A*S)*(S*A*S)=(T*S)ᴴ*(T*S) := by
    simp only [Matrix.conjTranspose_mul,hS,hT]
    calc
      S*A*S*(S*A*S)=S*A*(S*S)*A*S := by noncomm_ring
      _=S*(A*X*A)*S := by rw [hs];noncomm_ring
      _=S*(T*T)*S := by rw [ht,h]
      _=S*T*(T*S) := by noncomm_ring
  change rtrace (msqrt ((T*S)ᴴ*(T*S)))=_
  rw [msqrt_unique hP hSq,rtrace_mul_cycle,hs,rtrace_mul_comm]

/-- Squared Hilbert-Schmidt norm in both fields. -/
def frobSq (B:Matrix m n 𝕜) : ℝ := rtrace (Bᴴ*B)

lemma frobSq_nonneg (B:Matrix m n 𝕜):0≤frobSq B :=
  pos_rtrace_nonneg (Matrix.posSemidef_conjTranspose_mul_self B)

lemma frobSq_adjoint (B:Matrix m n 𝕜):frobSq Bᴴ=frobSq B := by
  unfold frobSq
  rw [Matrix.conjTranspose_conjTranspose,rtrace_mul_comm]

open scoped Matrix.Norms.Frobenius in
lemma frobSq_eq_norm_sq (B:Matrix m n 𝕜):frobSq B=‖B‖^2 := by
  unfold frobSq rtrace
  rw [Matrix.trace_mul_comm]
  have hh:=congrArg RCLike.re (Matrix.frobenius_norm_sq_eq_trace B)
  simpa using hh.symm

open scoped Matrix.Norms.Frobenius in
lemma trace_pair_frobSq (P:Matrix m n 𝕜) (Q:Matrix n m 𝕜) :
    rtrace (P*Q)≤Real.sqrt (frobSq P)*Real.sqrt (frobSq Q) := by
  rw [frobSq_eq_norm_sq,frobSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact (RCLike.re_le_norm _).trans (Matrix.norm_trace_mul_le_frobenius_norm P Q)

lemma frobSq_left_contraction (W:Matrix m n 𝕜) (P:Matrix n p 𝕜) (hW:‖W‖≤1) :
    frobSq (W*P)≤frobSq P := by
  have hGram: Wᴴ*W ≤ (1:Matrix n n 𝕜) := by
    have hW1:(Wᴴ*W).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self W
    have h:=psd_le_norm_one hW1
    have hn:‖Wᴴ*W‖≤1:=by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      nlinarith [norm_nonneg W]
    have hle : Wᴴ*W≤(1:ℝ) • (1:Matrix n n 𝕜) := by
      apply (psd_le_scalar_iff hW1 1).mpr
      intro i
      exact ((psd_le_scalar_iff hW1 ‖Wᴴ*W‖).mp h i).trans hn
    simpa using hle
  have hp: (Pᴴ*((1:Matrix n n 𝕜)-Wᴴ*W)*P).PosSemidef :=
    (Matrix.le_iff.mp hGram).conjTranspose_mul_mul_same P
  have hh:=pos_rtrace_nonneg hp
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,rtrace_sub] at hh
  unfold frobSq
  simp only [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc] at hh ⊢
  linarith

theorem traceNorm_mul_frobSq (P:Matrix m p 𝕜) (Q:Matrix p n 𝕜) :
    traceNorm (P*Q) ≤ Real.sqrt (frobSq P)*Real.sqrt (frobSq Q) := by
  obtain ⟨W,hW,hEq⟩:=traceNorm_dual_attained (P*Q)
  have h:=trace_pair_frobSq (Wᴴ*P) Q
  rw [Matrix.mul_assoc,hEq] at h
  have hh:=frobSq_left_contraction Wᴴ P (by simpa [Matrix.l2_opNorm_conjTranspose] using hW)
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _))

end
end R450
