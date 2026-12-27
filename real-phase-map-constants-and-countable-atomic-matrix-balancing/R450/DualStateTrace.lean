module

public import R450.WeightBalance

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

def compression (U:Matrix n p 𝕜) (ρ:Matrix n n 𝕜):Matrix p p 𝕜:=Uᴴ*ρ*U

def densityMass (T:ι→Matrix m n 𝕜) (ρ:Matrix n n 𝕜) (σ:Matrix m m 𝕜):ℝ :=
  ∑ i,traceNorm (msqrt σ*T i*msqrt ρ)

lemma compress_psd (U:Matrix n p 𝕜) {ρ:Matrix n n 𝕜} (hρ:ρ.PosSemidef) :
    (compression U ρ).PosSemidef :=
  hρ.conjTranspose_mul_mul_same U

lemma trace_compression (U:Matrix n p 𝕜)(A:Matrix p p 𝕜)(ρ:Matrix n n 𝕜):
    rtrace (U*A*Uᴴ*ρ)=rtrace (A*compression U ρ) := by
  unfold compression
  rw [show U*A*Uᴴ*ρ=U*(A*Uᴴ*ρ) by simp only [Matrix.mul_assoc],rtrace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma trace_leftSum (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k)(ρ:Matrix n n 𝕜):
    rtrace (leftSum U A*ρ)=∑ i,rtrace (A i*compression (U i) ρ) := by
  unfold leftSum
  rw [Matrix.sum_mul,rtrace_sum]
  exact Finset.sum_congr rfl fun i _=>trace_compression _ _ _

lemma msqrt_inv_mul {A B:Matrix p p 𝕜}(hA:A.PosDef)(hB:B=A⁻¹):
    msqrt B*msqrt A=1 := by
  rw [hB]
  have hh:(msqrt A)⁻¹=msqrt A⁻¹ := hA.posSemidef.inv_sqrt
  rw [←hh]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (msqrt_posDef hA).isUnit)

lemma frobSq_compression_factor (U:Matrix n p 𝕜){ρ:Matrix n n 𝕜}(hρ:ρ.PosSemidef)
    {A:Matrix p p 𝕜}(hA:A.PosSemidef):
    frobSq (msqrt ρ*U*msqrt A)=rtrace (A*compression U ρ) := by
  unfold frobSq compression
  simp only [Matrix.conjTranspose_mul,msqrt_hermitian]
  calc
    rtrace (msqrt A*(Uᴴ*msqrt ρ)*(msqrt ρ*U*msqrt A))
      = rtrace (msqrt A*(Uᴴ*(msqrt ρ*msqrt ρ)*U)*msqrt A) := by simp only [Matrix.mul_assoc]
    _=rtrace (msqrt A*(Uᴴ*ρ*U)*msqrt A) := by rw [msqrt_sq hρ]
    _=rtrace (A*(Uᴴ*ρ*U)) := by rw [rtrace_mul_cycle,msqrt_sq hA]

lemma weighted_atom_trace_bound (U:Matrix n p 𝕜)(V:Matrix m p 𝕜)
    {ρ:Matrix n n 𝕜}{σ:Matrix m m 𝕜}
    (hρ:ρ.PosSemidef)(hσ:σ.PosSemidef)
    {A B:Matrix p p 𝕜}(hA:A.PosDef)(hB:B.PosSemidef)(hInv:B=A⁻¹):
    2*traceNorm (msqrt σ*(V*Uᴴ)*msqrt ρ) ≤
    rtrace (A*compression U ρ)+rtrace (B*compression V σ) := by
  let P:=msqrt σ*V*msqrt B
  let Q:=msqrt ρ*U*msqrt A
  have hP:P*Qᴴ=msqrt σ*(V*Uᴴ)*msqrt ρ := by
    simp only [P,Q,Matrix.conjTranspose_mul,msqrt_hermitian]
    calc
      msqrt σ*V*msqrt B*(msqrt A*(Uᴴ*msqrt ρ)) =
        msqrt σ*V*(msqrt B*msqrt A)*Uᴴ*msqrt ρ := by simp only [Matrix.mul_assoc]
      _=msqrt σ*(V*Uᴴ)*msqrt ρ:=by rw [msqrt_inv_mul hA hInv,Matrix.mul_one,←Matrix.mul_assoc]
  rw [←hP]
  have h:=traceNorm_mul_frobSq P Qᴴ
  rw [frobSq_adjoint] at h
  change traceNorm (P*Qᴴ)≤Real.sqrt (frobSq P)*Real.sqrt (frobSq Q) at h
  have hpf:frobSq P=rtrace (B*compression V σ):=frobSq_compression_factor V hσ hB
  have hqf:frobSq Q=rtrace (A*compression U ρ):=frobSq_compression_factor U hρ hA.posSemidef
  have hp0:=frobSq_nonneg P
  have hq0:=frobSq_nonneg Q
  have hx:=Real.sq_sqrt hp0
  have hy:=Real.sq_sqrt hq0
  rw [←hpf,←hqf]
  nlinarith [sq_nonneg (Real.sqrt (frobSq P)-Real.sqrt (frobSq Q))]

lemma active_atom_trace_eq (U:Matrix n p 𝕜)(V:Matrix m p 𝕜)
    {ρ:Matrix n n 𝕜}{σ:Matrix m m 𝕜}
    (hρ:ρ.PosSemidef)(hσ:σ.PosSemidef)
    {A:Matrix p p 𝕜}(hA:A.PosDef)
    (h:compression V σ=A*compression U ρ*A):
    traceNorm (msqrt σ*(V*Uᴴ)*msqrt ρ)=rtrace (A*compression U ρ) := by
  let P:=msqrt σ*V
  let Q:=msqrt ρ*U
  have hP:Pᴴ*P=compression V σ:=by
    simp only [P,Matrix.conjTranspose_mul,msqrt_hermitian,compression]
    calc
      Vᴴ*msqrt σ*(msqrt σ*V)=Vᴴ*(msqrt σ*msqrt σ)*V:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [msqrt_sq hσ]
  have hQ:Qᴴ*Q=compression U ρ:=by
    simp only [Q,Matrix.conjTranspose_mul,msqrt_hermitian,compression]
    calc
      Uᴴ*msqrt ρ*(msqrt ρ*U)=Uᴴ*(msqrt ρ*msqrt ρ)*U:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [msqrt_sq hρ]
  have he:msqrt σ*(V*Uᴴ)*msqrt ρ=P*Qᴴ:=by
    simp only [P,Q,Matrix.conjTranspose_mul,msqrt_hermitian,Matrix.mul_assoc]
  rw [he,traceNorm_product_adjoint,hP,hQ]
  exact active_traceNorm (compress_psd U hρ) (compress_psd V hσ) hA.posSemidef h

theorem densityMass_le_cost (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    {ρ:Matrix n n 𝕜}{σ:Matrix m m 𝕜}(hρ:Density ρ)(hσ:Density σ)
    {Z:WeightPair 𝕜 k}(hZ:admissible Z):
    2*densityMass (fun i=>V i*(U i)ᴴ) ρ σ ≤ costSum U V Z := by
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
    weighted_atom_trace_bound (U i) (V i) hρ.1 hσ.1 (admissible_posDef hZ i).1 (hZ i).2.1 (admissible_posDef hZ i).2.2
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←trace_leftSum U Z.1,←trace_leftSum V Z.2] at hsum
  change 2*densityMass _ ρ σ ≤ _ at hsum
  exact hsum.trans (add_le_add
    (density_trace_bound (leftSum_psd U (fun i=>(hZ i).1)) hρ)
    (density_trace_bound (leftSum_psd V (fun i=>(hZ i).2.1)) hσ))

end
end R450
