module
public import R587.ActualTracialHilbert
public import R587.ActualToeplitzPairing
public import R587.ActualToeplitzTraceCrosswalk
public import Mathlib.Analysis.InnerProductSpace.Subspace
@[expose] public section
noncomputable section
namespace R587
open scoped ComplexInnerProductSpace
open Set Filter
open scoped Topology
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}
set_option maxHeartbeats 1000000

theorem orthogonal_scaled_summable (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun i=>‖X i‖^2)(a:ι→ℂ)(C:ℝ)(hC:0≤C)(ha:∀i,‖a i‖≤C):
    Summable fun i=>a i•X i:=by
  let V:=fun i=>Submodule.span ℂ {X i}
  have ho:OrthogonalFamily ℂ (fun i=>V i) (fun i=>(V i).subtypeₗᵢ):=by
    intro i j hij v w
    obtain ⟨α,hα⟩:=Submodule.mem_span_singleton.mp v.property
    obtain ⟨β,hβ⟩:=Submodule.mem_span_singleton.mp w.property
    change ⟪(v:H),(w:H)⟫=0
    rw [←hα,←hβ,inner_smul_left,inner_smul_right,hOrth hij,mul_zero,mul_zero]
  let f:∀i,V i:=fun i=>⟨a i•X i,(V i).smul_mem _ (Submodule.mem_span_singleton_self _)⟩
  have hf:Summable (fun i=>‖f i‖^2):=by
    apply Summable.of_nonneg_of_le (fun i=>sq_nonneg _) _ (hX.mul_left (C^2))
    intro i
    change ‖a i•X i‖^2≤C^2*‖X i‖^2
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)
  exact (ho.summable_iff_norm_sq_summable f).mpr hf

theorem orthogonal_scaled_inner_tsum (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (a b:ι→ℂ)(ha:Summable fun i=>a i•X i)(hb:Summable fun i=>b i•X i):
    HasSum (fun i=>star (a i)*b i*(‖X i‖^2:ℝ)) ⟪∑'i,a i•X i,∑'i,b i•X i⟫:=by
  classical
  have H:=ha.hasSum.inner (𝕜:=ℂ) hb.hasSum
  change Tendsto (fun s:Finset ι=>⟪∑i∈s,a i•X i,∑i∈s,b i•X i⟫) atTop _ at H
  apply H.congr
  intro s
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change star (a i)*(b i*(↑‖X i‖:ℂ)^2)=_
    push_cast;ring
  · intro j hj hij
    rw [inner_smul_left,inner_smul_right,hOrth hij.symm,mul_zero,mul_zero]

end R587
