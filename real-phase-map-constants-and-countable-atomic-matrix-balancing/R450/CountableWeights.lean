module

public import R450.WeightCompactBox
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]
variable {k:ℕ→ℕ}

def atomOperator (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K) (i:ℕ):H→L[𝕜]K:=
  V i ∘L (U i).adjoint

def countablePhaseNorm (T:ℕ→H→L[𝕜]K):ℝ≥0∞:=
  ⨆F:Finset ℕ,⨆z:{z:↥F→𝕜//∀i,‖z i‖=1},ENNReal.ofReal ‖∑i,z.1 i•T i.1‖

lemma countablePhase_bound (T:ℕ→H→L[𝕜]K) (hC:countablePhaseNorm T<⊤)
    (F:Finset ℕ) (z:↥F→𝕜) (hz:∀i,‖z i‖=1):
    ‖∑i,z i•T i.1‖≤(countablePhaseNorm T).toReal:=by
  rw [←ENNReal.toReal_ofReal (norm_nonneg (∑i,z i•T i.1))]
  apply ENNReal.toReal_mono hC.ne
  exact (le_iSup (fun z:{z:↥F→𝕜//∀i,‖z i‖=1}=>ENNReal.ofReal ‖∑i,z.1 i•T i.1‖) ⟨z,hz⟩).trans
    (le_iSup (fun F:Finset ℕ=>⨆z:{z:↥F→𝕜//∀i,‖z i‖=1},ENNReal.ofReal ‖∑i,z.1 i•T i.1‖) F)

theorem countable_matrix_selection {r:ℕ}[NeZero r]
    (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K)
    (hU:∀i,Function.Injective (U i)) (hV:∀i,Function.Injective (V i))
    (hr:∀i,k i≤r) (hC:countablePhaseNorm (atomOperator U V)<⊤):
    ∃Z:WeightPair 𝕜 k,admissible Z ∧
      (∀F:Finset ℕ,∀x:H,∑i∈F,quadratic (Z.1 i) ((U i).adjoint x)≤
        uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖x‖^2) ∧
      (∀F:Finset ℕ,∀y:K,∑i∈F,quadratic (Z.2 i) ((V i).adjoint y)≤
        uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖y‖^2):=by
  classical
  let C:=(countablePhaseNorm (atomOperator U V)).toReal
  let M:=uniformConst 𝕜 r*C
  have hM:0≤M:=by
    have hb:=gammaMean_pos 𝕜 (by norm_num:0<1)
    have hR':=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
    unfold M uniformConst C
    positivity
  have hFinite (F:Finset ℕ):∃Z:∀i:↥F,MatrixPair 𝕜 (k i.1),
      (∀i,Z i∈atomBox (U i.1) (V i.1) M) ∧
      (∀x:H,∑i:↥F,quadratic (Z i).1 ((U i.1).adjoint x)≤M*‖x‖^2) ∧
      (∀y:K,∑i:↥F,quadratic (Z i).2 ((V i.1).adjoint y)≤M*‖y‖^2):=by
    obtain ⟨Z,hZ,hX,hY⟩:=finite_hilbert_weights
      (ι:=↥F) (k:=fun i=>k i.1) (r:=r) (fun i=>U i.1) (fun i=>V i.1)
      (fun i=>hU i.1) (fun i=>hV i.1) (fun i=>hr i.1)
      (C:=C) ENNReal.toReal_nonneg (countablePhase_bound (atomOperator U V) hC F)
    refine ⟨fun i=>(Z.1 i,Z.2 i),?_,hX,hY⟩
    intro i
    refine ⟨(hZ i).1,(hZ i).2.1,(hZ i).2.2,?_,?_⟩
    · intro x
      exact (Finset.single_le_sum (f:=fun i=>quadratic (Z.1 i) ((U i.1).adjoint x))
        (fun j _=>quadratic_nonneg (hZ j).1 _) (Finset.mem_univ i)).trans (hX x)
    · intro y
      exact (Finset.single_le_sum (f:=fun i=>quadratic (Z.2 i) ((V i.1).adjoint y))
        (fun j _=>quadratic_nonneg (hZ j).2.1 _) (Finset.mem_univ i)).trans (hY y)
  have hNonempty (i:ℕ):(atomBox (U i) (V i) M).Nonempty:=by
    obtain ⟨Z,hZ,_⟩:=hFinite {i}
    exact ⟨Z ⟨i,by simp⟩,hZ ⟨i,by simp⟩⟩
  choose z hz using hNonempty
  let S:=fun i=>atomBox (U i) (V i) M
  let P:=∀i:ℕ,↥(S i)
  letI (i:ℕ):CompactSpace (↥(S i)):=isCompact_iff_compactSpace.mp (atomBox_compact (U i) (V i) (hU i) (hV i) hM)
  let p:=fun (a:P) (i:ℕ)=>(a i).val
  let E:=fun F:Finset ℕ=>{a:P|
      (∀x:H,∑i∈F,quadratic (p a i).1 ((U i).adjoint x)≤M*‖x‖^2) ∧
      (∀y:K,∑i∈F,quadratic (p a i).2 ((V i).adjoint y)≤M*‖y‖^2)}
  have hp (i:ℕ):Continuous (fun a:P=>p a i):=continuous_subtype_val.comp (continuous_apply i)
  have hClosed (F:Finset ℕ):IsClosed (E F):=by
    let X:=fun x:H=>{a:P|∑i∈F,quadratic (p a i).1 ((U i).adjoint x)≤M*‖x‖^2}
    let Y:=fun y:K=>{a:P|∑i∈F,quadratic (p a i).2 ((V i).adjoint y)≤M*‖y‖^2}
    have he:E F=(⋂x,X x)∩(⋂y,Y y):=by ext a;simp [E,X,Y]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_iInter fun x=>isClosed_Iic.preimage (continuous_finsetSum _ fun i _=>
        (quadratic_continuous ((U i).adjoint x)).comp (hp i).fst)
    · exact isClosed_iInter fun y=>isClosed_Iic.preimage (continuous_finsetSum _ fun i _=>
        (quadratic_continuous ((V i).adjoint y)).comp (hp i).snd)
  have hNE (F:Finset ℕ):(E F).Nonempty:=by
    obtain ⟨Z,hZ,hX,hY⟩:=hFinite F
    let a:P:=fun i=>if hi:i∈F then ⟨Z ⟨i,hi⟩,hZ ⟨i,hi⟩⟩ else ⟨z i,hz i⟩
    have he (i:↥F):p a i.1=Z i:=by simp [p,a,i.2]
    refine ⟨a,?_,?_⟩
    · intro x
      rw [←sum_attach]
      simpa only [Finset.univ_eq_attach,he] using hX x
    · intro y
      rw [←sum_attach]
      simpa only [Finset.univ_eq_attach,he] using hY y
  have hMono {F G:Finset ℕ}(hFG:F⊆G):E G⊆E F:=by
    intro a ha
    refine ⟨?_,?_⟩
    · intro x
      exact (sum_le_sum_of_subset_of_nonneg hFG (fun i _ _=>quadratic_nonneg ((a i).2.1) _)).trans (ha.1 x)
    · intro y
      exact (sum_le_sum_of_subset_of_nonneg hFG (fun i _ _=>quadratic_nonneg ((a i).2.2.1) _)).trans (ha.2 y)
  have hDir:Directed (· ⊇ ·) E:=fun F G=>⟨F∪G,hMono subset_union_left,hMono subset_union_right⟩
  obtain ⟨a,ha⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E hDir hNE
    (fun F=>(hClosed F).isCompact) hClosed
  refine ⟨(fun i=>(p a i).1,fun i=>(p a i).2),?_,?_,?_⟩
  · intro i
    exact ⟨(a i).2.1,(a i).2.2.1,(a i).2.2.2.1⟩
  · intro F x
    exact (mem_iInter.mp ha F).1 x
  · intro F y
    exact (mem_iInter.mp ha F).2 y

theorem selected_weight_square_sums {r:ℕ}[NeZero r]
    (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K)
    (hU:∀i,Function.Injective (U i)) (hV:∀i,Function.Injective (V i))
    (hr:∀i,k i≤r) (hC:countablePhaseNorm (atomOperator U V)<⊤):
    ∃Z:WeightPair 𝕜 k,admissible Z ∧
      (∀x:H,Summable (fun i=>‖matCLM (msqrt (Z.1 i)) ((U i).adjoint x)‖^2) ∧
      (∑'i,‖matCLM (msqrt (Z.1 i)) ((U i).adjoint x)‖^2)≤
        uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖x‖^2) ∧
      (∀y:K,Summable (fun i=>‖matCLM (msqrt (Z.2 i)) ((V i).adjoint y)‖^2) ∧
      (∑'i,‖matCLM (msqrt (Z.2 i)) ((V i).adjoint y)‖^2)≤
        uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖y‖^2):=by
  obtain ⟨Z,hZ,hX,hY⟩:=countable_matrix_selection U V hU hV hr hC
  refine ⟨Z,hZ,?_,?_⟩
  · intro x
    have h (F:Finset ℕ):∑i∈F,‖matCLM (msqrt (Z.1 i)) ((U i).adjoint x)‖^2≤uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖x‖^2 := by
      simp_rw [←quadratic_sqrt_norm (hZ _).1]
      exact hX F x
    have hS:=summable_of_sum_le (fun i=>sq_nonneg (‖matCLM (msqrt (Z.1 i)) ((U i).adjoint x)‖)) h
    exact ⟨hS, hS.tsum_le_of_sum_le h⟩
  · intro y
    have h (F:Finset ℕ):∑i∈F,‖matCLM (msqrt (Z.2 i)) ((V i).adjoint y)‖^2≤uniformConst 𝕜 r*(countablePhaseNorm (atomOperator U V)).toReal*‖y‖^2 := by
      simp_rw [←quadratic_sqrt_norm (hZ _).2.1]
      exact hY F y
    have hS:=summable_of_sum_le (fun i=>sq_nonneg (‖matCLM (msqrt (Z.2 i)) ((V i).adjoint y)‖)) h
    exact ⟨hS, hS.tsum_le_of_sum_le h⟩

end
end R450
