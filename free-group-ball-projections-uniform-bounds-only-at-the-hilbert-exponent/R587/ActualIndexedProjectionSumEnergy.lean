module
public import R587.ActualIndexedProjectionSplit
public import R587.ActualIndexedProjectionFiniteSpans
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
open Set
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeProjectionSpan_representation (Q:I→A)(t:ℝ)(k:Finset I){x:A}(hx:x∈freeProjectionSpan Q t k):
    ∃S:Finset (List I),∃a:List I→ℂ,(∀w∈S,w.IsChain (·≠·))∧freeProjectionCombination Q t S a=x:=by
  classical
  let W:Type:= {w:List I//w.IsChain (·≠·)∧∀i∈w,i∈k}
  let v:W→A:=fun w=>freeProjectionWord Q t w.val
  have he:freeProjectionReducedSet Q t k=range v:=by
    ext a;constructor
    · rintro ⟨w,hw,hk,rfl⟩
      exact ⟨⟨w,hw,hk⟩,rfl⟩
    · rintro ⟨w,rfl⟩;exact ⟨w.val,w.property.1,w.property.2,rfl⟩
  change x∈Submodule.span ℂ (freeProjectionReducedSet Q t k) at hx
  rw [he] at hx
  obtain ⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let S:=c.support.image (fun w:W=>w.val)
  let a:=fun w:List I=>if h:w.IsChain (·≠·)∧∀i∈w,i∈k then c ⟨w,h⟩ else 0
  refine ⟨S,a,?_,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
    exact u.property.1
  · unfold freeProjectionCombination S
    rw [Finset.sum_image Subtype.val_injective.injOn]
    have hE:∀w:W,a w.val=c w:=by intro w;dsimp [a];rw [dif_pos w.property]
    simp_rw [hE]
    rw [Finsupp.sum] at hc
    exact hc

theorem freeProjectionFirst_weight (S:Finset (List I))(f:List I→ℝ)(hf:∀w,0≤f w)(k:Finset I):
    ∑i∈k,∑w∈freeProjectionFirst i S,f w≤∑w∈S,f w:=by
  simp only [freeProjectionFirst,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w hw
  cases h:w.head? with
  | none=>simp [h,hf w]
  | some j=>
    simp only [h,Option.some.injEq]
    by_cases hj:j∈k
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro b hb hbj;simp [Ne.symm hbj]
    · have H:∀i∈k, (if j=i then f w else 0)=0:=by
        intro i hi
        have hne:j≠i:=fun h=>hj (h.symm ▸ hi)
        rw [if_neg hne]
      rw [Finset.sum_eq_zero H]
      exact hf w

theorem actual_freeProjection_combination_sumEnergy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(ht:0≤t)(ht1:t≤1)(hTr:∀i,τ.complexTrace (Q i)=t)
    (k:Finset I)(hkt:(k.card:ℝ)*t=1)(S:Finset (List I))(a:List I→ℂ)(hSC:∀w∈S,w.IsChain (·≠·)):
    ∑i∈k,freeProjectionEnergy τ (Q i*freeProjectionCombination Q t S a)≤
      4*freeProjectionEnergy τ (freeProjectionCombination Q t S a):=by
  let E:=freeProjectionEnergy τ (freeProjectionCombination Q t S a)
  let f:=fun w:List I=>‖a w‖^2*(t*(1-t))^w.length
  have hf:∀w,0≤f w:=by intro w;unfold f;positivity
  have hE:E=∑w∈S,f w:=freeProjectionCombination_energy τ F hF Q hMem hQ hS hTr S a hSC
  have hFirst:∀i,freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionFirst i S) a)=
      ∑w∈freeProjectionFirst i S,f w:=by
    intro i
    apply freeProjectionCombination_energy τ F hF Q hMem hQ hS hTr
    intro w hw;exact hSC w (Finset.mem_filter.mp hw).1
  have hRest:∀i,freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionRest i S) a)≤E:=by
    intro i
    have hRC:∀w∈freeProjectionRest i S,w.IsChain (·≠·):=fun w hw=>hSC w (Finset.mem_filter.mp hw).1
    rw [freeProjectionCombination_energy τ F hF Q hMem hQ hS hTr (freeProjectionRest i S) a hRC,hE]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro w hw hnot
    exact hf w
  calc
    _≤∑i∈k,2*(freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionFirst i S) a)+
        t*freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionRest i S) a)):=
      Finset.sum_le_sum fun i _=>freeProjectionCombination_one_energy τ F hF Q hMem hQ hS hTr S a hSC i
    _≤∑i∈k,2*(freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionFirst i S) a)+t*E):=by
      apply Finset.sum_le_sum;intro i hi;gcongr;exact hRest i
    _=2*((∑i∈k,∑w∈freeProjectionFirst i S,f w)+(k.card:ℝ)*(t*E)):=by
      simp_rw [hFirst]
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _≤4*E:=by
      have H:=freeProjectionFirst_weight S f hf k
      rw [←hE] at H
      rw [←mul_assoc,hkt,one_mul]
      linarith

theorem actual_freeProjection_span_sumEnergy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(ht:0≤t)(ht1:t≤1)(hTr:∀i,τ.complexTrace (Q i)=t)
    (k:Finset I)(hkt:(k.card:ℝ)*t=1){x:A}(hx:x∈freeProjectionSpan Q t k):
    τ.realTrace (star x*(∑i∈k,Q i)*x)≤4*freeProjectionEnergy τ x:=by
  obtain ⟨S,a,hSC,rfl⟩:=freeProjectionSpan_representation Q t k hx
  have H:=actual_freeProjection_combination_sumEnergy τ F hF Q hMem hQ hS ht ht1 hTr k hkt S a hSC
  simp_rw [freeProjectionEnergy_projector τ (hQ _) (hS _)] at H
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  exact H

end R587.IndexedProjection
