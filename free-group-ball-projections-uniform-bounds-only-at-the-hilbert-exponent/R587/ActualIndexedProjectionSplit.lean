module
public import R587.ActualIndexedProjectionTraceEnergy
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeProjectionFirst (i:I)(S:Finset (List I)):Finset (List I):=S.filter (fun w=>w.head?=some i)
def freeProjectionRest (i:I)(S:Finset (List I)):Finset (List I):=S.filter (fun w=>w.head?≠some i)

theorem freeProjectionCombination_split (Q:I→A)(t:ℝ)(S:Finset (List I))(a:List I→ℂ)(i:I):
    freeProjectionCombination Q t S a=
      freeProjectionCombination Q t (freeProjectionFirst i S) a+freeProjectionCombination Q t (freeProjectionRest i S) a:=by
  unfold freeProjectionCombination freeProjectionFirst freeProjectionRest
  exact (Finset.sum_filter_add_sum_filter_not S (fun w=>w.head?=some i) (fun w=>a w•freeProjectionWord Q t w)).symm

theorem freeProjectionCombination_rest_trace (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (S:Finset (List I))(a:List I→ℂ)(hSC:∀w∈S,w.IsChain (·≠·))(i:I):
    τ.complexTrace (star (freeProjectionCombination Q t (freeProjectionRest i S) a)*
      (freeProjectionCenter Q t i*freeProjectionCombination Q t (freeProjectionRest i S) a))=0:=by
  let R:=freeProjectionRest i S
  let T:=R.image (List.cons i)
  have hRC:∀w∈R,w.IsChain (·≠·):=fun w hw=>hSC w (Finset.mem_filter.mp hw).1
  have hTC:∀w∈T,w.IsChain (·≠·):=by
    intro w hw
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
    apply (hRC v hv).cons
    intro b hb
    have hne:v.head?≠some i:=(Finset.mem_filter.mp hv).2
    intro e;subst b
    exact hne hb
  have he:freeProjectionCenter Q t i*freeProjectionCombination Q t R a=
      freeProjectionCombination Q t T (fun w=>a w.tail):=by
    unfold freeProjectionCombination T
    rw [Finset.sum_image (show Function.Injective (List.cons i) from List.cons_injective).injOn,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro w hw
    rw [mul_smul_comm,freeProjectionWord_cons]
    rfl
  have hd:R∩T=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hr,ht⟩:=Finset.mem_inter.mp hw
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hr).2 rfl
  change τ.complexTrace (star (freeProjectionCombination Q t R a)*(freeProjectionCenter Q t i*freeProjectionCombination Q t R a))=0
  rw [he,freeProjectionCombination_inner τ F hF Q hMem hQ hS hTr R T _ _ hRC hTC,hd,Finset.sum_empty]

theorem freeProjectionCombination_rest_energy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (S:Finset (List I))(a:List I→ℂ)(hSC:∀w∈S,w.IsChain (·≠·))(i:I):
    freeProjectionEnergy τ (Q i*freeProjectionCombination Q t (freeProjectionRest i S) a)=
      t*freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionRest i S) a):=by
  let X:=freeProjectionCombination Q t (freeProjectionRest i S) a
  have H:=freeProjectionCombination_rest_trace τ F hF Q hMem hQ hS hTr S a hSC i
  change τ.complexTrace (star X*(freeProjectionCenter Q t i*X))=0 at H
  have hR:=congrArg Complex.re H
  rw [τ.re_eq] at hR
  change τ.realTrace (star X*(freeProjectionCenter Q t i*X))=0 at hR
  rw [freeProjectionEnergy_projector τ (hQ i) (hS i)]
  change τ.realTrace (star X*Q i*X)=_
  rw [show Q i=freeProjectionCenter Q t i+t•1 by unfold freeProjectionCenter;abel,
    mul_add,add_mul,τ.realTrace.map_add,mul_smul_comm,smul_mul_assoc,mul_one,τ.realTrace.map_smul,mul_assoc,hR,zero_add]
  rfl

theorem freeProjectionCombination_one_energy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (S:Finset (List I))(a:List I→ℂ)(hSC:∀w∈S,w.IsChain (·≠·))(i:I):
    freeProjectionEnergy τ (Q i*freeProjectionCombination Q t S a)≤
      2*(freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionFirst i S) a)+
        t*freeProjectionEnergy τ (freeProjectionCombination Q t (freeProjectionRest i S) a)):=by
  rw [freeProjectionCombination_split Q t S a i,mul_add]
  apply (freeProjectionEnergy_add_le τ _ _).trans
  rw [freeProjectionCombination_rest_energy τ F hF Q hMem hQ hS hTr S a hSC i]
  gcongr
  exact freeProjectionEnergy_projector_le τ (hQ i) (hS i) _

end R587.IndexedProjection
