module
public import Mathlib

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

variable {α β:Type*}

def bsgNbrA (A:Finset α)(E:α → β → Prop)(b:β):Finset α:=A.filter (fun a=>E a b)
def bsgNbrB (B:Finset β)(E:α → β → Prop)(a:α):Finset β:=B.filter (E a)
def bsgCommonA (A:Finset α)(E:α → β → Prop)(b c:β):Finset α:=A.filter (fun a=>E a b∧E a c)
def bsgCommonB (B:Finset β)(E:α → β → Prop)(a c:α):Finset β:=B.filter (fun b=>E a b∧E c b)
def bsgEdgeCount (A:Finset α)(B:Finset β)(E:α → β → Prop):ℝ:=
  ∑a∈A,((bsgNbrB B E a).card:ℝ)
def bsgBadPairs (U:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ):Finset (α × α):=
  (U ×ˢ U).filter (fun p=>((bsgCommonB B E p.1 p.2).card:ℝ)<τ*(B.card:ℝ))

theorem bsgCard_filter_real {ι:Type*}(I:Finset ι)(p:ι → Prop)[DecidablePred p]:
    ((I.filter p).card:ℝ)=∑i∈I,if p i then (1:ℝ) else (0:ℝ):=by
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp_all

theorem bsgCard_filter_product {ι ζ:Type*}(I:Finset ι)(J:Finset ζ)(p:ι → Prop)(q:ζ → Prop):
    (I ×ˢ J).filter (fun z=>p z.1∧q z.2)=(I.filter p) ×ˢ (J.filter q):=by
  ext z
  simp only [Finset.mem_filter,Finset.mem_product]
  tauto

theorem bsgCommon_sum (A:Finset α)(B:Finset β)(E:α → β → Prop):
    (∑ p∈B ×ˢ B, ((bsgCommonA A E p.1 p.2).card:ℝ))=
      ∑a∈A,((bsgNbrB B E a).card:ℝ)^2:=by
  have hEq(p:β × β):((bsgCommonA A E p.1 p.2).card:ℝ)=∑a∈A,if E a p.1∧E a p.2 then (1:ℝ) else 0 := by unfold bsgCommonA; exact bsgCard_filter_real A (fun a=>E a p.1∧E a p.2)
  simp_rw [hEq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←bsgCard_filter_real (B ×ˢ B) (fun x=>E a x.1∧E a x.2), bsgCard_filter_product,Finset.card_product,Nat.cast_mul,pow_two]
  rfl

theorem bsgCommon_square (A:Finset α)(B:Finset β)(E:α → β → Prop):
    (∑p∈B ×ˢ B,((bsgCommonA A E p.1 p.2).card:ℝ)^2)=
      ∑q∈A ×ˢ A,((bsgCommonB B E q.1 q.2).card:ℝ)^2:=by
  have hEqA(p:β × β):((bsgCommonA A E p.1 p.2).card:ℝ)^2=
      ∑q∈A ×ˢ A,if (E q.1 p.1∧E q.1 p.2)∧(E q.2 p.1∧E q.2 p.2) then (1:ℝ) else (0:ℝ):=by
    have he:(A ×ˢ A).filter (fun q=> (E q.1 p.1∧E q.1 p.2)∧(E q.2 p.1∧E q.2 p.2))=(bsgCommonA A E p.1 p.2) ×ˢ (bsgCommonA A E p.1 p.2):=by ext q;simp only [bsgCommonA,Finset.mem_filter,Finset.mem_product];tauto
    rw [←bsgCard_filter_real (A ×ˢ A) (fun q=> (E q.1 p.1∧E q.1 p.2)∧(E q.2 p.1∧E q.2 p.2)),he,Finset.card_product,Nat.cast_mul,pow_two]
    
  have hEqB(q:α × α):((bsgCommonB B E q.1 q.2).card:ℝ)^2=
      ∑p∈B ×ˢ B,if (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2) then (1:ℝ) else (0:ℝ):=by
    have hProd:(B ×ˢ B).filter (fun p=> (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2))=(bsgCommonB B E q.1 q.2) ×ˢ (bsgCommonB B E q.1 q.2):=by ext p;simp only [bsgCommonB,Finset.mem_filter,Finset.mem_product];tauto
    rw [←bsgCard_filter_real (B ×ˢ B) (fun p=> (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2)),hProd,Finset.card_product,Nat.cast_mul,pow_two]
    
  simp_rw [hEqA,hEqB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply propext
  tauto

theorem bsgBadPairs_sum (A:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ):
    (∑p∈B ×ˢ B,((bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ).card:ℝ))=
      ∑q∈bsgBadPairs A B E τ,((bsgCommonB B E q.1 q.2).card:ℝ)^2:=by
  have he(p:β × β):bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ=
      (bsgBadPairs A B E τ).filter (fun q=>(E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2)):=by
    ext q
    simp only [bsgBadPairs,bsgCommonA,Finset.mem_filter,Finset.mem_product]
    tauto
  have hEc(p:β × β):((bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ).card:ℝ)=∑q∈bsgBadPairs A B E τ,if (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2) then (1:ℝ) else 0:=by rw [he];exact bsgCard_filter_real (bsgBadPairs A B E τ) (fun q:α × α => (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2))
  simp_rw [hEc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hProd:(B ×ˢ B).filter (fun p=> (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2))=(bsgCommonB B E q.1 q.2) ×ˢ (bsgCommonB B E q.1 q.2):=by ext p;simp only [bsgCommonB,Finset.mem_filter,Finset.mem_product];tauto
  rw [←bsgCard_filter_real (B ×ˢ B) (fun p=> (E q.1 p.1∧E q.2 p.1)∧(E q.1 p.2∧E q.2 p.2)),hProd,Finset.card_product,Nat.cast_mul,pow_two]


theorem bsgBadPairs_le (A:Finset α)(B:Finset β)(E:α → β → Prop)(τ:ℝ)(hτ:0 ≤ τ):
    (∑p∈B ×ˢ B,((bsgBadPairs (bsgCommonA A E p.1 p.2) B E τ).card:ℝ)) ≤ 
      (A.card:ℝ)^2*(τ*(B.card:ℝ))^2:=by
  rw [bsgBadPairs_sum]
  calc
    _  ≤  ∑_q∈bsgBadPairs A B E τ,(τ*(B.card:ℝ))^2:=Finset.sum_le_sum (fun q hq=>
      pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hq).2.le 2)
    _ = ((bsgBadPairs A B E τ).card:ℝ)*(τ*(B.card:ℝ))^2:=by simp [nsmul_eq_mul]
    _  ≤  _:=by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have H: (bsgBadPairs A B E τ).card ≤ (A ×ˢ A).card:=Finset.card_le_card (Finset.filter_subset _ _)
      simpa only [Finset.card_product,Nat.cast_mul,pow_two] using (show ((bsgBadPairs A B E τ).card:ℝ) ≤ ((A ×ˢ A).card:ℝ) by exact_mod_cast H)

end
end R532
