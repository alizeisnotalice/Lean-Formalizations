module
public import R564R566.ConvergenceIntervalWeight
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace PTZ.R564R566

def pushLaw {I:Type*} [Fintype I] (w:I→ℝ) (f:I→ℤ) : IntWeights :=
  ∑i,AddMonoidAlgebra.single (f i) (w i)

theorem pushLaw_expect {I E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w:I→ℝ) (f:I→ℤ) (F:ℤ→E) :
    intAverage (pushLaw w f) F=∑i,w i • F (f i) := by
  unfold pushLaw
  rw [intAverage_sum]
  simp_rw [intAverage_single]

theorem pushLaw_prodPair {I J:Type*} [Fintype I] [Fintype J]
    (a:I→ℝ) (f:I→ℤ) (b:J→ℝ) (g:J→ℤ) :
    pushLaw a f*pushLaw b g=pushLaw (fun z:I×J=>a z.1*b z.2) (fun z=>f z.1+g z.2) := by
  unfold pushLaw
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.single_mul_single]

theorem pushLaw_prod {I:Type*} [Fintype I] [DecidableEq I] {X:I→Type*} [∀i,Fintype (X i)]
    (w:∀i,X i→ℝ) (f:∀i,X i→ℤ) :
    (∏i,pushLaw (w i) (f i))=pushLaw (fun v:∀i,X i=>∏i,w i (v i)) (fun v=>∑i,f i (v i)) := by
  unfold pushLaw
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a ha
  change (∏ i∈(univ:Finset I),AddMonoidAlgebra.single (f i (a i)) (w i (a i)))=AddMonoidAlgebra.single (∑i∈(univ:Finset I),f i (a i)) (∏i∈(univ:Finset I),w i (a i))
  induction (univ:Finset I) using Finset.induction_on with
  | empty=>simp [AddMonoidAlgebra.single_zero]
  | @insert i S hi ih=>rw [prod_insert hi,prod_insert hi,sum_insert hi,ih,AddMonoidAlgebra.single_mul_single]

theorem pushLaw_reindex {I J:Type*} [Fintype I] [Fintype J] (e:I≃J) (w:J→ℝ) (f:J→ℤ) :
    pushLaw w f=pushLaw (w∘e) (f∘e) := by
  unfold pushLaw
  exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm

theorem pushLaw_addConst {I:Type*} [Fintype I] (w:I→ℝ) (f:I→ℤ) (c:ℤ) :
    pushLaw w f*intDirac c=pushLaw w (fun a=>f a+c) := by
  unfold pushLaw intDirac
  rw [sum_mul]
  simp [AddMonoidAlgebra.single_mul_single]

theorem scaledUniform_push {H K:ℕ} (hHK:H ≤ K) (c:ℤ) :
    scaledLaw c (uniformIntLaw H)=pushLaw (fun x:Fin K=>initialWeight H x) (fun x=>c*(x.val+1:ℕ)) := by
  unfold uniformIntLaw scaledLaw pushLaw
  rw [map_sum]
  simp_rw [AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single,intScaleHom,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  unfold initialWeight
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>
    AddMonoidAlgebra.single (M:=ℤ) (c*(j+1:ℕ)) (if j < H then (H:ℝ)⁻¹ else 0))]
  have he : ∀j:ℕ,AddMonoidAlgebra.single (M:=ℤ) (c*(j+1:ℕ)) (if j < H then (H:ℝ)⁻¹ else 0)=
      if j < H then AddMonoidAlgebra.single (M:=ℤ) (c*(j+1:ℕ)) ((H:ℝ)⁻¹) else 0 := by
    intro j;split <;> simp_all
  simp_rw [he]
  rw [←sum_filter]
  have hf : (range K).filter (fun j=>j < H)=range H := by ext j;simp;omega
  rw [hf]
  apply sum_congr rfl
  intro j hj
  push_cast <;> rfl

end PTZ.R564R566
