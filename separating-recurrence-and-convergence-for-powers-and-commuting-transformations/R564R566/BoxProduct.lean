module
public import R564R566.UniformLaw
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def intScaleHom (c : ℤ) : ℤ→+ℤ where
  toFun x := c*x
  map_zero' := mul_zero _
  map_add' := mul_add _

def scaledLaw (c : ℤ) (a : IntWeights) : IntWeights :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) a

theorem scaledLaw_def (c : ℤ) (a : IntWeights) :
    scaledLaw c a = AddMonoidAlgebra.mapDomain (fun z=>c*z) a := rfl

theorem scaledLaw_prob (c : ℤ) {a : IntWeights} (ha : IsFiniteProb a) :
    IsFiniteProb (scaledLaw c a) := by rw [scaledLaw_def]; exact lawProb_map _ ha

theorem scaledLaw_translate (c b : ℤ) (a : IntWeights) :
    lawTranslate (c*b) (scaledLaw c a) = scaledLaw c (lawTranslate b a) := by
  change AddMonoidAlgebra.single (c*b) 1 * AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) a =
    AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) (AddMonoidAlgebra.single b 1*a)
  rw [map_mul]
  congr 1
  change _ = AddMonoidAlgebra.mapDomain (intScaleHom c) (AddMonoidAlgebra.single b 1)
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

theorem scaledLaw_translate_bound (c b : ℤ) (H : ℕ) :
    lawL1 (lawTranslate (c*b) (scaledLaw c (uniformIntLaw H)) - scaledLaw c (uniformIntLaw H))
      ≤ 2*|(b:ℝ)|/(H:ℝ) := by
  rw [scaledLaw_translate]
  change lawL1 (AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) (lawTranslate b (uniformIntLaw H))-
    AddMonoidAlgebra.mapDomainRingHom ℝ (intScaleHom c) (uniformIntLaw H))≤_
  rw [←map_sub]
  change lawL1 (AddMonoidAlgebra.mapDomain (fun z=>c*z) (lawTranslate b (uniformIntLaw H)-uniformIntLaw H))≤_
  exact (lawL1_map _ _).trans (uniformIntLaw_translate _ _)

theorem lawProb_one : IsFiniteProb (1:IntWeights) := by rw [←intDirac_zero]; exact lawProb_dirac 0

theorem lawProb_prod {α : Type*} (S : Finset α) (a : α→IntWeights)
    (ha : ∀i∈S,IsFiniteProb (a i)) : IsFiniteProb (∏i∈S,a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lawProb_one
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact lawProb_mul (ha i (mem_insert_self _ _)) (ih (fun j hj=>ha j (mem_insert_of_mem hj)))

theorem lawProb_translate (h : ℤ) {a : IntWeights} (ha : IsFiniteProb a) :
    IsFiniteProb (lawTranslate h a) := lawProb_mul (lawProb_dirac h) ha

theorem lawL1_prob {a : IntWeights} (ha : IsFiniteProb a) : lawL1 a=1 :=
  (lawL1_eq_mass ha.1).trans ha.2

theorem productLaw_distance {α : Type*} (S : Finset α) (a b : α→IntWeights)
    (ha : ∀ i∈S, IsFiniteProb (a i)) (hb : ∀ i∈S,IsFiniteProb (b i)) :
    lawL1 ((∏i∈S,a i)-(∏i∈S,b i))≤∑i∈S,lawL1 (a i-b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lawL1_zero]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    let A := ∏j∈S,a j
    let B := ∏j∈S,b j
    have hA : IsFiniteProb A := lawProb_prod _ _ (fun j hj=>ha j (mem_insert_of_mem hj))
    have hB : IsFiniteProb B := lawProb_prod _ _ (fun j hj=>hb j (mem_insert_of_mem hj))
    change lawL1 (a i*A-b i*B)≤_
    rw [show a i*A-b i*B=(a i-b i)*A+b i*(A-B) by ring]
    refine (lawL1_add _ _).trans ((add_le_add (lawL1_mul _ _) (lawL1_mul _ _)).trans ?_)
    rw [lawL1_prob hA,lawL1_prob (hb i (mem_insert_self _ _)),mul_one,one_mul]
    exact add_le_add le_rfl (ih (fun j hj=>ha j (mem_insert_of_mem hj)) (fun j hj=>hb j (mem_insert_of_mem hj)))

theorem lawTranslate_mul (a b : ℤ) (v w : IntWeights) :
    lawTranslate (a+b) (v*w)=lawTranslate a v*lawTranslate b w := by
  change intDirac (a+b)*(v*w)=(intDirac a*v)*(intDirac b*w)
  rw [←intDirac_mul]; ring

theorem lawTranslate_prod {α : Type*} (S : Finset α) (h : α→ℤ) (a : α→IntWeights) :
    lawTranslate (∑i∈S,h i) (∏i∈S,a i) = ∏i∈S,lawTranslate (h i) (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lawTranslate_zero]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,prod_insert hi,lawTranslate_mul,ih]

theorem productLaw_shift {α : Type*} (S : Finset α) (H : α→ℕ) (c b : α→ℤ)
    (hH : ∀ i∈S,0<H i) :
    lawL1 (lawTranslate (∑i∈S,c i*b i) (∏i∈S,scaledLaw (c i) (uniformIntLaw (H i))) -
       (∏i∈S,scaledLaw (c i) (uniformIntLaw (H i)))) ≤ ∑i∈S,2*|(b i:ℝ)|/(H i:ℝ) := by
  rw [lawTranslate_prod]
  refine (productLaw_distance S _ _ (fun i hi=>lawProb_translate _ (scaledLaw_prob _ (uniformIntLaw_prob (hH i hi))))
    (fun i hi=>scaledLaw_prob _ (uniformIntLaw_prob (hH i hi)))).trans ?_
  exact sum_le_sum fun i hi=>scaledLaw_translate_bound _ _ _

theorem lawCoeff_mul_support (a b : IntWeights) {z : ℤ} (hz : (a*b).coeff z≠0) :
    ∃ x∈a.coeff.support,∃ y∈b.coeff.support,x+y=z := by
  classical
  by_contra hn
  apply hz
  rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
  apply sum_eq_zero; intro i hi
  apply sum_eq_zero; intro j hj
  have hh : i+j≠z := fun h=>hn ⟨i,hi,j,hj,h⟩
  simp [hh]

theorem lawCoeff_prod_support {α : Type*} (S : Finset α) (a : α→IntWeights) {z : ℤ}
    (hz : (∏i∈S,a i).coeff z≠0) :
    ∃ v : α→ℤ, (∀ i∈S,(a i).coeff (v i)≠0) ∧ z=∑i∈S,v i := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    rw [prod_empty,←intDirac_zero] at hz
    have h : z=0 := by
      by_contra hn; apply hz; simp only [intDirac,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg hn]
    exact ⟨fun _=>0,by simp,by simp [h]⟩
  | @insert i S hi ih =>
    rw [prod_insert hi] at hz
    obtain ⟨x,hx,y,hy,hxy⟩:=lawCoeff_mul_support _ _ hz
    obtain ⟨v,hv,hz⟩:=ih (Finsupp.mem_support_iff.mp hy)
    refine ⟨Function.update v i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa only [Function.update_self] using Finsupp.mem_support_iff.mp hx
      · rw [Function.update_of_ne (fun (he : j=i)=>hi (he ▸ hj))]; exact hv j hj
    · rw [sum_insert hi,Function.update_self]
      have hs : ∑j∈S,Function.update v i x j=∑j∈S,v j :=
        sum_congr rfl (fun j hj=>Function.update_of_ne (fun (he : j=i)=>hi (he ▸ hj)) _ _)
      rw [hs,←hz, hxy]

end PTZ.R564R566
