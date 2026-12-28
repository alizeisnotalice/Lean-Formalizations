module
public import R564R566.BernoulliCube
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

variable {Y G:Type*} [Fintype Y] [Fintype G] [DecidableEq Y] [DecidableEq G]

def occupiedColumns (ω:Y×G→Bool) : Finset G := (bernSelected ω).image Prod.snd

def chooseRepresentative (ω:Y×G→Bool) (s:occupiedColumns ω) : Y×G :=
  (mem_image.mp s.property).choose

theorem chooseRepresentative_mem (ω:Y×G→Bool) (s:occupiedColumns ω) :
    chooseRepresentative ω s ∈ bernSelected ω :=
  (mem_image.mp s.property).choose_spec.1

theorem chooseRepresentative_snd (ω:Y×G→Bool) (s:occupiedColumns ω) :
    (chooseRepresentative ω s).2=s.val := (mem_image.mp s.property).choose_spec.2

def retainedSample (ω:Y×G→Bool) : Finset (Y×G) := univ.image (chooseRepresentative ω)

theorem retainedSample_subset (ω:Y×G→Bool) : retainedSample ω⊆bernSelected ω := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  exact chooseRepresentative_mem ω s

theorem retainedSample_unique (ω:Y×G→Bool) {a b:Y×G} (ha:a∈retainedSample ω) (hb:b∈retainedSample ω)
    (he:a.2=b.2) : a=b := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  rw [chooseRepresentative_snd,chooseRepresentative_snd] at he
  exact congrArg _ (Subtype.ext he)

def collisionFinset (ω:Y×G→Bool) : Finset (G×Y×Y) :=
  univ.filter fun a=>a.2.1≠a.2.2 ∧ ω (a.2.1,a.1)=true ∧ ω (a.2.2,a.1)=true

theorem collisionFinset_card (ω:Y×G→Bool) : ((collisionFinset ω).card:ℝ)=collisionCost ω := by
  unfold collisionFinset collisionCost
  rw [←Finset.sum_boole]
  -- Product-index sum, with the indicator exactly the two selected atoms.
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro s hs
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro y hy
  apply sum_congr rfl;intro z hz
  by_cases he:y=z
  · simp [he]
  · cases hy':ω (y,s) <;> cases hz':ω (z,s) <;> simp [he,hy',hz',boolReal]

def removedRep (ω:Y×G→Bool) (a:{a // a∈bernSelected ω \ retainedSample ω}) : G×Y×Y :=
    (a.val.2,a.val.1,(chooseRepresentative ω
      ⟨a.val.2,mem_image_of_mem _ (mem_sdiff.mp a.property).1⟩).1)

theorem removedRep_inj (ω:Y×G→Bool) : Function.Injective (removedRep ω) := by
  intro a b he
  apply Subtype.ext
  exact Prod.ext (congrArg (fun v:G×Y×Y=>v.2.1) he) (congrArg Prod.fst he)

theorem removedRep_mem (ω:Y×G→Bool) (a:{a // a∈bernSelected ω \ retainedSample ω}) :
    removedRep ω a∈collisionFinset ω := by
  let s : occupiedColumns ω := ⟨a.val.2,mem_image_of_mem _ (mem_sdiff.mp a.property).1⟩
  have h : a.val.1≠(chooseRepresentative ω s).1 := by
    intro he
    have he' : a.val=chooseRepresentative ω s := Prod.ext he (chooseRepresentative_snd ω s).symm
    exact (mem_sdiff.mp a.property).2 (by rw [he']; exact mem_image.mpr ⟨s,mem_univ _,rfl⟩)
  refine mem_filter.mpr ⟨mem_univ _,h,?_,?_⟩
  · exact (mem_filter.mp (mem_sdiff.mp a.property).1).2
  · have hh := (mem_filter.mp (chooseRepresentative_mem ω s)).2
    change ω ((chooseRepresentative ω s).1,s.val)=true
    rwa [←chooseRepresentative_snd ω s,Prod.mk.eta]

theorem retainedSample_deleted_bound (ω:Y×G→Bool) :
    ((bernSelected ω).card:ℝ)-(retainedSample ω).card ≤ collisionCost ω := by
  classical
  have h := Finset.card_le_card_of_injOn (f:=removedRep ω)
    (s:=(bernSelected ω \ retainedSample ω).attach) (t:=collisionFinset ω)
    (fun a ha=>removedRep_mem ω a)
    (fun a ha b hb he=>removedRep_inj ω he)
  rw [card_attach,card_sdiff_of_subset (retainedSample_subset ω)] at h
  rw [←collisionFinset_card]
  rw [←Nat.cast_sub (card_le_card (retainedSample_subset ω))]
  exact_mod_cast h

theorem retainedSample_cost (ω:Y×G→Bool) (f:Y×G→ℂ) (hf:∀a,‖f a‖ ≤ 1) :
    ‖(∑ a∈bernSelected ω,f a)-(∑ a∈retainedSample ω,f a)‖ ≤ collisionCost ω := by
  classical
  rw [←sum_sdiff (retainedSample_subset ω)]
  simp only [add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ a∈bernSelected ω \ retainedSample ω,‖f a‖) ≤ 
      ∑ a∈bernSelected ω \ retainedSample ω,(1:ℝ) := sum_le_sum fun a ha=>hf a
  refine h.trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (retainedSample_subset ω)]
  have hh := retainedSample_deleted_bound ω
  rw [Nat.cast_sub (card_le_card (retainedSample_subset ω))]
  exact hh

theorem selected_sum (ω:Y×G→Bool) (f:Y×G→ℂ) :
    ∑ a∈bernSelected ω,f a=∑a,(boolReal (ω a):ℂ)*f a := by
  classical
  unfold bernSelected
  rw [sum_filter]
  apply sum_congr rfl; intro a ha
  cases he:ω a <;> simp [boolReal,he]

end PTZ.R564R566
