module
public import R532.ActualABCStrongTheorem
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ:Type*}
theorem abc_image_card_lower (I:Finset ι)(f:ι→κ){m:ℝ}
    (hFib:∀y∈I.image f,((I.filter (fun x=>f x=y)).card:ℝ) ≤ m):
    (I.card:ℝ) ≤ m*((I.image f).card:ℝ):=by
  rw[Finset.card_eq_sum_card_image f I,Nat.cast_sum]
  calc
    _ ≤ ∑y∈I.image f,m:=Finset.sum_le_sum hFib
    _=_:=by simp[nsmul_eq_mul,mul_comm]

theorem abc_image_filter_upper (I:Finset ι)(f:ι→κ)(P:κ→Prop)(Q:ι→Prop)
    (h:∀x∈I,P (f x)→Q x):
    ((I.image f).filter P).card ≤ (I.filter Q).card:=by
  have hS:((I.image f).filter P)⊆(I.filter Q).image f:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,h z hz (Finset.mem_filter.mp hy).2⟩,rfl⟩
  exact (Finset.card_le_card hS).trans Finset.card_image_le

theorem abc_image_filter_lower (I:Finset ι)(f:ι→κ)(P:κ→Prop){m:ℝ}
    (hFib:∀y∈I.image f,((I.filter (fun x=>f x=y)).card:ℝ) ≤ m):
    ((I.filter (fun x=>P (f x))).card:ℝ) ≤ m*(((I.image f).filter P).card:ℝ):=by
  have hEq:((I.filter (fun x=>P (f x))).image f)=(I.image f).filter P:=by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hy).1
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,(Finset.mem_filter.mp hy).2⟩)
  rw[←hEq]
  apply abc_image_card_lower
  intro y hy
  have hS:(I.filter (fun x=>P (f x))).filter (fun x=>f x=y)⊆I.filter (fun x=>f x=y):=by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩
  have hY:y∈I.image f:=(Finset.image_subset_image (Finset.filter_subset _ _)) hy
  exact (by exact_mod_cast Finset.card_le_card hS:(((I.filter (fun x=>P (f x))).filter (fun x=>f x=y)).card:ℝ) ≤ (I.filter (fun x=>f x=y)).card).trans (hFib y hY)

theorem abc_finset_pigeonhole (I:Finset ι)(J:Finset κ)(f:ι→κ)(hJ:J.Nonempty)
    (hF:∀i∈I,f i∈J):
    ∃j∈J,(I.card:ℝ)/(J.card:ℝ) ≤ ((I.filter (fun i=>f i=j)).card:ℝ):=by
  have hS:(I.card:ℝ)=∑j∈J,((I.filter (fun i=>f i=j)).card:ℝ):=by
    have H:=Finset.card_biUnion (s:=J) (t:=fun j=>I.filter (fun i=>f i=j))
      (by intro a ha b hb hne;apply Finset.disjoint_left.mpr;intro i hi hj;exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    have he:J.biUnion (fun j=>I.filter (fun i=>f i=j))=I:=by
      ext i;constructor
      · intro hi;obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp hi;exact (Finset.mem_filter.mp hi).1
      · intro hi;exact Finset.mem_biUnion.mpr ⟨f i,hF i hi,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    rw[he] at H;exact_mod_cast H
  by_contra hn
  push_neg at hn
  have H:=Finset.sum_lt_sum_of_nonempty hJ hn
  simp only[Finset.sum_const,nsmul_eq_mul,←hS] at H
  have hp:0<(J.card:ℝ):=by exact_mod_cast hJ.card_pos
  have he:(J.card:ℝ)*((I.card:ℝ)/J.card)=I.card:=by field_simp
  rw[he] at H
  exact lt_irrefl _ H
end
end R532.OS29
