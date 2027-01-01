module
public import R587.ActualFreeProjectionTraceEnergy
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeProjectionReducedSet (Q:ℕ→A)(t:ℝ)(k:ℕ):Set A:=
  {x|∃w:List ℕ,w.IsChain (·≠·) ∧ (∀i∈w,i<k) ∧ freeProjectionWord Q t w=x}

def freeProjectionSpan (Q:ℕ→A)(t:ℝ)(k:ℕ):Submodule ℂ A:=
  Submodule.span ℂ (freeProjectionReducedSet Q t k)

theorem freeProjectionSpan_word (Q:ℕ→A)(t:ℝ)(k:ℕ)(w:List ℕ)(hw:w.IsChain (·≠·))(hK:∀i∈w,i<k):
    freeProjectionWord Q t w∈freeProjectionSpan Q t k:=Submodule.subset_span ⟨w,hw,hK,rfl⟩

theorem freeProjectionSpan_center_mul_word (Q:ℕ→A)(hQ:∀i,Q i*Q i=Q i)(t:ℝ)(k:ℕ)
    {i:ℕ}(hi:i<k)(w:List ℕ)(hw:w.IsChain (·≠·))(hK:∀j∈w,j<k):
    freeProjectionCenter Q t i*freeProjectionWord Q t w∈freeProjectionSpan Q t k:=by
  cases w with
  | nil=>simpa only [freeProjectionWord_cons] using freeProjectionSpan_word Q t k [i] (List.isChain_singleton _) (by simpa)
  | cons j w=>
    by_cases hij:i=j
    · subst j
      rw [freeProjectionWord_cons,←mul_assoc,freeProjectionCenter_square Q hQ,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
      apply (freeProjectionSpan Q t k).add_mem
      · rw [←freeProjectionWord_cons]
        exact (freeProjectionSpan Q t k).smul_mem _ (freeProjectionSpan_word Q t k (i::w) hw hK)
      · exact (freeProjectionSpan Q t k).smul_mem _ (freeProjectionSpan_word Q t k w hw.tail (fun j hj=>hK j (by simp [hj])))
    · rw [←freeProjectionWord_cons]
      exact freeProjectionSpan_word Q t k (i::j::w) (List.isChain_cons_cons.mpr ⟨hij,hw⟩) (by intro l hl;rcases List.mem_cons.mp hl with rfl|hl;exact hi;exact hK l hl)

theorem freeProjectionSpan_left_mul (Q:ℕ→A)(hQ:∀i,Q i*Q i=Q i)(t:ℝ)(k:ℕ)
    {i:ℕ}(hi:i<k){x:A}(hx:x∈freeProjectionSpan Q t k):
    Q i*x∈freeProjectionSpan Q t k:=by
  change x∈Submodule.span ℂ (freeProjectionReducedSet Q t k) at hx
  induction hx using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨w,hw,hK,rfl⟩:=hx
    have he:Q i=freeProjectionCenter Q t i+t•1:=by unfold freeProjectionCenter;abel
    rw [he,add_mul,smul_mul_assoc,one_mul]
    exact (freeProjectionSpan Q t k).add_mem (freeProjectionSpan_center_mul_word Q hQ t k hi w hw hK)
      ((freeProjectionSpan Q t k).smul_mem _ (freeProjectionSpan_word Q t k w hw hK))
  | zero=>simp
  | add x y hx hy ihx ihy=>rw [mul_add];exact (freeProjectionSpan Q t k).add_mem ihx ihy
  | smul c x hx ih=>rw [mul_smul_comm];exact (freeProjectionSpan Q t k).smul_mem _ ih

theorem freeProjectionSpan_sum_pow (Q:ℕ→A)(hQ:∀i,Q i*Q i=Q i)(t:ℝ)(k:ℕ)(m:ℕ):
    (∑ i∈Finset.range k,Q i)^m∈freeProjectionSpan Q t k:=by
  induction m with
  | zero=>rw [pow_zero];exact freeProjectionSpan_word Q t k [] (by simp) (by simp)
  | succ m ih=>
    rw [pow_succ',Finset.sum_mul]
    apply (freeProjectionSpan Q t k).sum_mem
    intro i hi
    exact freeProjectionSpan_left_mul Q hQ t k (Finset.mem_range.mp hi) ih

end R587
