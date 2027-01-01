module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeFamilyGrouping
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.FreeFamilyPrefix is defined in the literal public mathematical vocabulary.

def padFreeSubalgebras (F:ℕ→StarSubalgebra ℂ A)(n:ℕ)(i:ℕ):StarSubalgebra ℂ A:=
  if i<n then F i else ⊥

def padFreeElements (V:ℕ→A)(n:ℕ)(i:ℕ):A:=if i<n then V i else 1

theorem complexTrace_scalar (τ:ComplexTracialState A)(z:ℂ):τ.complexTrace (algebraMap ℂ A z)=z:=by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,τ.normalized,smul_eq_mul,mul_one]

theorem freeFamily_pad (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    (hf:FreeFamilyPrefix τ F n):FreeFamily τ (padFreeSubalgebras F n):=by
  intro w hne hw
  by_cases hAll:∀x∈w,x.1<n
  · apply hf w hne
    refine ⟨⟨?_,hw.2⟩,hAll⟩
    intro x hx
    have H:=hw.1 x hx
    simpa [padFreeSubalgebras,hAll x hx] using H
  · push_neg at hAll
    obtain ⟨x,hx,hi⟩:=hAll
    have H:=hw.1 x hx
    have hb:x.2∈(⊥:StarSubalgebra ℂ A):=by
      simpa [padFreeSubalgebras,not_lt.mpr hi] using H.1
    obtain ⟨z,hz⟩:=StarSubalgebra.mem_bot.mp hb
    have h₀:z=0:=by rw [←complexTrace_scalar τ z,hz,H.2]
    have hX:x.2=0:=by rw [←hz,h₀,map_zero]
    have hp:freeWordValue w=0:=by
      unfold freeWordValue
      exact List.prod_eq_zero (List.mem_map.mpr ⟨x,hx,hX⟩)
    rw [hp,map_zero]

theorem padFreeProduct_eq (V:ℕ→A)(n:ℕ){j:ℕ}(hj:j≤n):
    freePrefixProduct (padFreeElements V n) j=freePrefixProduct V j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    simp only [freePrefixProduct,ih (j.le_succ.trans hj),padFreeElements,if_pos (lt_of_lt_of_le (Nat.lt_succ_self j) hj)]

theorem padFreeSquare_eq (V:ℕ→A)(n:ℕ){j:ℕ}(hj:j≤n):
    freePrefixSquare (padFreeElements V n) j=freePrefixSquare V j:=by
  simp [freePrefixSquare,padFreeProduct_eq V n hj]

theorem padFreeVariance_sum (τ:RealTracialState A)(V:ℕ→A)(n:ℕ):
    ∑i∈Finset.range n,freeVariance τ (padFreeElements V n) i =
      ∑i∈Finset.range n,freeVariance τ V i:=by
  apply Finset.sum_congr rfl
  intro i hi
  simp [freeVariance,padFreeElements,Finset.mem_range.mp hi]

end R587
