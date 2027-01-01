module
public import R587.ActualFreeVarianceUniform
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeProjectionCenter (Q:ℕ→A)(t:ℝ)(i:ℕ):A:=Q i-t•1
def freeProjectionWord (Q:ℕ→A)(t:ℝ)(w:List ℕ):A:=(w.map (freeProjectionCenter Q t)).prod

theorem freeProjectionCenter_star (Q:ℕ→A)(hS:∀i,IsSelfAdjoint (Q i))(t:ℝ)(i:ℕ):
    star (freeProjectionCenter Q t i)=freeProjectionCenter Q t i:=by
  unfold freeProjectionCenter
  rw [star_sub,show star (Q i)=Q i from hS i,star_smul,star_trivial,star_one]

theorem freeProjectionCenter_square (Q:ℕ→A)(hQ:∀i,Q i*Q i=Q i)(t:ℝ)(i:ℕ):
    freeProjectionCenter Q t i*freeProjectionCenter Q t i=
      (1-2*t)•freeProjectionCenter Q t i+(t*(1-t))•1:=by
  unfold freeProjectionCenter
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul,hQ]
  module

theorem freeProjectionWord_cons (Q:ℕ→A)(t:ℝ)(i:ℕ)(w:List ℕ):
    freeProjectionWord Q t (i::w)=freeProjectionCenter Q t i*freeProjectionWord Q t w:=rfl

theorem freeProjectionWord_trace (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:ℕ→A)(hMem:∀i,Q i∈F i){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (w:List ℕ)(hChain:w.IsChain (·≠·))(hNE:w≠[]):
    τ.complexTrace (freeProjectionWord Q t w)=0:=by
  let v:=w.map (fun i=>(i,freeProjectionCenter Q t i))
  have hV:v≠[]:=by simpa [v] using hNE
  have hR:freeReducedWord τ F v:=by
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
      change freeProjectionCenter Q t i∈F i ∧ τ.complexTrace (freeProjectionCenter Q t i)=0
      constructor
      · exact (F i).sub_mem (hMem i) ((F i).smul_mem (F i).one_mem t)
      · unfold freeProjectionCenter
        rw [map_sub]
        have H:τ.complexTrace (t•(1:A))=t•τ.complexTrace (1:A):=τ.complexTrace.toLinearMap.map_smul_of_tower t (1:A)
        rw [H,τ.normalized,hTr]
        simp [Complex.real_smul]
    · simpa [v,List.isChain_map] using hChain
  have H:=hF v hV hR
  simpa [v,freeWordValue,freeProjectionWord,List.map_map,Function.comp_def] using H

theorem freeProjectionWord_adj (Q:ℕ→A)(hS:∀i,IsSelfAdjoint (Q i))(t:ℝ)(w:List ℕ):
    star (freeProjectionWord Q t w)=freeProjectionWord Q t w.reverse:=by
  induction w with
  | nil=>simp [freeProjectionWord]
  | cons i w ih=>
    rw [freeProjectionWord_cons,star_mul,freeProjectionCenter_star Q hS,ih,List.reverse_cons]
    simp [freeProjectionWord]

theorem freeProjectionWord_append (Q:ℕ→A)(t:ℝ)(u v:List ℕ):
    freeProjectionWord Q t (u++v)=freeProjectionWord Q t u*freeProjectionWord Q t v:=by
  simp [freeProjectionWord]

end R587
