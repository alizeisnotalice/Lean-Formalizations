module
public import R587.ActualFreeVarianceUniform
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def IndexedFreeFamily (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A):Prop:=
  ∀w:List (I×A),w≠[]→(∀x∈w,x.2∈F x.1 ∧ τ.complexTrace x.2=0)→
  w.IsChain (fun a b=>a.1≠b.1)→τ.complexTrace (w.map Prod.snd).prod=0

def freeProjectionCenter (Q:I→A)(t:ℝ)(i:I):A:=Q i-t•1
def freeProjectionWord (Q:I→A)(t:ℝ)(w:List I):A:=(w.map (freeProjectionCenter Q t)).prod

theorem freeProjectionCenter_star (Q:I→A)(hS:∀i,IsSelfAdjoint (Q i))(t:ℝ)(i:I):
    star (freeProjectionCenter Q t i)=freeProjectionCenter Q t i:=by
  unfold freeProjectionCenter
  rw [star_sub,show star (Q i)=Q i from hS i,star_smul,star_trivial,star_one]

theorem freeProjectionCenter_square (Q:I→A)(hQ:∀i,Q i*Q i=Q i)(t:ℝ)(i:I):
    freeProjectionCenter Q t i*freeProjectionCenter Q t i=
      (1-2*t)•freeProjectionCenter Q t i+(t*(1-t))•1:=by
  unfold freeProjectionCenter
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul,hQ]
  module

theorem freeProjectionWord_cons (Q:I→A)(t:ℝ)(i:I)(w:List I):
    freeProjectionWord Q t (i::w)=freeProjectionCenter Q t i*freeProjectionWord Q t w:=rfl

theorem freeProjectionWord_trace (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (w:List I)(hChain:w.IsChain (·≠·))(hNE:w≠[]):
    τ.complexTrace (freeProjectionWord Q t w)=0:=by
  let v:=w.map (fun i=>(i,freeProjectionCenter Q t i))
  have hV:v≠[]:=by simpa [v] using hNE
  have hR:(∀x∈v,x.2∈F x.1∧τ.complexTrace x.2=0)∧v.IsChain (fun a b=>a.1≠b.1):=by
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
  have H:=hF v hV hR.1 hR.2
  simpa [v,freeProjectionWord,List.map_map,Function.comp_def] using H

theorem freeProjectionWord_adj (Q:I→A)(hS:∀i,IsSelfAdjoint (Q i))(t:ℝ)(w:List I):
    star (freeProjectionWord Q t w)=freeProjectionWord Q t w.reverse:=by
  induction w with
  | nil=>simp [freeProjectionWord]
  | cons i w ih=>
    rw [freeProjectionWord_cons,star_mul,freeProjectionCenter_star Q hS,ih,List.reverse_cons]
    simp [freeProjectionWord]

theorem freeProjectionWord_append (Q:I→A)(t:ℝ)(u v:List I):
    freeProjectionWord Q t (u++v)=freeProjectionWord Q t u*freeProjectionWord Q t v:=by
  simp [freeProjectionWord]

end R587.IndexedProjection
