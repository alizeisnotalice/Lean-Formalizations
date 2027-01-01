module
public import R587.ActualCornerJointMomentTransport
public import R587.ActualArbitraryCornerFullLaw
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

def projectionWordExpansion (t:ℝ):List CornerLetter→List (ℝ×List CornerLetter)
  | []=>[(1,[])]
  | .gap::w=>(projectionWordExpansion t w).map (fun a=>(a.1,.gap::a.2))++
      (projectionWordExpansion t w).map (fun a=>(t*a.1,a.2))
  | .haar i b::w=>(projectionWordExpansion t w).map (fun a=>(a.1,.haar i b::a.2))

theorem corner_list_smul_sum {X:Type*}(c:ℝ)(f:X→A)(L:List X):
    c•(L.map f).sum=(L.map (fun x=>c•f x)).sum:=by
  induction L with
  | nil=>simp
  | cons x L ih=>simp [smul_add,ih]

theorem projectionWordExpansion_eval (Q:A)(t:ℝ)(U:ℕ→unitary A)(w:List CornerLetter):
    cornerLetterProd Q U w=
      ((projectionWordExpansion t w).map (fun a=>a.1•cornerLetterProd (Q-t•1) U a.2)).sum:=by
  induction w with
  | nil=>simp [cornerLetterProd,projectionWordExpansion]
  | cons x w ih=>
    cases x
    · let Z:=Q-t•(1:A)
      have hQ:Q=Z+t•1:=by unfold Z;abel
      have H:cornerLetterProd Q U (.gap::w)=Q*cornerLetterProd Q U w:=by simp [cornerLetterProd,cornerLetterValue]
      rw [H,ih]
      change Q*((projectionWordExpansion t w).map (fun a=>a.1•cornerLetterProd Z U a.2)).sum=_
      rw [show Q=Z+t•1 from hQ,add_mul,smul_mul_assoc,one_mul,corner_list_mul_sum,corner_list_smul_sum]
      simp only [projectionWordExpansion,List.map_append,List.map_map,Function.comp_def,List.sum_append,smul_smul,mul_smul_comm]
      congr 1 <;> simp [cornerLetterProd,cornerLetterValue]
    · rename_i i b
      have H:cornerLetterProd Q U (.haar i b::w)=cornerLetterValue Q U (.haar i b)*cornerLetterProd Q U w:=by simp [cornerLetterProd]
      rw [H,ih,corner_list_mul_sum]
      cases b <;> simp only [projectionWordExpansion,List.map_map,Function.comp_def,cornerLetterProd,List.map_cons,List.prod_cons,mul_smul_comm,cornerLetterValue]

/-- All original noncommutative starred monomials in Q,U,U* have the
same moments in any two free models of the same projection trace.
The letter .gap now denotes the uncentered projection Q. -/
theorem actual_raw_corner_joint_moment_transport
    (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (F:ℕ→StarSubalgebra ℂ A)(G:ℕ→StarSubalgebra ℂ B)
    (hF:FreeFamily τ F)(hG:FreeFamily ρ G)(Q:A)(R:B)(t:ℝ)
    (hQ:Q∈F 0)(hR:R∈G 0)
    (htQ:τ.complexTrace Q=t)(htR:ρ.complexTrace R=t)
    (hQQ:Q*Q=Q)(hRR:R*R=R)
    (U:ℕ→unitary A)(V:ℕ→unitary B)
    (hU:∀i,(U i:A)∈F (i+1))(hV:∀i,(V i:B)∈G (i+1))
    (hhU:∀i,TracialHaarUnitary τ (U i))(hhV:∀i,TracialHaarUnitary ρ (V i))
    (w:List CornerLetter):
    τ.complexTrace (cornerLetterProd Q U w)=ρ.complexTrace (cornerLetterProd R V w):=by
  rw [projectionWordExpansion_eval Q t U w,projectionWordExpansion_eval R t V w,
    map_list_sum,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have h1:τ.complexTrace (a.1•cornerLetterProd (Q-t•1) U a.2)=
      a.1•τ.complexTrace (cornerLetterProd (Q-t•1) U a.2):=
    τ.complexTrace.toLinearMap.map_smul_of_tower _ _
  have h2:ρ.complexTrace (a.1•cornerLetterProd (R-t•1) V a.2)=
      a.1•ρ.complexTrace (cornerLetterProd (R-t•1) V a.2):=
    ρ.complexTrace.toLinearMap.map_smul_of_tower _ _
  change τ.complexTrace (a.1•cornerLetterProd (Q-t•1) U a.2)=ρ.complexTrace (a.1•cornerLetterProd (R-t•1) V a.2)
  rw [h1,h2,actual_centered_corner_joint_moment_transport τ ρ F G hF hG Q R t hQ hR htQ htR hQQ hRR U V hU hV hhU hhV]

end R587
