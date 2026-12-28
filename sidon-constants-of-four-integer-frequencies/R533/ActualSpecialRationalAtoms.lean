module
public import R533.ActualSpecialChordCells

@[expose] public section
namespace R533.Actual
open Complex Finset
open scoped BigOperators

def rcSpecialTarget(s t v:ℚ):Fin 4→RationalComplex:=![(1,0),rcCircle t,(-1,0),(-s*(rcCircle v).1,-s*(rcCircle v).2)]

theorem rcSpecialTarget_cast(s t v:ℚ)(i:Fin 4):rcCast (rcSpecialTarget s t v i)=specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i:=by
  fin_cases i
  · simp[rcCast,rcSpecialTarget,specialDualTarget]
  · exact rcCircle_cast _
  · simp[rcCast,rcSpecialTarget,specialDualTarget]
  · simp[rcSpecialTarget,specialDualTarget,←rcCircle_cast,rcCast]
    ring

def specialVertexCost(L:List RationalAtom)(n:Fin 4→ℕ)(s t v:ℚ):ℚ:=
  (L.map RationalAtom.cost).sum+∑i,rcAbs (rcSpecialTarget s t v i-atomMoment L (n i))

theorem rational_special_vertex_bound (L:List RationalAtom)(n:Fin 4→ℕ)(hn:Function.Injective n)
    (s t v C:ℚ)(hValid:L.all RationalAtom.valid=true)(hCost:specialVertexCost L n s t v≤C):
    dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ)) (C:ℝ):=by
  have hA(i:Fin L.length):(L.get i).valid=true:=
    (List.all_eq_true.mp hValid) _ (List.get_mem L i)
  let V:Fin 4→ℂ:=fun j=>∑i:Fin L.length,rcCast (L.get i).weight*(rcCast (L.get i).node)^(n j)
  let W:ℝ:=((L.map RationalAtom.cost).sum:ℚ)
  let E:ℝ:=(∑i,rcAbs (rcSpecialTarget s t v i-atomMoment L (n i)):ℚ)
  have hW:∑i:Fin L.length,‖rcCast (L.get i).weight‖≤W:=by
    unfold W
    rw[list_sum_get]
    push_cast
    exact Finset.sum_le_sum fun i _=>atom_weight_norm (hA i)
  have hB:dualBound (fun i=>(n i:ℤ)) V W:=dualBound_atomic n _ _ (fun i=>atom_node_norm (hA i)) W hW
  have hE0:0≤E:=by
    unfold E
    push_cast
    exact Finset.sum_nonneg fun _ _=>by unfold rcAbs;push_cast;positivity
  have hE:∑i,‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i-V i‖^2≤E^2:=by
    have hEach(i:Fin 4):‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i-V i‖≤
        (rcAbs (rcSpecialTarget s t v i-atomMoment L (n i)):ℝ):=by
      rw[←rcSpecialTarget_cast,show V i=rcCast (atomMoment L (n i)) from (atomMoment_cast _ _).symm,←rcCast_sub]
      exact rcCast_norm_le _
    rw[Fin.sum_univ_four]
    have hS:‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 0-V 0‖+
        ‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 1-V 1‖+
        ‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 2-V 2‖+
        ‖specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 3-V 3‖≤E:=by
      unfold E
      rw[Fin.sum_univ_four]
      push_cast
      linarith[hEach 0,hEach 1,hEach 2,hEach 3]
    nlinarith [norm_nonneg (specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 0-V 0),
      norm_nonneg (specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 1-V 1),
      norm_nonneg (specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 2-V 2),
      norm_nonneg (specialDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 3-V 3)]
  have H:=dualBound_error _ (fun i j h=>hn (Int.ofNat_inj.mp h)) _ _ hB hE hE0
  intro a M hP
  have hC:W+E≤(C:ℝ):=by unfold W E;exact_mod_cast hCost
  exact (H a M hP).trans (mul_le_mul_of_nonneg_right hC ((norm_nonneg _).trans (hP 1 norm_one)))
end R533.Actual
