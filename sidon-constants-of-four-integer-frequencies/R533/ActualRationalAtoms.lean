module
public import R533.ActualDualNormalization

@[expose] public section
namespace R533.Actual
open Complex Finset
open scoped BigOperators
abbrev RationalComplex := ℚ × ℚ

def rcMul (z w:RationalComplex):RationalComplex:=(z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

def rcPow (z:RationalComplex):ℕ→RationalComplex
  | 0=>(1,0)
  | n+1=>rcMul (rcPow z n) z

def rcCast (z:RationalComplex):ℂ:=(z.1:ℂ)+(z.2:ℂ)*Complex.I

theorem rcCast_add(z w:RationalComplex):rcCast (z+w)=rcCast z+rcCast w:=by
  unfold rcCast
  simp
  ring

theorem rcCast_sub(z w:RationalComplex):rcCast (z-w)=rcCast z-rcCast w:=by
  unfold rcCast
  simp
  ring

theorem rcCast_mul(z w:RationalComplex):rcCast (rcMul z w)=rcCast z*rcCast w:=by
  unfold rcCast rcMul
  push_cast
  linear_combination -((z.2:ℂ)*(w.2:ℂ))*Complex.I_sq

theorem rcCast_pow(z:RationalComplex)(n:ℕ):rcCast (rcPow z n)=(rcCast z)^n:=by
  induction n with
  | zero=>simp[rcPow,rcCast]
  | succ n h=>rw[rcPow,rcCast_mul,h,pow_succ]

theorem rcCast_sum {ι:Type*}(s:Finset ι)(f:ι→RationalComplex):rcCast (∑i∈s,f i)=∑i∈s,rcCast (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp[rcCast]
  | insert i s hi ih=>rw[Finset.sum_insert hi,Finset.sum_insert hi,rcCast_add,ih]

def rcAbs (z:RationalComplex):ℚ:=|z.1|+|z.2|

theorem rcCast_norm_le(z:RationalComplex):‖rcCast z‖≤(rcAbs z:ℝ):=by
  unfold rcCast rcAbs
  apply (norm_add_le _ _).trans
  simp[norm_mul,Complex.norm_ratCast,Real.norm_eq_abs]

structure RationalAtom where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  upper : ℤ
  deriving DecidableEq, Repr

def atomD:ℤ:=100000000

def RationalAtom.node (a:RationalAtom):RationalComplex:=((a.x:ℚ)/atomD,(a.y:ℚ)/atomD)

def RationalAtom.weight (a:RationalAtom):RationalComplex:=((a.a:ℚ)/atomD,(a.b:ℚ)/atomD)

def RationalAtom.cost (a:RationalAtom):ℚ:=(a.upper:ℚ)/atomD

def RationalAtom.valid (a:RationalAtom):Bool:=
  decide (a.x^2+a.y^2≤atomD^2∧a.a^2+a.b^2≤a.upper^2∧0≤a.upper)

theorem atom_node_norm {a:RationalAtom}(h:a.valid=true):‖rcCast a.node‖≤1:=by
  have H:=of_decide_eq_true h
  change a.x^2+a.y^2≤atomD^2∧a.a^2+a.b^2≤a.upper^2∧0≤a.upper at H
  have H':(a.x:ℝ)^2+(a.y:ℝ)^2≤(atomD:ℝ)^2:=by exact_mod_cast H.1
  apply le_of_sq_le_sq _ (by norm_num)
  rw[Complex.sq_norm,Complex.normSq_apply]
  unfold rcCast RationalAtom.node
  simp[Complex.mul_re,Complex.mul_im]
  push_cast
  norm_num[atomD] at *
  nlinarith

theorem atom_weight_norm {a:RationalAtom}(h:a.valid=true):‖rcCast a.weight‖≤(a.cost:ℝ):=by
  have H:=of_decide_eq_true h
  change a.x^2+a.y^2≤atomD^2∧a.a^2+a.b^2≤a.upper^2∧0≤a.upper at H
  have H':(a.a:ℝ)^2+(a.b:ℝ)^2≤(a.upper:ℝ)^2:=by exact_mod_cast H.2.1
  have H0:0≤(a.upper:ℝ):=by exact_mod_cast H.2.2
  apply le_of_sq_le_sq _ (by unfold RationalAtom.cost;exact_mod_cast div_nonneg (show 0≤(a.upper:ℚ) by exact_mod_cast H.2.2) (show 0≤(atomD:ℚ) by norm_num[atomD]))
  rw[Complex.sq_norm,Complex.normSq_apply]
  unfold rcCast RationalAtom.weight RationalAtom.cost
  simp[Complex.mul_re,Complex.mul_im]
  push_cast
  norm_num[atomD] at *
  nlinarith

def rcCircle(t:ℚ):RationalComplex:=((1-t^2)/(1+t^2),2*t/(1+t^2))

theorem rcCircle_cast(t:ℚ):rcCast (rcCircle t)=circleRational (t:ℝ):=by
  unfold rcCast rcCircle circleRational
  push_cast
  apply (eq_div_iff (circleDen_ne_zero _)).2
  unfold circleDen
  have H: (1+(t:ℂ)^2)≠0:=by
    have H:(0:ℝ)<1+(t:ℝ)^2:=by positivity
    exact_mod_cast H.ne'
  field_simp
  linear_combination (-2*(t:ℂ)^2)*Complex.I_sq

def rcTarget(s t v:ℚ):Fin 4→RationalComplex:=![ (1,0),rcCircle t, (s*(rcCircle v).1,s*(rcCircle v).2),(1,0)]

theorem rcTarget_cast(s t v:ℚ)(i:Fin 4):rcCast (rcTarget s t v i)=normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i:=by
  fin_cases i
  · simp[rcCast,rcTarget,normalDualTarget]
  · exact rcCircle_cast _
  · simp[rcTarget,normalDualTarget,←rcCircle_cast,rcCast]
    ring
  · simp[rcCast,rcTarget,normalDualTarget]

def atomMoment(L:List RationalAtom)(n:ℕ):RationalComplex:=
  (L.map (fun a=>rcMul a.weight (rcPow a.node n))).sum

def vertexCost(L:List RationalAtom)(n:Fin 4→ℕ)(s t v:ℚ):ℚ:=
  (L.map RationalAtom.cost).sum+∑i,rcAbs (rcTarget s t v i-atomMoment L (n i))

theorem list_sum_get {A B:Type*}[AddCommMonoid B](L:List A)(f:A→B):
    (L.map f).sum=∑i:Fin L.length,f (L.get i):=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    simp only[List.map_cons,List.sum_cons,List.length_cons,Fin.sum_univ_succ]
    change f a + (L.map f).sum = f a + ∑i:Fin L.length,f (L.get i)
    rw[ih]

theorem atomMoment_cast(L:List RationalAtom)(n:ℕ):
    rcCast (atomMoment L n)=∑i:Fin L.length,rcCast (L.get i).weight*(rcCast (L.get i).node)^n:=by
  rw[atomMoment,list_sum_get,rcCast_sum]
  simp[rcCast_mul,rcCast_pow]

theorem rational_vertex_bound (L:List RationalAtom)(n:Fin 4→ℕ)(hn:Function.Injective n)
    (s t v C:ℚ)(hValid:L.all RationalAtom.valid=true)(hCost:vertexCost L n s t v≤C):
    dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ)) (C:ℝ):=by
  have hA(i:Fin L.length):(L.get i).valid=true:=
    (List.all_eq_true.mp hValid) _ (List.get_mem L i)
  let V:Fin 4→ℂ:=fun j=>∑i:Fin L.length,rcCast (L.get i).weight*(rcCast (L.get i).node)^(n j)
  let W:ℝ:=((L.map RationalAtom.cost).sum:ℚ)
  let E:ℝ:=(∑i,rcAbs (rcTarget s t v i-atomMoment L (n i)):ℚ)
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
  have hE:∑i,‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i-V i‖^2≤E^2:=by
    have hEach(i:Fin 4):‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) i-V i‖≤
        (rcAbs (rcTarget s t v i-atomMoment L (n i)):ℝ):=by
      rw[←rcTarget_cast,show V i=rcCast (atomMoment L (n i)) from (atomMoment_cast _ _).symm,←rcCast_sub]
      exact rcCast_norm_le _
    rw[Fin.sum_univ_four]
    have hS:‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 0-V 0‖+
        ‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 1-V 1‖+
        ‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 2-V 2‖+
        ‖normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 3-V 3‖≤E:=by
      unfold E
      rw[Fin.sum_univ_four]
      push_cast
      linarith[hEach 0,hEach 1,hEach 2,hEach 3]
    nlinarith [norm_nonneg (normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 0-V 0),
      norm_nonneg (normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 1-V 1),
      norm_nonneg (normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 2-V 2),
      norm_nonneg (normalDualTarget (s:ℂ) (t:ℝ) (v:ℝ) 3-V 3)]
  have H:=dualBound_error _ (fun i j h=>hn (Int.ofNat_inj.mp h)) _ _ hB hE hE0
  intro a M hP
  have hC:W+E≤(C:ℝ):=by unfold W E;exact_mod_cast hCost
  exact (H a M hP).trans (mul_le_mul_of_nonneg_right hC ((norm_nonneg _).trans (hP 1 norm_one)))
end R533.Actual
