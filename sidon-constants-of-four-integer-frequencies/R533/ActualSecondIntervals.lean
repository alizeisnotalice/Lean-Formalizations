module
public import R533.ActualSecondLocalEstimate

@[expose] public section
namespace R533.Actual
open Real

def realBounds (x a b:ℝ):Prop:=a≤x∧x≤b

theorem realBounds_exact(x:ℝ):realBounds x x x:=⟨le_rfl,le_rfl⟩

theorem realBounds_add {x y a b c d L U:ℝ}(hx:realBounds x a b)(hy:realBounds y c d)
    (hL:L≤a+c)(hU:b+d≤U):realBounds (x+y) L U:=
  ⟨hL.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans hU⟩

theorem realBounds_neg {x a b L U:ℝ}(hx:realBounds x a b)(hL:L≤-b)(hU:-a≤U):realBounds (-x) L U:=
  ⟨hL.trans (neg_le_neg hx.2),(neg_le_neg hx.1).trans hU⟩

theorem realBounds_mul {x y a b c d L U:ℝ}(hx:realBounds x a b)(hy:realBounds y c d)
    (h00:realBounds (a*c) L U)(h01:realBounds (a*d) L U)
    (h10:realBounds (b*c) L U)(h11:realBounds (b*d) L U):
    realBounds (x*y) L U:=by
  have hLinear {u:ℝ}(h0:realBounds (u*c) L U)(h1:realBounds (u*d) L U):realBounds (u*y) L U:=by
    by_cases hu:0≤u
    · exact ⟨h0.1.trans (mul_le_mul_of_nonneg_left hy.1 hu),(mul_le_mul_of_nonneg_left hy.2 hu).trans h1.2⟩
    · have hu':u≤0:=le_of_not_ge hu
      exact ⟨h1.1.trans (mul_le_mul_of_nonpos_left hy.2 hu'),(mul_le_mul_of_nonpos_left hy.1 hu').trans h0.2⟩
  have hA:=hLinear h00 h01
  have hB:=hLinear h10 h11
  by_cases hy0:0≤y
  · exact ⟨hA.1.trans (mul_le_mul_of_nonneg_right hx.1 hy0),(mul_le_mul_of_nonneg_right hx.2 hy0).trans hB.2⟩
  · have hy0':y≤0:=le_of_not_ge hy0
    exact ⟨hB.1.trans (mul_le_mul_of_nonpos_right hx.2 hy0'),(mul_le_mul_of_nonpos_right hx.1 hy0').trans hA.2⟩

theorem realBounds_inv {y c d L U:ℝ}(hy:realBounds y c d)(hc:0<c)
    (hL:L≤1/d)(hU:1/c≤U):realBounds (1/y) L U:=by
  have hy':0<y:=hc.trans_le hy.1
  have hd:0<d:=hy'.trans_le hy.2
  exact ⟨hL.trans (one_div_le_one_div_of_le hy' hy.2),(one_div_le_one_div_of_le hc hy.1).trans hU⟩

theorem realBounds_div {x y a b c d l u L U:ℝ}(hx:realBounds x a b)(hy:realBounds y c d)
    (hc:0<c)(hl:l≤1/d)(hu:1/c≤u)
    (h00:realBounds (a*l) L U)(h01:realBounds (a*u) L U)
    (h10:realBounds (b*l) L U)(h11:realBounds (b*u) L U):
    realBounds (x/y) L U:=by
  have h:=realBounds_mul hx (realBounds_inv hy hc hl hu) h00 h01 h10 h11
  simpa[div_eq_mul_inv] using h

theorem realBounds_sqrt {x a b L U:ℝ}(h:realBounds x a b)(ha:0≤a)
    (hL:0≤L)(hU:0≤U)(hl:L^2≤a)(hu:b≤U^2):realBounds (Real.sqrt x) L U:=by
  have hx:0≤x:=ha.trans h.1
  exact ⟨le_of_sq_le_sq (by rw[Real.sq_sqrt hx];exact hl.trans h.1) (Real.sqrt_nonneg _),
    le_of_sq_le_sq (by rw[Real.sq_sqrt hx];exact h.2.trans hu) hU⟩

theorem realBounds_lt {x a b c:ℝ}(h:realBounds x a b)(hc:b<c):x<c:=h.2.trans_lt hc
theorem realBounds_gt {x a b c:ℝ}(h:realBounds x a b)(hc:c<a):c<x:=hc.trans_le h.1

end R533.Actual
