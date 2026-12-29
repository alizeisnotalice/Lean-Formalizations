module
public import R532.ActualWWTranslateRelative
public import R532.ActualRWTubeletCoordinates

@[expose] public section
namespace R532
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwShiftPoint (δ:ℝ)(q:ℤ×ℤ)(x:ℝ×ℝ):ℝ×ℝ:=
  ((x.1+δ*q.1)/2,(x.2+δ*q.2)/2)

def wwShiftParameter (δ:ℝ)(q:ℤ×ℤ)(v:ℝ×ℝ):ℝ×ℝ:=
  (v.1,(v.2+δ*q.2-v.1*δ*q.1)/2)

def wwUnshiftParameter (δ:ℝ)(q:ℤ×ℤ)(v:ℝ×ℝ):ℝ×ℝ:=
  (v.1,2*v.2-δ*q.2+v.1*δ*q.1)

theorem wwUnshift_shiftParameter (δ:ℝ)(q:ℤ×ℤ)(v:ℝ×ℝ):
    wwUnshiftParameter δ q (wwShiftParameter δ q v)=v:=by
  apply Prod.ext
  · rfl
  · simp only [wwUnshiftParameter,wwShiftParameter];ring

theorem wwShiftPoint_cell {δ:ℝ}(hδ:0 < δ)(q:ℤ×ℤ){p:ℤ×ℤ}{x:ℝ×ℝ}
    (hx:x∈rwCell δ p):
    wwShiftPoint δ q x ∈ rwCell (δ/2) (p+q):=by
  simp only [wwShiftPoint,rwCell,Set.mem_prod,Set.mem_Ico,Prod.fst_add,Prod.snd_add,Int.cast_add] at hx ⊢
  constructor<;>constructor<;>nlinarith [hx.1.1,hx.1.2,hx.2.1,hx.2.2]

theorem wwShiftParameter_line (δ:ℝ)(q:ℤ×ℤ){x v:ℝ×ℝ}(h:x.2=v.1*x.1+v.2):
    (wwShiftPoint δ q x).2=(wwShiftParameter δ q v).1*(wwShiftPoint δ q x).1+(wwShiftParameter δ q v).2:=by
  simp only [wwShiftPoint,wwShiftParameter,h];ring

theorem wwShiftParameter_coord_bound {δ:ℝ}{q:ℤ×ℤ}(hq:|δ*q.1|≤1)(u v:ℝ×ℝ):
    |(wwShiftParameter δ q u).1-(wwShiftParameter δ q v).1|+
      |(wwShiftParameter δ q u).2-(wwShiftParameter δ q v).2|
       ≤ (3/2:ℝ)*|u.1-v.1|+(1/2:ℝ)*|u.2-v.2|:=by
  have H:(wwShiftParameter δ q u).2-(wwShiftParameter δ q v).2=
      ((u.2-v.2)-(u.1-v.1)*(δ*q.1))/2:=by simp only [wwShiftParameter];ring
  rw [H,abs_div,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
  have h1: |(u.1-v.1)*(δ*q.1)|≤|u.1-v.1|:=by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  change |u.1-v.1|+|u.2-v.2-(u.1-v.1)*(δ*q.1)|/2≤_
  have h2:|u.2-v.2-(u.1-v.1)*(δ*q.1)|≤|u.2-v.2|+|(u.1-v.1)*(δ*q.1)|:=by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (u.2-v.2) 0 ((u.1-v.1)*(δ*q.1))
  linarith

theorem wwUnshiftParameter_coord_bound {δ:ℝ}{q:ℤ×ℤ}(hq:|δ*q.1|≤1)(u v:ℝ×ℝ):
    |(wwUnshiftParameter δ q u).1-(wwUnshiftParameter δ q v).1|+
      |(wwUnshiftParameter δ q u).2-(wwUnshiftParameter δ q v).2|
       ≤ 2*|u.1-v.1|+2*|u.2-v.2|:=by
  have H:(wwUnshiftParameter δ q u).2-(wwUnshiftParameter δ q v).2=
      2*(u.2-v.2)+(u.1-v.1)*(δ*q.1):=by simp only [wwUnshiftParameter];ring
  rw [H]
  have h1: |(u.1-v.1)*(δ*q.1)|≤|u.1-v.1|:=by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h2:=abs_add_le (2*(u.2-v.2)) ((u.1-v.1)*(δ*q.1))
  rw [abs_mul (2:ℝ),abs_of_pos (show 0 < (2:ℝ) by norm_num)] at h2
  change |u.1-v.1|+|2*(u.2-v.2)+(u.1-v.1)*(δ*q.1)|≤_
  linarith

/-- True geometric incidence under a translated point followed by a
factor-two zoom down. The transformed parameter is rounded to its own
actual finer half-open cell. -/
theorem ww_actual_shift_incidence {δ:ℝ}(hδ:0 < δ)(q:ℤ×ℤ){p t:ℤ×ℤ}
    (h:rwIncident δ p t):
    ∃v∈rwCell δ t,rwIncident (δ/2) (p+q) (rwFloorCell (δ/2) (wwShiftParameter δ q v)):=by
  obtain ⟨z,⟨x,hx,rfl⟩,v,hv,hLine⟩:=h
  exact ⟨v,hv,rwComplexPoint (wwShiftPoint δ q x),⟨wwShiftPoint δ q x,wwShiftPoint_cell hδ q hx,rfl⟩,
    wwShiftParameter δ q v,rwFloorCell_member (by positivity) _,wwShiftParameter_line δ q hLine⟩

theorem wwShiftParameter_norm_bound {δ:ℝ}{q:ℤ×ℤ}(hq:|δ*q.1|≤1)(u v:ℝ×ℝ):
    dist (rwComplexPoint (wwShiftParameter δ q u)) (rwComplexPoint (wwShiftParameter δ q v)) ≤
      (3/2:ℝ)*|u.1-v.1|+(1/2:ℝ)*|u.2-v.2|:=by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (wwShiftParameter_coord_bound hq u v)

theorem wwUnshiftParameter_norm_bound {δ:ℝ}{q:ℤ×ℤ}(hq:|δ*q.1|≤1)(u v:ℝ×ℝ):
    dist (rwComplexPoint (wwUnshiftParameter δ q u)) (rwComplexPoint (wwUnshiftParameter δ q v)) ≤
      2*|u.1-v.1|+2*|u.2-v.2|:=by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (wwUnshiftParameter_coord_bound hq u v)

end
end R532
