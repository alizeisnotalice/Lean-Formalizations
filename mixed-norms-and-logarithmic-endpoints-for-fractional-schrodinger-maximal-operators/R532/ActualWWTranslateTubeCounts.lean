module
public import R532.ActualWWTranslateAffine

@[expose] public section
namespace R532
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def wwShiftTube (δ:ℝ)(q:ℤ×ℤ)(v:ℝ×ℝ):ℤ×ℤ:=
  rwFloorCell (δ/2) (wwShiftParameter δ q v)

def wwCellWindow (w:ℝ)(J:ℕ)(z:ℂ):Finset (ℤ×ℤ):=
  (Finset.Ico (⌊z.re/w⌋-(J:ℤ)-1) (⌊z.re/w⌋+(J:ℤ)+2)) ×ˢ
    (Finset.Ico (⌊z.im/w⌋-(J:ℤ)-1) (⌊z.im/w⌋+(J:ℤ)+2))

theorem wwCellWindow_card (w:ℝ)(J:ℕ)(z:ℂ):
    (wwCellWindow w J z).card=(2*J+3)^2:=by
  rw [wwCellWindow,Finset.card_product,Int.card_Ico,Int.card_Ico]
  have h1:⌊z.re/w⌋+(J:ℤ)+2-(⌊z.re/w⌋-(J:ℤ)-1)=((2*J+3:ℕ):ℤ):=by push_cast;ring
  have h2:⌊z.im/w⌋+(J:ℤ)+2-(⌊z.im/w⌋-(J:ℤ)-1)=((2*J+3:ℕ):ℤ):=by push_cast;ring
  rw [h1,h2,Int.toNat_natCast,pow_two]

theorem wwCellWindow_mem {w r:ℝ}(hw:0 < w){J:ℕ}(hr:r≤J*w){z:ℂ}{v:ℝ×ℝ}{a:ℤ×ℤ}
    (hv:v∈rwCell w a)(h:dist (rwComplexPoint v) z < r):
    a∈wwCellWindow w J z:=by
  have hD:‖rwComplexPoint v-z‖ < r:=by simpa only [dist_eq_norm] using h
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr (rwGridMeeting_coordinate hw hr hv.1
    ((Complex.abs_re_le_norm _).trans_lt hD)),Finset.mem_Ico.mpr (rwGridMeeting_coordinate hw hr hv.2
    ((Complex.abs_im_le_norm _).trans_lt hD))⟩

def wwShiftTubeEnvelope (δ:ℝ)(q t:ℤ×ℤ):Finset (ℤ×ℤ):=
  wwCellWindow (δ/2) 4 (rwComplexPoint (wwShiftParameter δ q (δ*t.1,δ*t.2)))

theorem wwShiftTubeEnvelope_card (δ:ℝ)(q t:ℤ×ℤ):
    (wwShiftTubeEnvelope δ q t).card=121:=by
  rw [wwShiftTubeEnvelope,wwCellWindow_card];norm_num

/-- For every original tube cell, all actual transformed parameter
points lie in at most 121 fine cells, uniformly in the retained point
and the choice of actual incident witness. -/
theorem wwShiftTube_mem_envelope {δ:ℝ}(hδ:0 < δ){q:ℤ×ℤ}(hq:|δ*q.1|≤1){t:ℤ×ℤ}{v:ℝ×ℝ}
    (hv:v∈rwCell δ t):
    wwShiftTube δ q v∈wwShiftTubeEnvelope δ q t:=by
  have hC:=rwCell_coordinate_close hv (rwCell_lower_mem hδ t)
  have hD:=wwShiftParameter_norm_bound hq v (δ*t.1,δ*t.2)
  change dist (rwComplexPoint (wwShiftParameter δ q v)) _ ≤
      3/2*|v.1-δ*t.1|+1/2*|v.2-δ*t.2| at hD
  have hLt:dist (rwComplexPoint (wwShiftParameter δ q v))
    (rwComplexPoint (wwShiftParameter δ q (δ*t.1,δ*t.2))) < 2*δ:=by
    linarith [hC.1,hC.2]
  exact wwCellWindow_mem (by positivity) (show 2*δ≤(4:ℕ)*(δ/2) by push_cast;linarith)
    (rwFloorCell_member (by positivity) _) hLt

theorem wwShiftTube_inverse_window {δ:ℝ}(hδ:0 < δ){q:ℤ×ℤ}(hq:|δ*q.1|≤1)
    {t u:ℤ×ℤ}{v:ℝ×ℝ}(hv:v∈rwCell δ t)(hu:wwShiftTube δ q v=u):
    t∈wwCellWindow δ 2 (rwComplexPoint (wwUnshiftParameter δ q ((δ/2)*u.1,(δ/2)*u.2))):=by
  have hu':wwShiftParameter δ q v∈rwCell (δ/2) u:=by rw [←hu];exact rwFloorCell_member (by positivity) _
  have hC:=rwCell_coordinate_close hu' (rwCell_lower_mem (show 0 < δ/2 by positivity) u)
  have hD:=wwUnshiftParameter_norm_bound hq (wwShiftParameter δ q v) ((δ/2)*u.1,(δ/2)*u.2)
  rw [wwUnshift_shiftParameter] at hD
  have hLt:dist (rwComplexPoint v)
      (rwComplexPoint (wwUnshiftParameter δ q ((δ/2)*u.1,(δ/2)*u.2))) < 2*δ:=by linarith [hC.1,hC.2]
  exact wwCellWindow_mem hδ (by norm_num) hv hLt

/-- The inverse affine chart bounds each actual finite fiber of the
new tube-label map. -/
theorem wwShiftTube_row_card {δ:ℝ}(hδ:0 < δ){q:ℤ×ℤ}(hq:|δ*q.1|≤1)
    (V:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ×ℝ)(hv:∀t∈V,v t∈rwCell δ t):
    V.card≤49*(V.image (fun t=>wwShiftTube δ q (v t))).card:=by
  let f:=fun t=>wwShiftTube δ q (v t)
  have hFiber:∀u:ℤ×ℤ, (V.filter (fun t=>f t=u)).card≤49:=by
    intro u
    have hSub:(V.filter (fun t=>f t=u))⊆wwCellWindow δ 2
      (rwComplexPoint (wwUnshiftParameter δ q ((δ/2)*u.1,(δ/2)*u.2))):=by
      intro t ht
      obtain ⟨htV,htF⟩:=Finset.mem_filter.mp ht
      exact wwShiftTube_inverse_window hδ hq (hv t htV) htF
    exact (Finset.card_le_card hSub).trans_eq (by rw [wwCellWindow_card];norm_num)
  rw [Finset.card_eq_sum_card_image f V]
  calc
    _≤∑u∈V.image f,49:=Finset.sum_le_sum (fun u hu=>hFiber u)
    _=_:=by simp [Nat.mul_comm,f]

end
end R532
