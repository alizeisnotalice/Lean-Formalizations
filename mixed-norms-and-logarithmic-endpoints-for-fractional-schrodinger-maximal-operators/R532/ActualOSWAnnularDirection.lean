module
public import R532.ActualOSWAnnularEvents

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswGridStrip_slope_le_one {n:ℕ}{q:ℤ × ℤ}(hq:q∈oswStripLabels n):
    |rwScale 2 n*q.1| ≤ 1:=by
  let δ:=rwScale 2 n
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hq₁:q.1∈Finset.Icc (-((2^n:ℕ):ℤ)) ((2^n:ℕ):ℤ):=(Finset.mem_product.mp hq).1
  obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hq₁
  have hR:(δ:ℝ)*((2^n:ℕ):ℝ)=1:=rwScale_total_width (by norm_num) n
  have hl:-((2^n:ℕ):ℝ) ≤ (q.1:ℝ):=by exact_mod_cast hlo
  have hh:(q.1:ℝ) ≤ ((2^n:ℕ):ℝ):=by exact_mod_cast hhi
  exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left hl hδ.le,hR],
    by nlinarith only [mul_le_mul_of_nonneg_left hh hδ.le,hR]⟩

/-- At an actual annular point y, the slopes of any two strips
through x and y differ by  ≤ 48δ/ξ, including near-vertical
degeneracy. This is the genuine geometric overlap ingredient
for the concentrated side of the thin-tube improvement. -/
theorem oswGridStrip_slope_diameter (n:ℕ)(v:Bool)(x y:ℂ)
    {ξ:ℝ}(hξ:0<ξ)(hSep:ξ ≤ dist x y)
    {p q:ℤ × ℤ}(hp:p∈oswStripLabels n)(hq:q∈oswStripLabels n)
    (hxp:x∈oswGridStrip n v p)(hyp:y∈oswGridStrip n v p)
    (hxq:x∈oswGridStrip n v q)(hyq:y∈oswGridStrip n v q):
    |(rwScale 2 n*p.1)-(rwScale 2 n*q.1)| ≤ 48*rwScale 2 n/ξ:=by
  let δ:=rwScale 2 n
  let dx:ℝ:=(oswCoord v y).1-(oswCoord v x).1
  let dy:ℝ:=(oswCoord v y).2-(oswCoord v x).2
  let a:ℝ:=δ*p.1
  let b:ℝ:=δ*q.1
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hpR:|dy-a*dx| ≤ 6*δ:=oswGridStrip_pair_residual hxp hyp
  have hqR:|dy-b*dx| ≤ 6*δ:=oswGridStrip_pair_residual hxq hyq
  have hpS:|a| ≤ 1:=oswGridStrip_slope_le_one hp
  have hqS:|b| ≤ 1:=oswGridStrip_slope_le_one hq
  have hs:ξ/2 ≤ max |dx| |dy|:=oswCoordinate_separation v x y hSep
  change |a-b| ≤ 48*δ/ξ
  by_cases hd:ξ/4 ≤ |dx|
  · have H:|(a-b)*dx| ≤ 12*δ:=by
      rw [show (a-b)*dx=(dy-b*dx)-(dy-a*dx) by ring]
      exact (oswAbsSub _ _).trans (by linarith only [hpR,hqR])
    rw [abs_mul] at H
    have HH:|a-b| * (ξ/4) ≤ 12*δ:=(mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans H
    exact (le_div_iff₀ hξ).2 (by linarith only [HH])
  · have hdy:ξ/2 ≤ |dy|:=by
      rcases le_max_iff.mp hs with h|h
      · exact False.elim (hd (by linarith only [h,hξ]))
      · exact h
    have hBound:|dy| ≤ 6*δ+|dx|:=by
      have H:=abs_add_le (dy-a*dx) (a*dx)
      rw [sub_add_cancel,abs_mul] at H
      exact H.trans (add_le_add hpR (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpS (abs_nonneg dx)))
    have hD:ξ ≤ 24*δ:=by linarith only [hdy,hBound,lt_of_not_ge hd]
    have hAB:|a-b| ≤ 2:=(oswAbsSub _ _).trans (by linarith only [hpS,hqS])
    exact (le_div_iff₀ hξ).2 ((mul_le_mul_of_nonneg_right hAB hξ.le).trans (by linarith only [hD]))

def oswSlopeBin (n:ℕ)(w:ℝ)(q:ℤ × ℤ):ℤ:=⌊(rwScale 2 n*q.1)/w⌋

theorem oswSlopeBin_error (n:ℕ){w:ℝ}(hw:0<w)(q:ℤ × ℤ):
    |rwScale 2 n*q.1-w*oswSlopeBin n w q| ≤ w:=by
  let a:ℝ:=rwScale 2 n*q.1
  have hL:= (le_div_iff₀ hw).1 (Int.floor_le (a/w))
  have hU:= (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (a/w))
  change |a-w*(⌊a/w⌋:ℤ)| ≤ w
  exact abs_le.mpr ⟨by linarith,by nlinarith⟩

theorem oswSlopeBin_pair (n:ℕ){w:ℝ}(hw:0<w)(p q:ℤ × ℤ){D:ℝ}
    (h:|(rwScale 2 n*p.1)-(rwScale 2 n*q.1)| ≤ D*w):
    |(oswSlopeBin n w p:ℝ) - (oswSlopeBin n w q:ℝ)| ≤ D+2:=by
  let a:ℝ:=rwScale 2 n*p.1
  let b:ℝ:=rwScale 2 n*q.1
  let A:ℝ:=oswSlopeBin n w p
  let B:ℝ:=oswSlopeBin n w q
  have hA:|a-w*A| ≤ w:=oswSlopeBin_error n hw p
  have hB:|b-w*B| ≤ w:=oswSlopeBin_error n hw q
  have H:|w*(A-B)| ≤ (D+2)*w:=by
    rw [show w*(A-B)=(a-b)+((b-w*B)-(a-w*A)) by ring]
    refine (abs_add_le _ _).trans ?_
    have HH:=oswAbsSub (b-w*B) (a-w*A)
    linarith only [h,hA,hB,HH]
  rw [abs_mul,abs_of_pos hw] at H
  exact le_of_mul_le_mul_left (by nlinarith only [H]) hw

/-- Actual coarse slope bin overlap at scale w=δ/ξ is bounded by
51 at every annular point. This proves bounded overlap without
choosing arbitrary angular projective representatives. -/
theorem oswAnnular_bins_card (n:ℕ)(v:Bool)(y z:ℂ){ξ:ℝ}(hξ:0<ξ)
    (hz:ξ ≤ dist y z):
    (((oswCommonStripLabels n v y z).image (oswSlopeBin n (rwScale 2 n/ξ))).card:ℝ) ≤ 51:=by
  let w:=rwScale 2 n/ξ
  let A:=(oswCommonStripLabels n v y z).image (oswSlopeBin n w)
  have hw:0<w:=div_pos (rwScale_pos (by norm_num) n) hξ
  change (A.card:ℝ) ≤ 51
  apply (oswInteger_diameter_card A (D:=50) (by norm_num) ?_).trans_eq (by norm_num)
  intro a ha b hb
  obtain ⟨p,hp,hpa⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,hqb⟩:=Finset.mem_image.mp hb
  have hP:=Finset.mem_filter.mp hp
  have hQ:=Finset.mem_filter.mp hq
  have hD:=oswGridStrip_slope_diameter n v y z hξ hz hP.1 hQ.1 hP.2.1 hP.2.2 hQ.2.1 hQ.2.2
  have hE:|(rwScale 2 n*p.1)-(rwScale 2 n*q.1)| ≤ 48*w:=by simpa only [w,mul_div_assoc] using hD
  have H:=oswSlopeBin_pair n hw p q hE
  rw [hpa,hqb] at H
  norm_num at H
  exact H

end
end R532
