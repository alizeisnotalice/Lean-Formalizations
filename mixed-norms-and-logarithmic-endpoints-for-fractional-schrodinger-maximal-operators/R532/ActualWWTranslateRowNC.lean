module
public import R532.ActualWWTranslateTubeCounts

@[expose] public section
namespace R532
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- The actual inverse large-ball preimage estimate. Because the new
label contains a genuine affine image of v, ball density of old row
transfers with a fixed dimensional constant at every allowed radius. -/
theorem wwShiftTube_row_NC {δ s C:ℝ}(hδ:0 < δ)(hδ1:δ≤1)(hs:0 ≤ s)(hs1:s≤1)(hC:1≤C)
    {q:ℤ×ℤ}(hq:|δ*q.1|≤1)(V:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ×ℝ)(hv:∀t∈V,v t∈rwCell δ t)
    (hNC:rwBallDensity V δ s C)
    (W:Finset (ℤ×ℤ))(hW:W⊆V.image (fun t=>wwShiftTube δ q (v t)))(hMass:V.card≤49*W.card):
    rwBallDensity W (δ/2) s (588*C):=by
  intro z r hr hr1
  let F:=rwMeetingCells W (δ/2) r z
  let f:=fun t=>wwShiftTube δ q (v t)
  let X:=V.filter (fun t=>f t∈F)
  have hSub:F⊆X.image f:=by
    intro u hu
    have huW: u∈W:=(Finset.mem_filter.mp hu).1
    obtain ⟨t,ht,htu⟩:=Finset.mem_image.mp (hW huW)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,by change wwShiftTube δ q (v t)∈F; rw [htu]; exact hu⟩,htu⟩
  have hCounts:F.card≤X.card:=(Finset.card_le_card hSub).trans Finset.card_image_le
  have hr0:0 < r:=(show 0 < δ/2 by positivity).trans_le hr
  have hExp:(12:ℝ)^s≤12:=by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(12:ℝ)) hs1
  have hVM:(V.card:ℝ)≤49*(W.card:ℝ):=by exact_mod_cast hMass
  have hF:(F.card:ℝ)≤12*C*r^s*V.card:=by
    by_cases hSmall:12*r≤1
    · let z₀:=rwComplexPoint (wwUnshiftParameter δ q (z.re,z.im))
      have hXZ:X⊆rwMeetingCells V δ (12*r) z₀:=by
        intro t ht
        obtain ⟨htV,htf⟩:=Finset.mem_filter.mp ht
        obtain ⟨hFW,_,⟨y,hy,rfl⟩,hyz⟩:=Finset.mem_filter.mp htf
        have hNew:wwShiftParameter δ q (v t)∈rwCell (δ/2) (f t):=rwFloorCell_member (by positivity) _
        have hClose:=rwCell_diameter (show 0 < δ/2 by positivity) hNew hy
        have hDist:dist (rwComplexPoint (wwShiftParameter δ q (v t))) z < 3*r:=by
          have H:=dist_triangle (rwComplexPoint (wwShiftParameter δ q (v t))) (rwComplexPoint y) z
          exact H.trans_lt (by linarith [hClose,(Metric.mem_ball.mp hyz)])
        have hNorm:‖rwComplexPoint (wwShiftParameter δ q (v t))-z‖ < 3*r:=by simpa only [dist_eq_norm] using hDist
        have hR:|(wwShiftParameter δ q (v t)).1-z.re| < 3*r:=(Complex.abs_re_le_norm _).trans_lt hNorm
        have hI:|(wwShiftParameter δ q (v t)).2-z.im| < 3*r:=(Complex.abs_im_le_norm _).trans_lt hNorm
        have H:=wwUnshiftParameter_norm_bound hq (wwShiftParameter δ q (v t)) (z.re,z.im)
        rw [wwUnshift_shiftParameter] at H
        have hZ:dist (rwComplexPoint (v t)) z₀ < 12*r:=by
          change dist (rwComplexPoint (v t)) (rwComplexPoint (wwUnshiftParameter δ q (z.re,z.im))) < 12*r
          exact H.trans_lt (by linarith)
        exact Finset.mem_filter.mpr ⟨htV,rwComplexPoint (v t),⟨v t,hv t htV,rfl⟩,hZ⟩
      have H:=hNC z₀ (12*r) (by linarith) hSmall
      rw [Real.mul_rpow (by norm_num) hr0.le] at H
      calc
        _≤(X.card:ℝ):=by exact_mod_cast hCounts
        _≤(rwMeetingCells V δ (12*r) z₀).card:=by exact_mod_cast Finset.card_le_card hXZ
        _≤_:=H.trans (by
          calc
            _≤C*(12*r^s)*V.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hr0.le _)) (zero_le_one.trans hC)) (Nat.cast_nonneg _)
            _=_:=by ring)
    · have hR:1≤12*r^s:=by
        have h1:r≤r^s:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs1
        linarith
      have hR':1≤12*C*r^s:=by
        calc
          _≤12*r^s:=hR
          _=C*0+12*r^s:=by ring
          _≤12*C*r^s:=by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (Real.rpow_nonneg hr0.le s)]
      have hX: X.card≤V.card:=Finset.card_filter_le _ _
      exact (by exact_mod_cast hCounts.trans hX : (F.card:ℝ)≤V.card).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α:=ℝ) V.card))
  exact hF.trans ((mul_le_mul_of_nonneg_left hVM (by positivity : 0≤12*C*r^s)).trans_eq (by ring))

theorem wwShiftTube_slope_bounds {δ:ℝ}(hδ:0 < δ){q t:ℤ×ℤ}{v:ℝ×ℝ}
    (hv:v∈rwCell δ t)(hSlope:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1):
    -1≤(δ/2)*(wwShiftTube δ q v).1 ∧ (δ/2)*(((wwShiftTube δ q v).1:ℝ)+1)≤1:=by
  let m:ℤ:=(wwShiftTube δ q v).1
  have hVlo:δ*t.1≤v.1:=hv.1.1
  have hVhi:v.1 < δ*((t.1:ℝ)+1):=hv.1.2
  have hCell:= (rwFloorCell_member (show 0 < δ/2 by positivity) (wwShiftParameter δ q v)).1
  change (δ/2)*(m:ℝ)≤v.1∧v.1 < (δ/2)*((m:ℝ)+1) at hCell
  have hlo: (2*t.1:ℤ)≤ m:=by
    by_contra! h
    have h':(m:ℝ)+1≤2*(t.1:ℝ):=by exact_mod_cast (show m+1≤2*t.1 by omega)
    have H:=mul_le_mul_of_nonneg_left h' (show 0≤δ/2 by positivity)
    linarith [hCell.2,hVlo]
  have hhi: m+1≤2*(t.1+1):=by
    by_contra! h
    have h':2*((t.1:ℝ)+1)≤ m:=by exact_mod_cast (show 2*(t.1+1)≤ m by omega)
    have H:=mul_le_mul_of_nonneg_left h' (show 0≤δ/2 by positivity)
    linarith [hCell.1,hVhi]
  constructor
  · have H:=mul_le_mul_of_nonneg_left (by exact_mod_cast hlo : (2:ℝ)*t.1≤ m) (show 0≤δ/2 by positivity)
    linarith [hSlope.1]
  · have H:=mul_le_mul_of_nonneg_left (by exact_mod_cast hhi : (m:ℝ)+1≤2*((t.1:ℝ)+1)) (show 0≤δ/2 by positivity)
    linarith [hSlope.2]

end
end R532
