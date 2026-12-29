module
public import R532.ActualABCRadialTransfer

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual near-full thin-tube law implies a near-full finite law of
center slopes. We retain each original quadruple whose own rectangular
component assigns ≥1/2 to the same retained relation. No atomic
all-scale Frostman premise and no samples chosen by a fake density. -/
theorem abc_radial_to_discrete_slopes {d K s ε:ℝ}(hd : 0 < d)(hK : 1 ≤ K)(hs : 0 ≤ s)(hs1 : s ≤ 1)
    (hε:ε≤1/4)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty)
    (hXb:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hYb:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2)
    (G:Set (ℂ × ℂ))(hG:MeasurableSet G)(hSub:G⊆abcPosRect×ˢabcNegRect)
    (hMass:1-ε≤((abcPosLaw d X Y).prod (abcNegLaw d X Y)).real G)
    (hThin:oswPhysicalThin (abcNegLaw d X Y) G K s):
    ∃S⊆(Y×ˢY)×ˢ(X×ˢX),
      ((((Y×ˢY)×ˢ(X×ˢX))\S).card:ℝ)≤2*ε*(((Y×ˢY)×ˢ(X×ˢX)).card:ℝ) ∧
      abcSlopeNC d s (8*K) S (abcQuadSlope d):=by
  let Z:Finset ABCQuad:=(Y×ˢY)×ˢ(X×ˢX)
  have hZ:Z.Nonempty:=(hY.product hY).product (hX.product hX)
  have hEq:=abcPairLaw_mixture hd X Y hX hY
  have hM:1-ε≤(abcMixture Z (abcPairCell d)).real G:=by rw [←hEq];exact hMass
  obtain ⟨S,hS,hMiss,hRet⟩:=abcMixture_good_count Z hZ (abcPairCell d) (abcPairCell_probability hd) G hM
  have hMiss':((Z\S).card:ℝ)≤2*ε*Z.card:=by
    rw [@Finset.card_sdiff_of_subset ABCQuad S Z (Classical.decEq _) hS] at hMiss
    rw [Finset.card_sdiff_of_subset hS]
    exact hMiss
  refine ⟨S,hS,hMiss',?_⟩
  have hCard:(Z\S).card+S.card=Z.card:=by rw[Finset.card_sdiff_of_subset hS];exact Nat.sub_add_cancel (Finset.card_le_card hS)
  have hCard':((Z\S).card:ℝ)+S.card=Z.card:=by exact_mod_cast hCard
  have hZS:(Z.card:ℝ)≤2*S.card:=by
    have H:=mul_le_mul_of_nonneg_right hε (show 0≤2*(Z.card:ℝ) by positivity)
    nlinarith only [H,hMiss',hCard']
  intro u r hdr
  have hr:0<r:=hd.trans_le hdr
  let R:=S.filter (fun q=>|abcQuadSlope d q-u|≤r)
  by_cases hr1:r≤1
  · have hRZ:R⊆Z:=(Finset.filter_subset _ _).trans hS
    have hRB:∀i∈R,(1:ℝ)/2≤(abcPairCell d i).real (abcBand G u r):=by
      intro i hi
      obtain ⟨hiS,hSl⟩:=Finset.mem_filter.mp hi
      exact (hRet i hiS).trans (abcPairCell_band_mass hd hdr hr1 X Y hXb hYb i (hS hiS) hSl G)
    have hCount:=abcMixture_count_le Z hZ (abcPairCell d) (abcPairCell_probability hd) (abcBand G u r) R hRZ hRB
    have hBand:=abcBand_mass_of_thin hd X Y hX hY G hG hSub (zero_le_one.trans hK) hThin u r hr
    rw [hEq] at hBand
    have hBand':(abcMixture Z (abcPairCell d)).real (abcBand G u r)≤K*(2*r)^s:=hBand
    have hP:(2:ℝ)^s≤2:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) hs1
    have hBand'':(abcMixture Z (abcPairCell d)).real (abcBand G u r)≤2*K*r^s:=by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le] at hBand'
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (zero_le_one.trans hK)) (Real.rpow_nonneg hr.le s)
      linarith only [hBand',H]
    have hZ0:0≤(Z.card:ℝ):=by positivity
    calc
      (R.card:ℝ)≤2*(abcMixture Z (abcPairCell d)).real (abcBand G u r)*Z.card:=hCount
      _≤4*K*r^s*Z.card:=by
        have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBand'' (show (0:ℝ)≤2 by norm_num)) hZ0
        nlinarith only [H]
      _≤8*K*r^s*S.card:=by
        have H:=mul_le_mul_of_nonneg_left hZS (show 0≤4*K*r^s by positivity)
        nlinarith only [H]
  · have hRc:(R.card:ℝ)≤S.card:=by exact_mod_cast Finset.card_filter_le _ _
    have hPow:1≤r^s:=Real.one_le_rpow (le_of_not_ge hr1) hs
    have hFactor:1≤8*K*r^s:=one_le_mul_of_one_le_of_one_le (by linarith) hPow
    exact hRc.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hFactor (Nat.cast_nonneg (α:=ℝ) S.card))

end
end R532.OS29
