module
public import R532.ActualOSWNiceChart

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

/-- A concrete physical point in the original chart corresponding to
an arbitrary test grid center. -/
def oswNiceChartCenter (n:ℕ) (v:Bool) (p:GridPoint):ℂ:=
    if v then ⟨4*gridX (delta (n+3)) p-1,4*gridY (delta (n+3)) p-1⟩
    else ⟨4*gridY (delta (n+3)) p-1,4*gridX (delta (n+3)) p-1⟩

theorem oswNiceChartCenter_dist {n:ℕ}{v:Bool}{z:ℂ}{p:GridPoint}{r:ℝ}
    (hr:delta (n+3) ≤ r) (h: gridDist (delta (n+3)) p (oswNiceChartPoint n v z) ≤ r):
    dist z (oswNiceChartCenter n v p)<16*r:=by
  have hxy:=oswNiceChart_affine_floor n v z
  dsimp only at hxy
  let d:=delta (n+3)
  let X:=((R532.oswCoord v z).2+1)/4
  let Y:=((R532.oswCoord v z).1+1)/4
  let q:=oswNiceChartPoint n v z
  change 0 ≤ X-gridX d q ∧ X-gridX d q < d ∧ 0 ≤ Y-gridY d q ∧ Y-gridY d q < d at hxy
  have h1:|gridX d p-gridX d q| ≤ r:=(le_max_left _ _).trans h
  have h2:|gridY d p-gridY d q| ≤ r:=(le_max_right _ _).trans h
  have hX:|X-gridX d p|<2*r:=by
    have H:=abs_sub_le X (gridX d q) (gridX d p)
    rw [abs_of_nonneg hxy.1,abs_sub_comm (gridX d q)] at H
    linarith [hxy.2.1]
  have hY:|Y-gridY d p|<2*r:=by
    have H:=abs_sub_le Y (gridY d q) (gridY d p)
    rw [abs_of_nonneg hxy.2.2.1,abs_sub_comm (gridY d q)] at H
    linarith [hxy.2.2.2]
  have hA:|(R532.oswCoord v z).2-(4*gridX d p-1)|<8*r:=by
    have he:(R532.oswCoord v z).2-(4*gridX d p-1)=4*(X-gridX d p):=by dsimp[X];ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have hB:|(R532.oswCoord v z).1-(4*gridY d p-1)|<8*r:=by
    have he:(R532.oswCoord v z).1-(4*gridY d p-1)=4*(Y-gridY d p):=by dsimp[Y];ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  cases v
  · simp only [oswNiceChartCenter,Bool.false_eq_true,if_false,Complex.sub_re,Complex.sub_im,Complex.ofReal_re] at *
    change |z.re-(4*gridY d p-1)|+|z.im-(4*gridX d p-1)|<16*r
    change |z.im-(4*gridX d p-1)|<8*r at hA
    change |z.re-(4*gridY d p-1)|<8*r at hB
    linarith
  · change |z.re-(4*gridX d p-1)|+|z.im-(4*gridY d p-1)|<16*r
    change |z.re-(4*gridX d p-1)|<8*r at hA
    change |z.im-(4*gridY d p-1)|<8*r at hB
    linarith

/-- Actual point nonconcentration after injecting the separated chart
points into a grid of eightfold finer scale. No extra point losses. -/
theorem oswNiceChart_pointNC {n:ℕ}{v:Bool}{t B:ℝ}(ht:0 ≤ t) (ht2:t ≤ 2) (hB:1 ≤ B)
    (P:Finset ℂ) (hSep:∀x∈P,∀y∈P,x≠y → delta n ≤ dist x y)
    (hNC:∀z:ℂ,∀r:ℝ,delta n ≤ r → r ≤ 1 → 
      ((P.filter (fun x=>x∈ball z r)).card:ℝ) ≤ B*r^t*P.card):
    pointNC (delta (n+3)) t (256*B) (P.image (oswNiceChartPoint n v)):=by
  let Q:=P.image (oswNiceChartPoint n v)
  have hQ:Q.card=P.card:=Finset.card_image_of_injOn (oswNiceChart_injOn P hSep)
  intro p r hr
  let F:=Q.filter (fun q=>gridDist (delta (n+3)) p q ≤ r)
  have hrp:0 < r:=(delta_pos _).trans_le hr
  have h16:(16:ℝ)^t ≤ 256:=by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) ht2).trans_eq (by norm_num [Real.rpow_two])
  by_cases hSmall:16*r ≤ 1
  · let W:=P.filter (fun z=>z∈ball (oswNiceChartCenter n v p) (16*r))
    have hSub:F⊆W.image (oswNiceChartPoint n v):=by
      intro q hq
      obtain ⟨hQ',hD⟩:=Finset.mem_filter.mp hq
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hQ'
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,oswNiceChartCenter_dist hr hD⟩,rfl⟩
    have hCnt:(F.card:ℝ) ≤ W.card:=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    have h16r:delta n ≤ 16*r:=by rw [oswNiceChart_delta] at hr;linarith [delta_pos n]
    have h:=hNC (oswNiceChartCenter n v p) (16*r) h16r hSmall
    change (W.card:ℝ) ≤ B*(16*r)^t*P.card at h
    change (F.card:ℝ) ≤ 256*B*r^t*Q.card
    rw [hQ]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hrp.le] at h
    exact hCnt.trans (h.trans ((by gcongr : B*(16^t*r^t)*P.card ≤ B*(256*r^t)*P.card).trans_eq (by ring)))
  · have hR:1 ≤ 16*r:=le_of_not_ge hSmall
    have hPow:1 ≤ (16*r)^t:=Real.one_le_rpow hR ht
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hrp.le] at hPow
    have hPow':1 ≤ 256*B*r^t:=by
      exact hPow.trans (by
        have H:(16:ℝ)^t ≤ 256*B:=h16.trans (by nlinarith)
        gcongr)
    change (F.card:ℝ) ≤ 256*B*r^t*Q.card
    exact (by exact_mod_cast Finset.card_filter_le Q _ : (_:ℝ) ≤ Q.card).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow' (Nat.cast_nonneg Q.card))

/-- Taking a physical tube label to the new chart preserves its slope
exactly; the eightfold smaller cutoff radius costs at most 8^s. -/
theorem oswNiceChart_slopeNC {n:ℕ}{s B:ℝ}(hs:0 ≤ s) (hs1:s ≤ 1) (hB:1 ≤ B)
    (V:Finset TubeLabel)
    (hNC:∀u r:ℝ,delta n ≤ r → r ≤ 1 → 
      ((V.filter (fun q=>|gridX (delta n) q-u| ≤ r)).card:ℝ) ≤ B*r^s*V.card):
    slopeNC (delta (n+3)) s (8*B) (V.image (oswNiceChartTube n)):=by
  let Q:=V.image (oswNiceChartTube n)
  have hQ:Q.card=V.card:=Finset.card_image_of_injective _ (oswNiceChart_tube_inj n)
  intro u r hr
  let F:=Q.filter (fun q=>|gridX (delta (n+3)) q-u| ≤ r)
  have hrp:0 < r:=(delta_pos _).trans_le hr
  have h8:(8:ℝ)^s ≤ 8:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs1
  by_cases hSmall:8*r ≤ 1
  · let W:=V.filter (fun q=>|gridX (delta n) q-u| ≤ 8*r)
    have hSub:F⊆W.image (oswNiceChartTube n):=by
      intro q hq
      obtain ⟨hqQ,hD⟩:=Finset.mem_filter.mp hq
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hqQ
      rw [(oswNiceChart_tube_coords n z).1] at hD
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hD.trans (by linarith)⟩,rfl⟩
    have hCnt:(F.card:ℝ) ≤ W.card:=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    have h8r:delta n ≤ 8*r:=by rw [oswNiceChart_delta] at hr;linarith
    have h:=hNC u (8*r) h8r hSmall
    change (W.card:ℝ) ≤ B*(8*r)^s*V.card at h
    change (F.card:ℝ) ≤ 8*B*r^s*Q.card
    rw [hQ]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hrp.le] at h
    exact hCnt.trans (h.trans ((by gcongr : B*(8^s*r^s)*V.card ≤ B*(8*r^s)*V.card).trans_eq (by ring)))
  · have hR:1 ≤ 8*r:=le_of_not_ge hSmall
    have hPow:1 ≤ (8*r)^s:=Real.one_le_rpow hR hs
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hrp.le] at hPow
    have hPow':1 ≤ 8*B*r^s:=by
      exact hPow.trans (by
        have H:(8:ℝ)^s ≤ 8*B:=h8.trans (by nlinarith)
        gcongr)
    change (F.card:ℝ) ≤ 8*B*r^s*Q.card
    exact (by exact_mod_cast Finset.card_filter_le Q _ : (_:ℝ) ≤ Q.card).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow' (Nat.cast_nonneg Q.card))

end
end R532.OS29
