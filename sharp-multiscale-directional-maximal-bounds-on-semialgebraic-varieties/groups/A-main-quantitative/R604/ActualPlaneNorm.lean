module
public import R604.ActualPlaneFiniteBounds

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem actual_plane_norm_two {n d:ℕ} (hd:0<d) (V:Finset (PlaneMatrix n))
    (hV:∀P∈V,IsPlaneProjection d P):
    strongOperatorNorm 2 (planeMaximal d V)≤
      ((V.card:ℝ≥0∞)*((HL.unitVolume d)^2*(8*3^d)))^(1/2:ℝ):=
  operatorNorm_two_of_square _ _ (plane_finite_strong_two hd V hV)

theorem actual_plane_norm_weak_one {n d:ℕ} (hd:0<d) (V:Finset (PlaneMatrix n))
    (hV:∀P∈V,IsPlaneProjection d P):
    weakOneOperatorNorm (planeMaximal d V)≤(V.card:ℝ≥0∞)*(HL.unitVolume d*(3:ℝ≥0∞)^d):=by
  unfold weakOneOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hn=>?_
  have hI:eLpNorm f 1 volume=∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    simp only [ofReal_norm]
  have hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤:=by rw [←hI];exact hf.eLpNorm_lt_top.ne
  have H:weakOneSeminorm (planeMaximal d V f)≤(V.card:ℝ≥0∞)*(HL.unitVolume d*3^d)*eLpNorm f 1 volume:=by
    unfold weakOneSeminorm
    refine iSup_le fun a=>iSup_le fun ha=>?_
    rw [hI]
    have h:=plane_finite_weak_one hd V hV f hf.aestronglyMeasurable hFin (ENNReal.ofReal_pos.mpr ha) ENNReal.ofReal_ne_top
    have HH:=mul_le_mul' (a:=ENNReal.ofReal a) le_rfl h
    exact HH.trans_eq (by rw [mul_comm (ENNReal.ofReal a),ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top])
  exact (ENNReal.div_le_div H le_rfl).trans_eq (ENNReal.mul_div_cancel_right hn hf.eLpNorm_lt_top.ne)

/-- The full weak-(1,1) upper bound in Theorem 1.2, uniformly over
every at-most-N finite subset of a plane carrier. No separation. -/
theorem actual_plane_main_weak_upper {n d:ℕ} (hd:0<d) (N:ℕ) (Z:Set (PlaneMatrix n))
    (hP:∀P∈Z,IsPlaneProjection d P):
    worstSubsetWeakOne Z N (planeMaximal d)≤(N:ℝ≥0∞)*(HL.unitVolume d*(3:ℝ≥0∞)^d):=by
  unfold worstSubsetWeakOne
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hN=>?_
  exact (actual_plane_norm_weak_one hd V (fun P h=>hP P (hV h))).trans
    (mul_le_mul' (by exact_mod_cast hN) le_rfl)

end
end R604
