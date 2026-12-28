module
public import R529.GaussianProjection
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace R529
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def gaussianPair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure gaussianPair := by unfold gaussianPair; infer_instance

def radialPDF (r:ℝ):ℝ≥0∞ :=
  ENNReal.ofReal r * gaussianPDF 0 1 r * gaussianPDF 0 1 0

lemma gaussianPDF_polar (r θ:ℝ):
    gaussianPDF 0 1 (r * cos θ) * gaussianPDF 0 1 (r * sin θ) =
      gaussianPDF 0 1 r * gaussianPDF 0 1 0 := by
  rw [gaussianPDF_def]
  repeat rw [gaussianPDF_def]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs:(r * cos θ)^2 + (r * sin θ)^2 = r^2 := by
    calc
      _=r^2 * (sin θ ^2 + cos θ ^2) := by ring
      _=r^2 := by rw [sin_sq_add_cos_sq,mul_one]
  calc
    _= (√(2*π))⁻¹ * (√(2*π))⁻¹ * rexp (-(r*cos θ)^2/2 + -(r*sin θ)^2/2):=by rw [exp_add]; ring
    _=_:=by
      have he:-(r*cos θ)^2/2 + -(r*sin θ)^2/2 = -r^2/2:=by linarith
      rw [he]
      ring

lemma gaussianPair_density :
    gaussianPair = (volume:Measure (ℝ × ℝ)).withDensity
      (fun p => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
  unfold gaussianPair
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity
    (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  rfl

lemma radialPDF_measurable : Measurable radialPDF := by
  unfold radialPDF
  exact (ENNReal.measurable_ofReal.mul (measurable_gaussianPDF _ _)).mul measurable_const

lemma radialPDF_rectangle {W:Set ℝ}(hW:MeasurableSet W) :
    (∫⁻ p in Ioi (0:ℝ) ×ˢ W, radialPDF p.1) =
      (∫⁻ r in Ioi (0:ℝ), radialPDF r) * (volume:Measure ℝ) W := by
  change ∫⁻ p, radialPDF p.1 ∂((volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ W)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod (fun p:ℝ×ℝ=>radialPDF p.1) (by exact (radialPDF_measurable.comp measurable_fst).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ radialPDF_measurable]

lemma radialPDF_normalized :
    (∫⁻ r in Ioi (0:ℝ), radialPDF r) * ENNReal.ofReal (2*π) = 1 := by
  have H:gaussianPair univ=1 := measure_univ
  rw [gaussianPair_density, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← lintegral_comp_polarCoord_symm] at H
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 *
    (gaussianPDF 0 1 (p.1 * cos p.2) * gaussianPDF 0 1 (p.1 * sin p.2))) = 1 at H
  simp_rw [gaussianPDF_polar, ← mul_assoc] at H
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,radialPDF p.1)=1 at H
  rw [radialPDF_rectangle measurableSet_Ioo, Real.volume_Ioo] at H
  convert H using 2 <;> ring

def signCone (a b:ℝ):Set (ℝ × ℝ) := {p | (a*p.1+b*p.2)*(a*p.1-b*p.2)<0}

def angleWindows (b:ℝ):Set ℝ := Ioo (π/2-b) (π/2+b) ∪ Ioo (-π/2-b) (-π/2+b)

lemma angleWindows_measurable (b:ℝ):MeasurableSet (angleWindows b) :=
  measurableSet_Ioo.union measurableSet_Ioo

lemma angleWindows_subset {b:ℝ}(hb: b≤1):angleWindows b ⊆ Ioo (-π) π := by
  intro θ h
  rcases h with h|h
  · exact ⟨by linarith [h.1,Real.pi_gt_three],by linarith [h.2,Real.pi_gt_three]⟩
  · exact ⟨by linarith [h.1,Real.pi_gt_three],by linarith [h.2,Real.pi_gt_three]⟩

lemma angleWindows_volume {b:ℝ}(hb:0≤b)(hb₁:b≤1):
    (volume:Measure ℝ) (angleWindows b) = ENNReal.ofReal (4*b) := by
  unfold angleWindows
  rw [measure_union _ measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo]
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  · rw [Set.disjoint_left]
    intro θ h₁ h₂
    linarith [h₁.1,h₂.2,Real.pi_gt_three]

lemma angleWindows_cos {b θ:ℝ}(h:θ∈angleWindows b):|cos θ|<b := by
  rcases h with h|h
  · have H:|θ-π/2|<b := abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    calc
      |cos θ|=|sin (θ-π/2)| := by rw [sin_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg]
      _≤|θ-π/2|:=Real.abs_sin_le_abs
      _<b:=H
  · have H:|θ+π/2|<b := abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    calc
      |cos θ|=|sin (θ+π/2)| := by rw [sin_add,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add]
      _≤|θ+π/2|:=Real.abs_sin_le_abs
      _<b:=H

lemma angleWindows_signCone {a b r θ:ℝ}(hb:0<b)(hab:a^2+b^2=1)(hr:0<r)
    (h:θ∈angleWindows b):
    polarCoord.symm (r,θ) ∈ signCone a b := by
  have hcos:=angleWindows_cos h
  have hsq:cos θ^2 < b^2 := by
    rw [← sq_abs (cos θ)]
    exact sq_lt_sq' (by linarith [abs_nonneg (cos θ)]) hcos
  change (a*(r*cos θ)+b*(r*sin θ))*(a*(r*cos θ)-b*(r*sin θ))<0
  have he:(a*(r*cos θ)+b*(r*sin θ))*(a*(r*cos θ)-b*(r*sin θ))=
       r^2*(cos θ^2-b^2):=by
    have hsin:=sin_sq_add_cos_sq θ
    calc
      _=r^2*((a^2+b^2)*cos θ^2-b^2*(sin θ^2+cos θ^2)):=by ring
      _=_:=by rw [hab,hsin]; ring
  rw [he]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (sub_neg.mpr hsq)

lemma signCone_measurable (a b:ℝ):MeasurableSet (signCone a b) := by
  exact measurableSet_lt (by fun_prop) measurable_const

/-- A lower bound on the genuine two-dimensional Gaussian sign disagreement.
Its angular windows have total length 4b and the radial mass normalizes exactly. -/
theorem gaussian_signCone_lower {a b:ℝ}(hb:0<b)(hab:a^2+b^2=1):
    2*b ≤ π*(gaussianPair (signCone a b)).toReal := by
  have hb₁:b≤1:=by nlinarith [sq_nonneg a]
  let M:=∫⁻ r in Ioi (0:ℝ), radialPDF r
  have hM:M*ENNReal.ofReal (2*π)=1:=radialPDF_normalized
  have hMfin:M≠∞:=by
    intro h; rw [h,ENNReal.top_mul (by positivity)] at hM; exact ENNReal.top_ne_one hM
  have hMr:M.toReal*(2*π)=1:=by
    have h:=congrArg ENNReal.toReal hM
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤2*π)] at h
    exact h
  have hlower:M*ENNReal.ofReal (4*b)≤gaussianPair (signCone a b):=by
    rw [gaussianPair_density,withDensity_apply _ (signCone_measurable a b),
      ← lintegral_indicator (signCone_measurable a b),← lintegral_comp_polarCoord_symm]
    rw [← angleWindows_volume hb.le hb₁,← radialPDF_rectangle (angleWindows_measurable b)]
    calc
      _=∫⁻ p in Ioi (0:ℝ) ×ˢ angleWindows b, ENNReal.ofReal p.1 •
           (signCone a b).indicator (fun p=>gaussianPDF 0 1 p.1*gaussianPDF 0 1 p.2) (polarCoord.symm p) := by
        apply setLIntegral_congr_fun (measurableSet_Ioi.prod (angleWindows_measurable b))
        intro p hp
        rcases p with ⟨r,θ⟩
        dsimp only
        rw [Set.indicator_of_mem (angleWindows_signCone hb hab hp.1 hp.2)]
        change radialPDF r=ENNReal.ofReal r*(gaussianPDF 0 1 (r*cos θ)*gaussianPDF 0 1 (r*sin θ))
        rw [gaussianPDF_polar,radialPDF,mul_assoc]
      _≤_:= lintegral_mono_set (Set.prod_mono Subset.rfl (angleWindows_subset hb₁))
  have hr:=ENNReal.toReal_mono (measure_ne_top gaussianPair _) hlower
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤4*b)] at hr
  nlinarith [mul_le_mul_of_nonneg_left hr pi_pos.le]
end
end R529
