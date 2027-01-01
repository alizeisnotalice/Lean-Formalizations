module
public import R587.PublicPaperVocabulary
public import R587.ActualGapTailLaw
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
@[expose] public section
noncomputable section
namespace R587
open Filter MeasureTheory Set
open scoped ENNReal Topology

/- The original discrete group is equipped with its full sigma
algebra, not a sigma algebra artificially restricting gap events. -/

variable {k:ℕ}
def gapLaw (D:SmallRadialProjection k)(centered:Bool):PMF FreeRankTwo:=
  if centered then gapNuCentered D else gapNu D

def gapLawReal (D:SmallRadialProjection k)(centered:Bool):FreeRankTwo→ℝ:=
  if centered then gapNuCenteredReal D else gapNuReal D

theorem gapLawReal_nonneg (D:SmallRadialProjection k)(b:Bool)(g:FreeRankTwo):
    0≤gapLawReal D b g:=by
  cases b
  · simp [gapLawReal,gapNuReal];positivity
  · change 0≤gapNuCenteredReal D g
    unfold gapNuCenteredReal
    positivity [gapCenteredNormalizer_pos D]

theorem gapLawReal_summable (D:SmallRadialProjection k)(b:Bool):
    Summable (gapLawReal D b):=by
  cases b <;> simp [gapLawReal,gapNuReal_summable,gapNuCenteredReal_summable]

theorem gapLawReal_sum (D:SmallRadialProjection k)(b:Bool):
    (∑' g:FreeRankTwo,gapLawReal D b g)=1:=by
  cases b <;> simp [gapLawReal,gapNuReal_sum,gapNuCenteredReal_sum]

theorem gapLaw_apply (D:SmallRadialProjection k)(b:Bool)(g:FreeRankTwo):
    gapLaw D b g=ENNReal.ofReal (gapLawReal D b g):=by
  cases b <;> rfl

theorem gapLaw_toReal (D:SmallRadialProjection k)(b:Bool)(g:FreeRankTwo):
    (gapLaw D b g).toReal=gapLawReal D b g:=by
  rw [gapLaw_apply,ENNReal.toReal_ofReal (gapLawReal_nonneg D b g)]

theorem gapLaw_integral (D:SmallRadialProjection k)(b:Bool)(f:FreeRankTwo→ℝ)
    (hf:Integrable f (gapLaw D b).toMeasure):
    (∫ g,f g ∂(gapLaw D b).toMeasure)=∑' g,gapLawReal D b g*f g:=by
  rw [PMF.integral_eq_tsum _ _ hf]
  simp [gapLaw_toReal,smul_eq_mul]

theorem gapLaw_measureReal (D:SmallRadialProjection k)(b:Bool)(S:Set FreeRankTwo):
    (gapLaw D b).toMeasure.real S=(∑'g:FreeRankTwo,S.indicator (gapLawReal D b) g):=by
  classical
  rw [Measure.real,PMF.toMeasure_apply (gapLaw D b) (show MeasurableSet S from trivial)]
  let w:=S.indicator (gapLawReal D b)
  have hw:∀g,0≤w g:=by intro g;by_cases h:g∈S <;> simp [w,h,gapLawReal_nonneg]
  have hs:Summable w:=(gapLawReal_summable D b).of_nonneg_of_le hw
    (fun g=>by by_cases h:g∈S <;> simp [w,h,gapLawReal_nonneg])
  have he:∀g,S.indicator (gapLaw D b) g=ENNReal.ofReal (w g):=by
    intro g
    by_cases h:g∈S <;> simp [h,w,gapLaw_apply]
  simp_rw [he]
  rw [←ENNReal.ofReal_tsum_of_nonneg hw hs,ENNReal.toReal_ofReal (tsum_nonneg hw)]

theorem gapLaw_lengthTail (D:SmallRadialProjection k)(b:Bool)(ell:FreeRankTwo→ℝ)(T:ℝ):
    (gapLaw D b).toMeasure.real {g | T < ell g}=gapLengthTail (gapLawReal D b) ell T:=by
  rw [gapLaw_measureReal]
  unfold gapLengthTail
  apply tsum_congr
  intro g
  by_cases h:T < ell g <;> simp [h]

/-- Equation (7.1) for actual probability measures, all real thresholds. -/
theorem actual_gap_probability_tail {C₀:ℝ}(hC₀:0≤C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hell:∀g,ell g≤C₀*g.norm)(T:ℝ)(hT:0 < T):
    (gapLaw D false).toMeasure.real {g|T < ell g}+
    (gapLaw D true).toMeasure.real {g|T < ell g}≤
      (2+4*C₀+6*gapTailConst*C₀)*min 1 (gapRoot k/T):=by
  rw [gapLaw_lengthTail,gapLaw_lengthTail]
  exact actual_gap_length_tail hC₀ D ell hell T hT

theorem actual_gap_single_tail {C₀:ℝ}(hC₀:0≤C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hell:∀g,ell g≤C₀*g.norm)(T:ℝ)(hT:0 < T)(b:Bool):
    (gapLaw D b).toMeasure.real {g|T < ell g}≤
      (2+4*C₀+6*gapTailConst*C₀)*min 1 (gapRoot k/T):=by
  have H:=actual_gap_probability_tail hC₀ D ell hell T hT
  cases b
  · exact (le_add_of_nonneg_right (measureReal_nonneg (μ:=(gapLaw D true).toMeasure))).trans H
  · exact (le_add_of_nonneg_left (measureReal_nonneg (μ:=(gapLaw D false).toMeasure))).trans H

/-- Exact relation of the truncated means (7.2), since the length
observable vanishes at the identity. -/
theorem gapLaw_centered_expectation (D:SmallRadialProjection k)(f:FreeRankTwo→ℝ)(hf0:f 1=0)
    (h₀:Integrable f (gapLaw D false).toMeasure)(h₁:Integrable f (gapLaw D true).toMeasure):
    (∫ g,f g ∂(gapLaw D true).toMeasure)=
      (∫ g,f g ∂(gapLaw D false).toMeasure)/(1-1/(k:ℝ)):=by
  rw [gapLaw_integral D true f h₁,gapLaw_integral D false f h₀]
  have he:∀g,gapLawReal D true g*f g=(gapLawReal D false g*f g)/(1-1/(k:ℝ)):=by
    intro g
    by_cases h:g=1
    · subst g;simp [hf0]
    · change gapNuCenteredReal D g*f g=_
      change _=(gapNuReal D g*f g)/(1-1/(k:ℝ))
      rw [gapNuCenteredReal_ratio D h]
      ring
  simp_rw [he,tsum_div_const]

end R587
