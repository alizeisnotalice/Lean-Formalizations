module
public import R532.ActualBlowupNormInfty

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

def actualBlowupEvenNear (R:ℝ)(P:ℝ→ℝ)(x:ℝ):ℝ:=
  (Ioc 0 R).indicator P x+(Ioc 0 R).indicator P (-x)

theorem actualBlowupEvenNear_integral {R:ℝ}{P:ℝ→ℝ}(hP:IntegrableOn P (Ioc 0 R)):
    Integrable (actualBlowupEvenNear R P)∧
      (∫x,actualBlowupEvenNear R P x)=2*(∫x in Ioc (0:ℝ) R,P x):=by
  let F:=(Ioc 0 R).indicator P
  have hF:Integrable F:=hP.integrable_indicator measurableSet_Ioc
  have hG:Integrable (fun x=>F (-x)):=(Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hF
  refine ⟨hF.add hG,?_⟩
  change (∫x,F x+F (-x))=_
  rw [integral_add hF hG]
  have H:(∫x,F (-x))=∫x,F x:=(Measure.measurePreserving_neg (volume:Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding F
  rw [H,show (∫x,F x)=∫x in Ioc (0:ℝ) R,P x from integral_indicator measurableSet_Ioc]
  ring

theorem actualBlowupEvenNear_nonneg {R:ℝ}{P:ℝ→ℝ}(hP:∀r∈Ioc 0 R,0≤P r)(x:ℝ):
    0≤actualBlowupEvenNear R P x:=by
  have H(y:ℝ):0≤(Ioc 0 R).indicator P y:=by
    by_cases h:y∈Ioc 0 R
    · rw [indicator_of_mem h];exact hP y h
    · rw [indicator_of_notMem h]
  exact add_nonneg (H x) (H (-x))

theorem actualBlowupEvenNear_eq {R:ℝ}{P:ℝ→ℝ}{x:ℝ}(hx:0< |x|)(hR:|x|≤R):
    actualBlowupEvenNear R P x=P |x|:=by
  unfold actualBlowupEvenNear
  rcases le_total 0 x with h|h
  · have hp:0<x:=by rwa [abs_of_nonneg h] at hx
    have h1:x∈Ioc (0:ℝ) R:=⟨hp,by rwa [abs_of_nonneg h] at hR⟩
    have h2:-x∉Ioc (0:ℝ) R:=fun H=>not_lt_of_ge h (neg_pos.mp H.1)
    rw [indicator_of_mem h1,indicator_of_notMem h2,add_zero,abs_of_nonneg h]
  · have hp:0< -x:=by rwa [abs_of_nonpos h] at hx
    have h1:-x∈Ioc (0:ℝ) R:=⟨hp,by rwa [abs_of_nonpos h] at hR⟩
    have h2:x∉Ioc (0:ℝ) R:=fun H=>not_lt_of_ge h H.1
    rw [indicator_of_notMem h2,indicator_of_mem h1,zero_add,abs_of_nonpos h]

theorem actualBlowupEvenNear_zero {R:ℝ}{P:ℝ→ℝ}{x:ℝ}(hx: R< |x|∨x=0):
    actualBlowupEvenNear R P x=0:=by
  unfold actualBlowupEvenNear
  have h1:x∉Ioc (0:ℝ) R:=by
    intro H
    rcases hx with h|h
    · rw [abs_of_pos H.1] at h
      exact (not_lt_of_ge H.2) h
    · rw [h] at H;exact lt_irrefl _ H.1
  have h2:-x∉Ioc (0:ℝ) R:=by
    intro H
    rcases hx with h|h
    · rw [abs_of_neg (neg_pos.mp H.1)] at h
      exact (not_lt_of_ge H.2) h
    · rw [h,neg_zero] at H;exact lt_irrefl _ H.1
  rw [indicator_of_notMem h1,indicator_of_notMem h2,zero_add]

def actualBlowupAwayShape (α:ℝ)(x:ℝ):ℝ:=if |x|≤1 then 1 else |x|^(-1-α)

theorem actualBlowupAwayShape_nonneg (α x:ℝ):0≤actualBlowupAwayShape α x:=by
  unfold actualBlowupAwayShape
  split_ifs <;> positivity

theorem actualBlowupAwayShape_integrable {α:ℝ}(hα:0<α):Integrable (actualBlowupAwayShape α):=by
  let P:= (Ioi (1:ℝ)).indicator (fun r:ℝ=>r^(-1-α))
  have hP:Integrable P:=(integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).integrable_indicator measurableSet_Ioi
  have hQ:Integrable (fun x=>P (-x)):=(Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hP
  have hJ:Integrable ((Icc (-1:ℝ) 1).indicator (fun _ : ℝ => (1:ℝ))):=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have he:actualBlowupAwayShape α = fun x=> (Icc (-1:ℝ) 1).indicator (fun _ : ℝ => (1:ℝ)) x+P x+P (-x):=by
    funext x
    by_cases h:|x|≤1
    · have h1:x∈Icc (-1:ℝ) 1:=abs_le.mp h
      have h2:x∉Ioi (1:ℝ):=not_lt.mpr h1.2
      have h3:-x∉Ioi (1:ℝ):=by intro H;change 1< -x at H;linarith [h1.1]
      simp [actualBlowupAwayShape,h,P,indicator_of_mem h1,indicator_of_notMem h2,indicator_of_notMem h3]
    · have h1:x∉Icc (-1:ℝ) 1:=fun H=>h (abs_le.mpr H)
      rcases le_total 0 x with hx|hx
      · have h2:x∈Ioi (1:ℝ):=by simpa [abs_of_nonneg hx] using lt_of_not_ge h
        have h3:-x∉Ioi (1:ℝ):=by intro H;change 1< -x at H;linarith
        rw [actualBlowupAwayShape,if_neg h,abs_of_nonneg hx]
        simp [P,indicator_of_notMem h1,indicator_of_mem h2,indicator_of_notMem h3]
      · have h2:-x∈Ioi (1:ℝ):=by simpa [abs_of_nonpos hx] using lt_of_not_ge h
        have h3:x∉Ioi (1:ℝ):=by intro H;change 1<x at H;linarith
        rw [actualBlowupAwayShape,if_neg h,abs_of_nonpos hx]
        simp [P,indicator_of_notMem h1,indicator_of_mem h2,indicator_of_notMem h3]
  rw [he]
  exact (hJ.add hP).add hQ

theorem actualBlowupEvenNear_shift_integral {R c:ℝ}{U:Set ℝ}(hU:MeasurableSet U)
    (hBall:closedBall c R⊆U){P:ℝ→ℝ}(hP:IntegrableOn P (Ioc 0 R)):
    Integrable (fun x=>actualBlowupEvenNear R P (x-c)) ∧
      (∫x in U,actualBlowupEvenNear R P (x-c))=2*(∫x in Ioc (0:ℝ) R,P x):=by
  obtain ⟨hI,hEq⟩:=actualBlowupEvenNear_integral hP
  refine ⟨hI.comp_sub_right c,?_⟩
  rw [←integral_indicator hU]
  have he:(U.indicator (fun x=>actualBlowupEvenNear R P (x-c)))=
      (fun x=>actualBlowupEvenNear R P (x-c)):=by
    funext x
    by_cases hx:x∈U
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,actualBlowupEvenNear_zero (Or.inl ?_)]
      by_contra! h
      apply hx
      apply hBall
      change dist x c≤R
      rwa [Real.dist_eq]
  rw [he,integral_sub_right_eq_self,hEq]

end
end R532
