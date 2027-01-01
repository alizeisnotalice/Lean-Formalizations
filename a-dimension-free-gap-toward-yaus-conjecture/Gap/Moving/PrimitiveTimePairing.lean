module

public import Gap.Moving.ParetoPrimitive
public import Gap.Moving.ActualBandJointMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- Exchange the receiving and source measures in the actual moving
heat primitive and use its exact Pareto representation. -/
theorem primitive_time_pairing {n : ℕ} (hn : 0 < n)
    {μ ν : Measure (Amb n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l)*
      (∫⁻ y, positiveKernel n (l,x,y) ∂ν)) ∂μ) =
      ∫⁻ y, movingPareto (fun z => ∫⁻ l in Ioo 0 (z*t), ∫⁻ x, positiveKernel n (l,y,x) ∂μ) ∂ν := by
  let P := fun l : ℝ => ENNReal.ofReal (timeKernel t l)
  let F := fun p : ℝ × (Amb n × Amb n) => P p.1*positiveKernel n p
  have hP : Measurable P := by unfold P timeKernel; fun_prop
  have hF : Measurable F := (hP.comp measurable_fst).mul (positiveKernel_measurable hn)
  let D := volume.restrict (Ioi (0:ℝ))
  have h₁ : (∫⁻ x, ∫⁻ l, P l*(∫⁻ y, positiveKernel n (l,x,y) ∂ν) ∂D ∂μ) =
      ∫⁻ x, ∫⁻ l, ∫⁻ y, F (l,x,y) ∂ν ∂D ∂μ := by
    congr 1
    funext x
    congr 1
    funext l
    have h := (positiveKernel_measurable hn).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable (fun y : Amb n => (l,x,y)))
    exact (lintegral_const_mul (P l) h).symm
  rw [h₁]
  have hX : Measurable (fun p : Amb n × ℝ => ∫⁻ y, F (p.2,p.1,y) ∂ν) :=
    (hF.comp (((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) :
        Measurable (fun q : (Amb n × ℝ) × Amb n => (q.1.2,q.1.1,q.2)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hX.aemeasurable]
  have h₂ : (∫⁻ l, ∫⁻ x, ∫⁻ y, F (l,x,y) ∂ν ∂μ ∂D) =
      ∫⁻ l, ∫⁻ y, ∫⁻ x, F (l,x,y) ∂μ ∂ν ∂D := by
    apply lintegral_congr
    intro l
    exact lintegral_lintegral_swap (hF.comp (measurable_const.prodMk measurable_id :
      Measurable (fun p : Amb n × Amb n => (l,p)))).aemeasurable
  rw [h₂]
  have hY : Measurable (fun p : ℝ × Amb n => ∫⁻ x, F (p.1,x,p.2) ∂μ) :=
    (hF.comp (((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) :
        Measurable (fun q : (ℝ × Amb n) × Amb n => (q.1.1,q.2,q.1.2)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hY.aemeasurable]
  apply lintegral_congr
  intro y
  let G := fun l : ℝ => ∫⁻ x, positiveKernel n (l,y,x) ∂μ
  have hG : Measurable G := ((positiveKernel_measurable hn).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
      Measurable (fun p : ℝ × Amb n => (p.1,y,p.2)))).lintegral_prod_right'
  rw [show (movingPareto (fun z => ∫⁻ l in Ioo 0 (z*t), G l)) =
    ∫⁻ l in Ioi (0:ℝ), P l*G l from movingPareto_primitive ht hG]
  apply lintegral_congr
  intro l
  have h : Measurable (fun x : Amb n => positiveKernel n (l,y,x)) :=
    (positiveKernel_measurable hn).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
      Measurable (fun x : Amb n => (l,y,x)))
  change (∫⁻ x, P l*positiveKernel n (l,x,y) ∂μ) = P l*G l
  simp_rw [positiveKernel_symm l _ y]
  exact lintegral_const_mul _ h

end YauGap.Moving
