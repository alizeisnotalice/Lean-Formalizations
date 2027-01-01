module

public import Gap.Geometry.WeakAngularPrimitiveFubini
public import Gap.Angular.ActualHighCutoffBorel

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Moving

open YauGap.Recovery YauGap.Heat YauGap.Geometry YauGap.Selection

set_option maxHeartbeats 1300000 in
/-- The gradient of the true scalar heat primitive is jointly Borel
for time-dependent charges, with the original dynamic upper cutoff. -/
theorem moving_stress_primitive_gradient_borel {n : ℕ} {ρ : Amb n → ℝ}
    {A : Amb n → End n} (hn : 0 < n) (pair : SmoothPair ρ A)
    {W : ℝ → Amb n → ℝ} (hW : Measurable (Function.uncurry W)) {T : ℝ}
    (hInt : ∀ t ∈ Ioc 0 T, Integrable (W t) (weighted ρ)) :
    ∃ G : ℝ × Amb n → Amb n, Measurable G ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        G (t,x) = stressHeatPrimitiveGradient (weighted ρ) (W t) t (cutoffTime t) x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let U := {q : (ℝ × (ℝ × Amb n)) × Amb n | 0 < q.1.2.1}
  let P (q : (ℝ × (ℝ × Amb n)) × Amb n) := (q.1.2.2,(q.1.2.1,q.2))
  let K (q : (ℝ × (ℝ × Amb n)) × Amb n) := roundGradKernel (kernel n q.1.2.1) (q.1.2.2,q.2)
  have hU : MeasurableSet U := by
    change MeasurableSet {q : (ℝ × (ℝ × Amb n)) × Amb n | 0 < q.1.2.1}
    exact measurableSet_lt measurable_const measurable_fst.snd.fst
  have hP : Continuous P := by unfold P; fun_prop
  have hPU : MapsTo P U (spatialHeatDomain n) := fun _ hq => ⟨mem_univ _,hq,mem_univ _⟩
  have hK : ContinuousOn K U := by
    change ContinuousOn ((fun (q : Amb n × (ℝ × Amb n)) =>
      roundGradKernel (kernel n q.2.1) (q.1,q.2.2)) ∘ P) U
    exact (kernel_spatial_grad_smooth hn).continuousOn.comp hP.continuousOn hPU
  let K₀ := U.piecewise K (fun _ => 0)
  have hK₀ : Measurable K₀ := hK.measurable_piecewise continuous_const.continuousOn hU
  let Z (q : (ℝ × (ℝ × Amb n))) := ∫ y, W q.1 y • K₀ (q,y) ∂τ
  have hm : Measurable (fun q : (ℝ × (ℝ × Amb n)) × Amb n => W q.1.1 q.2 • K₀ q) :=
    (hW.comp (measurable_fst.fst.prodMk measurable_snd)).smul hK₀
  have hZ : Measurable Z := (hm.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable
  have he (t l : ℝ) (ht : t ∈ Ioc 0 T) (hl : 0 < l) (x : Amb n) :
      Z (t,l,x) = gradS (stressHeatApply τ (W t) l) x := by
    rw [heat_grad_under_weight hn pair hl (hInt t ht)]
    unfold Z
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change W t y • K₀ ((t,l,x),y) = W t y • K ((t,l,x),y)
      rw [show K₀ ((t,l,x),y) = K ((t,l,x),y) from piecewise_eq_of_mem U K (fun _ => 0) hl]
  let J := {q : (ℝ × Amb n) × ℝ | 0 < q.2 ∧ q.2 < cutoffTime q.1.1}
  let F := fun q : (ℝ × Amb n) × ℝ => timeKernel q.1.1 q.2 • Z (q.1.1,q.2,q.1.2)
  have hJ : MeasurableSet J := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 11/12)).measurable.comp measurable_fst.fst))
  have hD : Measurable (fun q : (ℝ × Amb n) × ℝ => timeKernel q.1.1 q.2) := by
    unfold timeKernel
    fun_prop
  have hF : Measurable F := hD.smul (hZ.comp (measurable_fst.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd)))
  let G := fun z : ℝ × Amb n => ∫ l, J.indicator F (z,l)
  refine ⟨G,(hF.indicator hJ).stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro t ht x
  unfold G stressHeatPrimitiveGradient
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact ae_of_all _ fun l => by
    change J.indicator F ((t,x),l) =
      (Ioo 0 (cutoffTime t)).indicator (fun l => timeKernel t l • gradS (stressHeatApply τ (W t) l) x) l
    have hEq : ((t,x),l) ∈ J ↔ l ∈ Ioo 0 (cutoffTime t) := Iff.rfl
    by_cases hl : l ∈ Ioo 0 (cutoffTime t)
    · rw [indicator_of_mem (hEq.mpr hl),indicator_of_mem hl]
      dsimp only [F]
      rw [he t l ht hl.1 x]
    · rw [indicator_of_notMem (fun h => hl (hEq.mp h)),indicator_of_notMem hl]

/-- Every time-dependent charge with the same a.e. physical value has
the same original primitive gradient. -/
theorem stressHeatPrimitiveGradient_congr {n : ℕ} {τ : Measure (Amb n)}
    {f g : Amb n → ℝ} (hfg : f =ᵐ[τ] g) (t L : ℝ) (x : Amb n) :
    stressHeatPrimitiveGradient τ f t L x = stressHeatPrimitiveGradient τ g t L x := by
  have he (l : ℝ) : stressHeatApply τ f l = stressHeatApply τ g l := by
    funext z
    unfold stressHeatApply
    exact integral_congr_ae (hfg.mono fun y hy => congrArg (fun u => kernel n l z y*u) hy)
  unfold stressHeatPrimitiveGradient
  simp only [he]

end YauGap.Moving
