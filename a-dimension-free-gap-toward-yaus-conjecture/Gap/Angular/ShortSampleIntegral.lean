module

public import Gap.Angular.CommonShortNormalTimeBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace YauGap.Geometry

open YauGap.Moving YauGap.Comparison YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Heat

/-- The actual finite label law: the normal weights occur only once,
and no cardinal of the label set enters the squared costs. -/
theorem short_sample_integral {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] [MeasurableSingletonClass κ] {σ : Measure X} [SFinite σ]
    {T : ℝ} (F : ℝ → X → ℝ) (r : X → κ → ℝ) (V : (ℝ×X)×κ → ℝ)
    (hmF : Measurable (Function.uncurry F)) (hmr : ∀ i,Measurable (r · i))
    (hmV : Measurable V) (hr : ∀ x i,0≤r x i) (hf : ∀ t∈Ioc 0 T,∀x,0≤F t x) :
    let μ := ((logTime T).prod σ).prod (Measure.count : Measure κ)
    let w := fun q : (ℝ×X)×κ=>max 0 (F q.1.1 q.1.2)*r q.1.2 q.2
    (∫⁻ q,ENNReal.ofReal (w q*(V q)^2) ∂μ)=
      ∫⁻t,∫⁻ x,ENNReal.ofReal (F t x*(∑ i,r x i*(V ((t,x),i))^2)) ∂σ ∂logTime T := by
  intro μ w
  have hrm:Measurable (fun q:X×κ=>r q.1 q.2):=by
    apply measurable_from_prod_countable_left
    intro i
    exact hmr i
  have hw:Measurable w:=((measurable_const.max (hmF.comp measurable_fst))).mul
    (hrm.comp (measurable_fst.snd.prodMk measurable_snd))
  let Z:=fun q=>(ENNReal.ofReal (w q*(V q)^2))
  have hz:Measurable Z:=(hw.mul (hmV.pow_const 2)).ennreal_ofReal
  change (∫⁻q,Z q ∂μ)=_
  unfold μ
  rw [lintegral_prod _ hz.aemeasurable,lintegral_prod _ hz.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_time T] with t ht
  apply lintegral_congr
  intro x
  rw [lintegral_count,tsum_fintype]
  unfold Z w
  simp only [Prod.fst,Prod.snd]
  rw [max_eq_right (hf t ht x),Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _=>mul_nonneg (hf t ht x) (mul_nonneg (hr x i) (sq_nonneg _)))]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ring

end YauGap.Geometry
