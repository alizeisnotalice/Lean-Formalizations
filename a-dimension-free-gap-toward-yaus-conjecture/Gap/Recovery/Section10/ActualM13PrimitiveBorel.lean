module
public import Gap.Recovery.Section10.ActualM13PrimitiveSplit
public import Gap.Geometry.CommonInitialRealW20

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison
open scoped ENNReal NNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Joint Borel representatives for the actual full and high omitted
primitive gradients. Both use precisely the chosen common charge. -/
theorem actual_m13_primitive_borel (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) {W : Amb n → ℝ}
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) :
    ∃ U V : ℝ × Amb n → Amb n, Measurable U ∧ Measurable V ∧
       (∀ t ∈ Ioc 0 T, ∀ x, U (t,x) =
         stressHeatPrimitiveGradient (weighted ρ) Q.weight t (η*t) x) ∧
       (∀ t ∈ Ioc 0 T, ∀ x, V (t,x) =
         stressHeatPrimitiveGradient (weighted ρ) (commonOmittedWeight Q t) t (η*t) x) := by
  let τ := weighted ρ
  let H := commonRetainedWeight Q W
  let G (t:ℝ) (x:Amb n) := W x-H t x
  have hWi : Integrable W τ := (commonWeight_integrable Q B.hs.le).congr hWL.symm
  have hm : Measurable (Function.uncurry (fun _ : ℝ => W)) := hW.meas.comp measurable_snd
  have hH := common_retained_charge_measurable Q B.hs hW
  have hGm : Measurable (Function.uncurry G) := hm.sub hH
  have hGE (t:ℝ) (ht:t∈Ioc 0 T): G t =ᵐ[τ] commonOmittedWeight Q t := by
    filter_upwards [hWL] with x hx
    change W x-(1-sharpHighMovingCutoff s t (Q.scale t) x)*W x =
      Q.weight x*sharpHighMovingCutoff s t (Q.scale t) x
    rw [hx]; ring
  have hGi (t:ℝ)(ht:t∈Ioc 0 T): Integrable (G t) τ := by
    have hJ := common_omitted_jet Q B.hs ht.1 (B.time ht).1
    let _ : IsProbabilityMeasure τ := pair.2.2.1.1
    exact ((hJ.1.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable (by norm_num)).congr (hGE t ht).symm
  obtain ⟨U,hU,hUE⟩ := variable_stress_primitive_gradient_borel hn pair hm (T:=T)
    (fun t => η*t) (measurable_const.mul measurable_id) (fun _ _=> hWi)
  obtain ⟨V,hV,hVE⟩ := variable_stress_primitive_gradient_borel hn pair hGm
    (fun t=>η*t) (measurable_const.mul measurable_id) hGi
  exact ⟨U,V,hU,hV,fun t ht x=>(hUE t ht x).trans
    (stressHeatPrimitiveGradient_congr hWL _ _ _),
    fun t ht x=>(hVE t ht x).trans (stressHeatPrimitiveGradient_congr (hGE t ht) _ _ _)⟩

end YauGap.Recovery
