module

public import Gap.Recovery.Section10.ActualMovementRealPair

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Pull an actual starting density through the two-variable positive integral. -/
theorem lintegral_withDensity_pair {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (τ:Measure X)(μ:Measure Y)[SFinite μ]
    {u:X→ℝ≥0∞}(hu:Measurable u){F:X×Y→ℝ≥0∞}(hF:Measurable F):
    (∫⁻x,∫⁻y,u x*F (x,y)∂μ∂τ)=(∫⁻x,∫⁻y,F (x,y)∂μ∂τ.withDensity u):=by
  have hM:Measurable (fun x=>∫⁻y,F (x,y)∂μ):=hF.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hu hM]
  apply lintegral_congr
  intro x
  have hX:Measurable (fun y=>F (x,y)):=hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hX]
  rfl

set_option maxHeartbeats 1500000 in
/-- Genuine heat pair with bounded marker and nonnegative starting density. -/
theorem actual_weighted_movement_pair {n:ℕ}(hn:0<n){l:ℝ}(hl:0<l)
    (τ:Measure (Amb n))[IsFiniteMeasure τ](hτ:∀ᵐy∂τ,‖y‖=Real.sqrt n)
    {u m:Amb n→ℝ}(hu:Measurable u)(huB:∀y,u y≤1)
    (hm:Measurable m)(hmB:∀y,m y∈Icc (0:ℝ) 1):
    (∫⁻y,∫⁻x,ENNReal.ofReal (kernel n l x y)*ENNReal.ofReal (u y)*
       ENNReal.ofReal ((m x-m y)^2)∂round n∂τ)=
    ENNReal.ofReal (∫y,∫x,kernel n l x y*(m x-m y)^2∂round n∂τ.withDensity (fun y=>ENNReal.ofReal (u y))):=by
  let ν:=τ.withDensity (fun y=>ENNReal.ofReal (u y))
  have hνDom:ν≤τ:=by
    unfold ν
    conv_rhs=>rw [←withDensity_one (μ:=τ)]
    apply withDensity_mono
    exact Eventually.of_forall fun y=>by
      change ENNReal.ofReal (u y)≤1
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (huB y)
  let _ : IsFiniteMeasure ν:=isFiniteMeasure_of_le _ hνDom
  have hν:∀ᵐy∂ν,‖y‖=Real.sqrt n:=(withDensity_absolutelyContinuous _ _).ae_le hτ
  have hr:=actual_movement_real_pair hn hl ν hν hm hmB
  apply Eq.trans _ hr.symm
  let F:Amb n×Amb n→ℝ≥0∞:=fun q=>ENNReal.ofReal (kernel n l q.1 q.2*(m q.2-m q.1)^2)
  have hPairM:Measurable (fun q:Amb n×Amb n=> (m q.2-m q.1)^2):=
    ((hm.comp measurable_snd).sub (hm.comp measurable_fst)).pow_const _
  have hF:Measurable F:=(((kernel_smooth hn hl).continuous.measurable).mul hPairM).ennreal_ofReal
  have he:=lintegral_withDensity_pair τ (round n) hu.ennreal_ofReal hF
  change _=∫⁻y,∫⁻x,F (y,x)∂round n∂τ.withDensity (fun y=>ENNReal.ofReal (u y))
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [hτ] with y hy
  apply lintegral_congr_ae
  filter_upwards [round_support n] with x hx
  have hs:kernel n l x y=kernel n l y x:=kernel_symm l x y
  have hp:ENNReal.ofReal (kernel n l y x*(m x-m y)^2)=ENNReal.ofReal (kernel n l y x)*ENNReal.ofReal ((m x-m y)^2):=ENNReal.ofReal_mul (kernel_positive hn hl hy hx).le
  change ENNReal.ofReal (kernel n l x y)*ENNReal.ofReal (u y)*ENNReal.ofReal ((m x-m y)^2)=ENNReal.ofReal (u y)*ENNReal.ofReal (kernel n l y x*(m x-m y)^2)
  calc
    _ = ENNReal.ofReal (kernel n l y x)*ENNReal.ofReal (u y)*ENNReal.ofReal ((m x-m y)^2) := congrArg (fun z:ℝ=>ENNReal.ofReal z*ENNReal.ofReal (u y)*ENNReal.ofReal ((m x-m y)^2)) hs
    _ = ENNReal.ofReal (u y)* (ENNReal.ofReal (kernel n l y x)*ENNReal.ofReal ((m x-m y)^2)) := by ac_rfl
    _ = _ := congrArg (fun z:ℝ≥0∞=>ENNReal.ofReal (u y)*z) hp.symm

end YauGap.Recovery
