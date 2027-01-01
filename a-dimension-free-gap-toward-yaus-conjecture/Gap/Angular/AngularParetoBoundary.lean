module

public import Gap.Angular.ParetoRotationPair
public import Gap.Geometry.PhysicalRotationPairBounds
public import Gap.Geometry.PhysicalWeakAngularBorel
public import Gap.Moving.ActualAngularScalarBound

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison YauGap.Transfer

variable {n : ℕ} {ρ G W H J : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 900000 in
/-- Joint Borel angular boundary with arbitrary Borel time-dependent
physical charges. -/
theorem physical_angular_boundary_borel {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) (h : SmoothPair ρ A)
    {f g : X → Amb n → ℝ} (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : X × ℝ => physicalAngularBoundary hn ρ A z.2 (f z.1) (g z.1)) := by
  let d : X → Amb n → Amb n := fun _ _ => 0
  have hd : Measurable (Function.uncurry d) := measurable_const
  obtain ⟨hFs,_,hFt,_,_⟩ := physical_angular_sources_borel h hf hd
  obtain ⟨hGs,_,hGt,_,_⟩ := physical_angular_sources_borel h hg hd
  let Fs y := ρ*f y
  let Gs y := ρ*g y
  let Ft y x := tensorCoordinates (normalChargeTensor ρ A (f y) x)
  let Gt y x := tensorCoordinates (normalChargeTensor ρ A (g y) x)
  have hScalar := physicalRotationHeatPair_borel (u := Fs) (v := Gs) _ angularScalarAction_continuous.measurable hn hFs hGs
  have hTensor := physicalRotationHeatPair_borel (u := Ft) (v := Gt) _ angularTensorAction_continuous.measurable hn hFt hGt
  exact hScalar.sub hTensor

set_option maxHeartbeats 900000 in
/-- Exact additivity for the actual nonnegative angular observations. -/
theorem angularI_split_right (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hG : Charge G) (hW : Charge W) (hH : Charge H) (hJ : Charge J) (hS : W = H+J) :
    RoundNormal.angularI n hn ρ A l (G ∘ radial n) (W ∘ radial n) =
      RoundNormal.angularI n hn ρ A l (G ∘ radial n) (H ∘ radial n)+
      RoundNormal.angularI n hn ρ A l (G ∘ radial n) (J ∘ radial n) := by
  let T := tangentLoss A
  let μ := (round n).prod (tensorHeatLaw n hn l.toNNReal)
  have h₀ := (actual_angles_le_scalar hn p h hl hG hW).1.1
  have h₁ := (actual_angles_le_scalar hn p h hl hG hH).1.1
  have h₂ := (actual_angles_le_scalar hn p h hl hG hJ).1.1
  apply (ENNReal.ofReal_eq_ofReal_iff h₀ (add_nonneg h₁ h₂)).1
  rw [ENNReal.ofReal_add h₁ h₂,← (actual_pair hn p h l hG hW).1,
    ← (actual_pair hn p h l hG hH).1,← (actual_pair hn p h l hG hJ).1]
  let μ₀ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ₀ := tensorHeatLaw_probability hn _
  let : SigmaFinite μ₀ := IsFiniteMeasure.toSigmaFinite μ₀
  let : SFinite μ₀ := inferInstance
  have hF := (rho_charge p h).mul hG
  have hW' := (rho_charge p h).mul hW
  have hH' := (rho_charge p h).mul hH
  have hJ' := (rho_charge p h).mul hJ
  have hT := tangent_obs hn h
  rw [pair_joint hn l hF hW' hT,pair_joint hn l hF hH' hT,pair_joint hn l hF hJ' hT,
    ← lintegral_add_left (measurable_pair hF hH' hT)]
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)] with z hz
  have hx : ‖(z : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n := hz
  let y := (z.2 : End n) z.1
  have hy : ‖y‖ = Real.sqrt n := by unfold y; rwa [Unitary.norm_map]
  have hRaw : (ρ*W) y*T z.1 z.2 = (ρ*H) y*T z.1 z.2+(ρ*J) y*T z.1 z.2 := by
    simp only [hS,Pi.mul_apply,Pi.add_apply]
    ring
  change ENNReal.ofReal ((ρ*G) z.1)*ENNReal.ofReal ((ρ*W) y*T z.1 z.2) = _
  rw [hRaw,ENNReal.ofReal_add (mul_nonneg (hH'.pos _ hy) (hT.pos _ hx _))
    (mul_nonneg (hJ'.pos _ hy) (hT.pos _ hx _)),mul_add]
  rfl

end YauGap.Geometry
