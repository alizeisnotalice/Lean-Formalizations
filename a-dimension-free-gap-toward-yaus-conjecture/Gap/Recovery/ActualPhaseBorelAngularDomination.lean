module
public import Gap.Recovery.PositiveAngularKernel
public import Gap.Recovery.AnnulusAngleRow
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 2000000

/-- Signed actual angular form is dominated by the positive angular
form for bounded Borel fields. No smoothing or pointwise values of
a weak derivative are required. -/
theorem phase_angular_abs_le_positive {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (h:SmoothPair ρ A){V G:Amb n→ℝ}(hVm:Measurable V)
    {t C M:ℝ}(ht:0<t)(hC:0≤C)(hM:0≤M)
    (hV:∀x,‖x‖=Real.sqrt n→V x∈Icc 0 M)
    (hG:∀x,‖x‖=Real.sqrt n→|G x|≤C*V x):
    |RoundNormal.angularI n hn ρ A t (G∘radial n) (G∘radial n)|≤
      C^2*RoundNormal.angularI n hn ρ A t (V∘radial n) (V∘radial n):=by
  let S:=Metric.sphere (0:Amb n) 1
  let L:=roundRotationHeatLaw n hn
  let μ:=L.law t
  let ν:=RoundNormal.pairMeasure L ρ (Real.sqrt n) t
  let R:=fun p:S×RoundRotationGroup n=>L.roundRotation p.2 p.1
  let a:=RoundNormal.rotationTangentAngle n hn A
  let j:=fun (W:Amb n→ℝ) (p:S×RoundRotationGroup n)=>W (radial n p.1)*W (radial n (R p))*a p
  have hR:Continuous R:=by
    apply continuous_induced_rng.mpr
    change Continuous (fun p:S×RoundRotationGroup n=>(p.2:End n) p.1.val)
    exact (continuous_subtypeVal.comp continuous_snd).clm_apply (continuous_subtypeVal.comp continuous_fst)
  let ρ₀:S→ℝ:=ρ∘radial n
  have hρ₀:Continuous ρ₀:=h.1.continuous.comp (continuous_radial n)
  let _ : IsProbabilityMeasure μ:=L.probability t ht
  let area:=Rotation.sphericalProbability (Amb n)
  have hden:Integrable (fun p:S×RoundRotationGroup n=>ρ₀ p.1*ρ₀ (R p)) (area.prod μ):=
    ((hρ₀.comp continuous_fst).mul (hρ₀.comp hR)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let _ : IsFiniteMeasure ν:=by
    unfold ν RoundNormal.pairMeasure weightedRotationMeasure
    exact isFiniteMeasure_withDensity_ofReal hden.2
  have ha:Continuous a:=rotationTangentAngle_continuous hn h
  have hVj:Integrable (j V) ν:=by
    let w:=fun p:S×RoundRotationGroup n=>V (radial n p.1)*V (radial n (R p))
    have hwm:Measurable w:=(hVm.comp ((continuous_radial n).comp continuous_fst).measurable).mul
      (hVm.comp ((continuous_radial n).comp hR).measurable)
    have hb:∀ᵐ p∂ν,‖w p‖≤M^2:=Eventually.of_forall fun p=>by
      have h1:=hV _ (norm_radial p.1)
      have h2:=hV _ (norm_radial (R p))
      unfold w
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1),pow_two]
      exact mul_le_mul h1.2 h2.2 h2.1 hM
    exact ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.bdd_mul hwm.aestronglyMeasurable hb
  have hDom (p:S×RoundRotationGroup n):|j G p|≤C^2*j V p:=by
    have hA:=round_rotationTangentAngle_nonneg hn h p
    have h1:=hG _ (norm_radial p.1)
    have h2:=hG _ (norm_radial (R p))
    have hV1:=hV _ (norm_radial p.1)
    unfold j
    rw [abs_mul,abs_mul,abs_of_nonneg hA]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC hV1.1)) hA).trans_eq (by ring)
  change |∫p,j G p ∂ν|≤C^2*(∫p,j V p ∂ν)
  rw [←integral_const_mul]
  exact (abs_integral_le_integral_abs (μ:=ν) (f:=j G)).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _=>abs_nonneg _) (hVj.const_mul _) (Eventually.of_forall hDom))
end YauGap.Recovery
