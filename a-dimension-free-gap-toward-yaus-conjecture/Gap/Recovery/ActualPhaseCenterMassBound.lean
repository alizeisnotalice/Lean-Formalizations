module
public import Gap.Recovery.ActualPhaseCenterRestriction
public import Gap.Recovery.BorelNormalHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison Transfer
open scoped ENNReal ContDiff NNReal InnerProductSpace Topology
set_option maxHeartbeats 2200000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
  {s T : ℝ} {ι : Type*}

def actualPhaseCenterMassConstant (ε : ℝ) : ℝ :=
  24*64*Real.exp 1935000*max 1 ((ε⁻¹)^(3/4:ℝ))

theorem actualPhaseCenterMassConstant_nonneg (ε : ℝ) :
    0≤actualPhaseCenterMassConstant ε := by
  unfold actualPhaseCenterMassConstant
  exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))

/-- The actual center mass is exactly the scalar rotation heat of
the original restricted physical charge. -/
theorem actual_phase_center_mass_eq (hn : 0<n) {l : ℝ} (hl : 0<l)
    {w : Amb n→ℝ} (hw : Measurable w) {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    centerNormalMass hn l w x=heatApply (kernel n) l w x :=
  scalarRotationHeat_eq_heatApply_borel hn hl hw hx

/-- M6 controls the exact actual P25 center density, including the
full larger square-band support. -/
theorem actual_phase_center_mass_bound (X : CommonPhysicalSources hn p h s ι)
    (B : Transport.Range X (1/256) 64 T)
    {W : Amb n→ℝ} (hW : Charge W) (hLaw : raw (ρ*W)=X.law)
    {ε t : ℝ} (hε : 0<ε) (ht : t∈Ioc 0 T)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    centerNormalMass hn (ε*t) (ρ*actualPhaseRestrictedWeight X W t) x≤
      actualPhaseCenterMassConstant ε*(s/t) := by
  have hmask := (actualPhaseCenterBump_mask X B).mask t ht
  let u := ρ*W
  have hu := (rho_charge p h).mul hW
  have hR : Charge (ρ*actualPhaseRestrictedWeight X W t) := (rho_charge p h).mul (hW.mul hmask.charge)
  rw [actual_phase_center_mass_eq hn (mul_pos hε ht.1) hR.meas hx,
    show ρ*actualPhaseRestrictedWeight X W t=u*actualPhaseCenterBump X t by
      unfold actualPhaseRestrictedWeight u;rw [mul_assoc]]
  have hb := heat_mask (Transport.band_measurable X B.hs.le (1/256) 64 t)
    hu hmask hn (mul_pos hε ht.1) hx
  change _≤1*measureHeat ((raw (ρ*W)).restrict (centralBand (1/256) 64 s X.scale t)) (ε*t) x at hb
  rw [hLaw,one_mul] at hb
  have hh := common_band_heat_uniform X B.hs B.hc B.hcc ht.1 (mul_pos hε ht.1)
    (B.time ht).1 (B.time ht).2 hx
  refine hb.trans (hh.trans_eq ?_)
  have he : t/(ε*t)=ε⁻¹ := by field_simp [ht.1.ne',hε.ne']
  rw [he,actualPhaseCenterMassConstant]
  ring

end YauGap.Recovery
