module
public import Gap.Recovery.ActualPhaseLocalizedHBounds
public import Gap.Recovery.VolumeHOneZeroSet
public import Gap.Endpoint.WeakExteriorTermwise
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace
set_option maxHeartbeats 2100000

/-- On the actual derivative support of the localized source, V is
bounded below. A scaled Young estimate against the M40 weighted
trace thus preserves a small positive parameter, even on rough jets. -/
theorem phase_localized_stress_pair_young {n:ℕ}{ρ V:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A){dH z:Amb n→Amb n}
    (hd:MemLp dH 2 (weighted ρ))(hz:MemLp z 2 (weighted ρ))
    (hVm:Measurable V)(hV:∀ᵐx∂weighted ρ,V x∈Icc (0:ℝ) 2)
    (hS:∀ᵐx∂weighted ρ,dH x≠0→(1/9:ℝ)≤V x)
    {ε:ℝ}(hε:0<ε):
    2*|∫x,⟪A x (dH x),z x⟫_ℝ∂weighted ρ|≤
      ε*(∫x,⟪A x (dH x),dH x⟫_ℝ∂weighted ρ)+
      (9/ε)*(∫x, V x*⟪A x (z x),z x⟫_ℝ∂weighted ρ):=by
  let τ:=weighted ρ
  let M: Set (Amb n):={x|(1/9:ℝ)≤V x}
  have hM:MeasurableSet M:=measurableSet_le measurable_const hVm
  let v:=M.indicator z
  have hv:MemLp v 2 τ:=hz.indicator hM.nullMeasurableSet
  have hA:∀ᵐx∂τ,∀w,0≤⟪A x w,w⟫_ℝ:=pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1
  let b:=Real.sqrt ε
  have hb:0<b:=Real.sqrt_pos.2 hε
  have hb₂:b^2=ε:=Real.sq_sqrt hε.le
  have hB:=weak_stress_pair_abs_le pair (hd.const_smul b) (hv.const_smul b⁻¹)
  have hPair:(∫x,⟪A x ((b • dH) x),(b⁻¹ • v) x⟫_ℝ∂τ)=
      ∫x,⟪A x (dH x),z x⟫_ℝ∂τ:=by
    apply integral_congr_ae
    filter_upwards [hS] with x hx
    simp only [Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
    by_cases hz':x∈M
    · rw [show v x=z x from indicator_of_mem hz' _,←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
    · have hd':dH x=0:=by by_contra hn;exact hz' (hx hn)
      simp [hd']
  have hD: (∫x,⟪A x ((b • dH) x),(b • dH) x⟫_ℝ∂τ)=ε*(∫x,⟪A x (dH x),dH x⟫_ℝ∂τ):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      simp only [Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
      rw [←mul_assoc,←pow_two,hb₂]
  have hZ:(∫x,⟪A x ((b⁻¹ • v) x),(b⁻¹ • v) x⟫_ℝ∂τ)≤
      (9/ε)*(∫x,V x*⟪A x (z x),z x⟫_ℝ∂τ):=by
    rw [←integral_const_mul]
    have hZi:=weak_stress_energy_integrable pair hz
    have hVI:Integrable (fun x=>V x*⟪A x (z x),z x⟫_ℝ) τ:=hZi.bdd_mul hVm.aestronglyMeasurable
      (c:=2) (hV.mono fun _ hx=>by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
    apply integral_mono_ae (weak_stress_energy_integrable pair (hv.const_smul b⁻¹)) (hVI.const_mul _)
    filter_upwards [hV,hA] with x hx hy
    by_cases hz':x∈M
    · have hL:1≤9*V x:=by
        change (1/9:ℝ)≤V x at hz'
        linarith only [hz']
      simp only [Pi.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right,show v x=z x from indicator_of_mem hz' _]
      rw [←mul_assoc,←pow_two,inv_pow,hb₂]
      have hCoeff:ε⁻¹≤(9/ε)*V x:=by
        field_simp [hε.ne']
        exact hL
      exact (mul_le_mul_of_nonneg_right hCoeff (hy (z x))).trans_eq (by ring)
    · simp only [Pi.smul_apply,show v x=0 from indicator_of_notMem hz' _,smul_zero,map_zero,inner_zero_left]
      exact mul_nonneg (by positivity) (mul_nonneg hx.1 (hy _))
  rw [hPair,hD] at hB
  exact hB.trans (add_le_add le_rfl hZ)
end YauGap.Recovery
