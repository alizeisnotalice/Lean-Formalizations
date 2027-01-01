module

public import Gap.Geometry.CommonScalarPrimitiveSup
public import Gap.Geometry.RoundPrimitiveIntegratedEnergy

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem logTime_restrict_late_finite {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    IsFiniteMeasure ((logTime T).restrict (Ioi δ)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ,Components.time_map hT,Measure.map_apply Real.measurable_exp measurableSet_Ioi,
    Measure.restrict_apply (Real.measurable_exp measurableSet_Ioi)]
  refine (measure_mono ?_).trans_lt (measure_Ioc_lt_top (a := Real.log δ) (b := Real.log T))
  intro w hw
  exact ⟨(Real.log_lt_iff_lt_exp hδ).mpr hw.1,(Real.le_log_iff_exp_le hT).mpr hw.2⟩

set_option maxHeartbeats 3900000 in
/-- The physical common-band charge has the actual accumulated scalar
primitive from (M:9), with the normalized Dirichlet bound at the same
short heat fraction. The volume jet is obtained through weak Green. -/
theorem common_scalar_primitive_energy (X : CommonPhysicalSources hn p pair s ι)
    {c C T r : ℝ} (B : Transport.Range X c C T) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {g : ℝ → Amb n → ℝ} (hg : Measurable (uncurry g))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ g t x)
    (hLe : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      g t x ≤ (centralBand c C s X.scale t).indicator W x) :
    let U x := s⁻¹*commonScalarHeatPrimitive n (weighted ρ) g r T x
    let D := massConstant C*residence c C
    (∀ x, ‖x‖ = Real.sqrt n → U x ∈ Icc 0 (D*r^gainExponent)) ∧
    ∃ z : RoundDomain n, roundH2Value z =ᵐ[round n] U ∧
      s*‖roundH2Gradient z‖^2 ≤ D*commonBandLength c C*r^gainExponent*(X.law univ).toReal := by
  intro U D
  let μ := round n
  let τ := weighted ρ
  let V t := centralBand c C s X.scale t
  let F t := ρ*g t
  let L t := r*t
  let J t x := Transport.integrateHeat (L t) μ (F t) x
  let P := spatialMass C s r*residence c C
  have hP : 0 ≤ P := by
    have hc := B.hc.trans_le B.hcc
    have hRes := residence_nonneg B.hc B.hcc
    have hr := hr.1
    have := B.hs
    unfold P spatialMass massConstant
    positivity
  have hP' : P = s*(D*r^gainExponent) := by unfold P spatialMass D; ring
  have hSup (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
    common_scalar_primitive_sup X B hr hW hLaw hg hPos hLe x hx
  refine ⟨fun x hx => ⟨mul_nonneg (inv_nonneg.mpr B.hs.le) (hSup x hx).2.1,?_⟩,?_⟩
  · unfold U
    exact (mul_le_mul_of_nonneg_left (hSup x hx).2.2 (inv_nonneg.mpr B.hs.le)).trans_eq
      (by
        change s⁻¹*P = D*r^gainExponent
        rw [hP',← mul_assoc,inv_mul_cancel₀ B.hs.ne',one_mul])
  have hJ (t : ℝ) (x : Amb n) :
      J t x = Transport.integrateHeat (r*t) τ (g t) x := by
    unfold J L Transport.integrateHeat
    apply integral_congr_ae
    exact ae_of_all _ fun l => by
      change (∫ y,kernel n l x y • F t y ∂μ) = ∫ y,kernel n l x y • g t y ∂weighted ρ
      rw [weighted_integral_eq_mul pair]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [F,Pi.mul_apply,smul_eq_mul]; ring
  obtain ⟨N,hN,hS⟩ := actual_common_scale_initial_linear X B.hs
  let δ := c*s/(2*N)
  have hδ : 0 < δ := div_pos (mul_pos B.hc B.hs) (mul_pos (by norm_num) hN)
  have hδ' : N*δ < c*s := by
    unfold δ
    have hEq : N*(c*s/(2*N)) = c*s/2 := by field_simp
    rw [hEq]
    exact half_lt_self (mul_pos B.hc B.hs)
  have hZero (t : ℝ) (ht : t ∈ Ioc 0 T) (hδt : t ≤ δ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      g t x = 0 := by
    have hX := (hS t ht.1 x hx).trans_lt
      ((mul_le_mul_of_nonneg_left hδt hN.le).trans_lt hδ')
    have hNot : x ∉ V t := fun hx => not_lt_of_ge hx.1 hX
    have h := hLe t ht x hx
    rw [indicator_of_notMem hNot] at h
    exact le_antisymm h (hPos t ht x hx)
  let ν := (logTime T).restrict (Ioi δ)
  let : IsFiniteMeasure ν := logTime_restrict_late_finite B.hT hδ
  have hTime : ∀ᵐ t ∂ν, t ∈ Ioc 0 T := ae_restrict_of_ae (ae_time T)
  have hEq (x : Amb n) : (∫ t,J t x ∂ν) = commonScalarHeatPrimitive n τ g r T x := by
    rw [show ν = (logTime T).restrict (Ioi δ) from rfl,← integral_indicator measurableSet_Ioi]
    unfold commonScalarHeatPrimitive
    apply integral_congr_ae
    filter_upwards [ae_time T] with t ht
    by_cases hd : t ∈ Ioi δ
    · rw [indicator_of_mem hd,hJ]
    · rw [indicator_of_notMem hd]
      have he : g t =ᵐ[τ] (0:Amb n → ℝ) := pair.2.2.1.2.1.mono fun y hy =>
        hZero t ht (le_of_not_gt hd) y hy
      unfold Transport.integrateHeat
      have hI (l : ℝ) : (∫ y,kernel n l x y • g t y ∂τ) = 0 := by
        refine (integral_congr_ae (he.mono fun y hy => congrArg (kernel n l x y • ·) hy)).trans ?_
        simp
      simp_rw [hI]
      simp
  have hG : Measurable (uncurry F) := (pair.1.continuous.measurable.comp measurable_snd).mul hg
  have hPm (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      F t x ≤ (V t).indicator (ρ*W) x := by
    have h : F t x ≤ ρ x * (V t).indicator W x :=
      mul_le_mul_of_nonneg_left (hLe t ht x hx) (pair.2.2.2 x hx).1.le
    by_cases hB : x ∈ V t
    · simpa only [F,Pi.mul_apply,indicator_of_mem hB] using h
    · simpa only [F,Pi.mul_apply,indicator_of_notMem hB,mul_zero] using h
  obtain ⟨R',hR'⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn pair.1.continuous.continuousOn
  obtain ⟨M,hM⟩ := hW.bdd
  let C' := max R' 0*max M 0
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hFb (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      F t x ∈ Icc 0 C' := by
    have hρ := (pair.2.2.2 x hx).1.le
    have hρ' : ρ x ≤ max R' 0 :=
      (le_abs_self _).trans (((hR' _ (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_left _ _)))
    have hW' : (V t).indicator W x ≤ max M 0 := by
      by_cases ht' : x ∈ V t
      · rw [indicator_of_mem ht']
        exact (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
      · rw [indicator_of_notMem ht']
        exact le_max_right _ _
    exact ⟨mul_nonneg hρ (hPos t ht x hx),
      mul_le_mul hρ' ((hLe t ht x hx).trans hW') (hPos t ht x hx) (le_max_right _ _)⟩
  have htL : ∀ᵐ t ∂ν, 0 < L t := hTime.mono fun t ht => mul_pos hr.1 ht.1
  have hL' : ∃ B' ≥ 0, ∀ᵐ t ∂ν,L t ≤ B' :=
    ⟨r*T,mul_nonneg hr.1.le B.hT.le,hTime.mono fun t ht => mul_le_mul_of_nonneg_left ht.2 hr.1.le⟩
  have hU (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : (∫ t,J t x ∂ν) ≤ P :=
    (hEq x).le.trans (hSup x hx).2.2
  obtain ⟨z,hz,hGrad⟩ := round_primitive_integrated_energy hn ν hG (measurable_const.mul measurable_id)
    htL hC' (hTime.mono fun t ht => hFb t ht) hL' hP hU
  have hWμ : 0 ≤ᵐ[μ] ρ*W := (round_support n).mono fun x hx =>
    mul_nonneg (pair.2.2.2 x hx).1.le (hW.pos x hx)
  have hWμI : Integrable (ρ*W) μ := by
    have hρW := (rho_charge p pair).mul hW
    obtain ⟨M',hM'⟩ := hρW.bdd
    exact Integrable.of_bound hρW.meas.aestronglyMeasurable M'
      ((round_support n).mono fun x hx => by rw [Real.norm_eq_abs]; exact hM' x hx)
  obtain ⟨hI,hG₀⟩ := common_fixed_band_integral B (round_support n)
    ((rho_charge p pair).mul hW).meas hWμI hWμ
  let H t := ∫ x in V t,ρ x*W x ∂μ
  have hT (t : ℝ) (ht : t ∈ Ioc 0 T) : (∫ x,F t x ∂μ) ≤ H t := by
    rw [show H t = _ from (integral_indicator (Transport.band_measurable X B.hs.le c C t)).symm]
    apply integral_mono_ae
    · exact Integrable.of_bound (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C'
        ((round_support n).mono fun x hx => (Real.norm_of_nonneg (hFb t ht x hx).1).le.trans (hFb t ht x hx).2)
    · exact hWμI.indicator (Transport.band_measurable X B.hs.le c C t)
    · exact (round_support n).mono fun x hx => hPm t ht x hx
  have hH : (∫ t,∫ x,F t x ∂μ ∂ν) ≤ commonBandLength c C*(X.law univ).toReal := by
    have hFI : Integrable (fun t => ∫ x,F t x ∂μ) ν := Integrable.of_bound
      (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable C'
      (hTime.mono fun t ht => by
        have h1 := norm_integral_le_of_norm_le_const
          ((round_support n).mono fun x hx => (Real.norm_of_nonneg (hFb t ht x hx).1).le.trans (hFb t ht x hx).2)
        exact h1.trans_eq (by simp [μ]))
    have hPosH : 0 ≤ᵐ[logTime T] H := ae_of_all _ fun t => integral_nonneg_of_ae (ae_restrict_of_ae hWμ)
    refine (integral_mono_ae hFI hI.integrableOn (hTime.mono fun t ht => hT t ht)).trans ?_
    have he : (∫ x,ρ x*W x ∂μ) = (X.law univ).toReal := by
      rw [← hLaw,raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hWμI hWμ,ENNReal.toReal_ofReal (integral_nonneg_of_ae hWμ)]
      rfl
    rw [← he]
    exact (setIntegral_le_integral hI hPosH).trans hG₀
  let a := s⁻¹ • z
  have hAE : roundH2Value a =ᵐ[μ] U := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul s⁻¹ (roundH2Value z),hz] with x hx hy
    rw [hx]
    change s⁻¹*(roundH2Value z) x = _
    change (roundH2Value z) x = ∫ t,J t x ∂ν at hy
    rw [hy,hEq]
  refine ⟨a,hAE,?_⟩
  have hGrad' := hGrad.trans (mul_le_mul_of_nonneg_left hH hP)
  change s*‖roundH2Gradient (s⁻¹ • z)‖^2 ≤ _
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
  have he : s*(s⁻¹*‖roundH2Gradient z‖)^2 = s⁻¹*‖roundH2Gradient z‖^2 := by field_simp [B.hs.ne'] <;> ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hGrad' (inv_nonneg.mpr B.hs.le)).trans_eq
    (by rw [hP']; field_simp [B.hs.ne'] <;> ring)

end YauGap.Geometry

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_square_scalar_primitive (X : CommonPhysicalSources hn p pair s ι)
    {c C T r : ℝ} (B : Transport.Range X c C T) (hr : r ∈ Ioc 0 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ a, |f a| ≤ 1)
    (hSupp : ∀ a ∉ Icc c C,f a = 0) :
    ∃ g : ℝ → Amb n → ℝ, Measurable (uncurry g) ∧
      (∀ t, g t =ᵐ[weighted ρ] fun x => X.weight x*(f (X.scale t x/s))^2) ∧
      let U x := s⁻¹*commonScalarHeatPrimitive n (weighted ρ) g r T x
      let D := massConstant C*residence c C
      (∀ x, ‖x‖ = Real.sqrt n → U x ∈ Icc 0 (D*r^gainExponent)) ∧
      ∃ z : RoundDomain n, roundH2Value z =ᵐ[round n] U ∧
        s*‖roundH2Gradient z‖^2 ≤ D*commonBandLength c C*r^gainExponent*(X.law univ).toReal := by
  obtain ⟨W,hW,hWL,hLaw⟩ := exists_common_density X B.hs.le
  let g t x := W x*(f (X.scale t x/s))^2
  have hg : Measurable (uncurry g) :=
    (hW.meas.comp measurable_snd).mul ((hf.comp ((X.scale_joint_measurable B.hs.le).div_const _)).pow_const 2)
  have hPos (t : ℝ) (_ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ g t x :=
    mul_nonneg (hW.pos x hx) (sq_nonneg _)
  have hLe (t : ℝ) (_ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      g t x ≤ (centralBand c C s X.scale t).indicator W x := by
    by_cases hS : x ∈ centralBand c C s X.scale t
    · rw [indicator_of_mem hS]
      apply mul_le_of_le_one_right (hW.pos x hx)
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB (X.scale t x/s)) 2
    · rw [indicator_of_notMem hS]
      have he : f (X.scale t x/s) = 0 := hSupp _ fun hh => hS
        ⟨(le_div_iff₀ B.hs).mp hh.1,(div_le_iff₀ B.hs).mp hh.2⟩
      simp [g,he]
  exact ⟨g,hg,fun t => hWL.mono fun x hx => congrArg (·*(f (X.scale t x/s))^2) hx,
    common_scalar_primitive_energy X B hr hW hLaw hg hPos hLe⟩

end YauGap.Geometry
