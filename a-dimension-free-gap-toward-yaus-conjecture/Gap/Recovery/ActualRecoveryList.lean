module

public import Gap.Endpoint.CommonRetainedActivationMass
public import Gap.Recovery.ActualRecoveryChargeBudget
public import Gap.Recovery.PhysicalRecoveryNested
public import Gap.Recovery.IntegrableRowChargeRecovery

@[expose] public noncomputable section

namespace YauGap.Recovery

open Geometry Endpoint Selection Moving MeasureTheory Set Filter
open scoped ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}

/-- The original normalized response-chain and exact activated density
define the recovery list; no new center, weight, amplitude or law is selected. -/
def actualRecoveryList (pair : SmoothPair ρ A) (hs : 0 < s)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS a x)
    (I : Finset ℕ) (T K : ℝ) (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ)
    (hctx : ∀ i, Measurable (Function.uncurry (ctx i))) : RecoveryGradientList n ℕ where
  indices := I
  weight i := ENNReal.ofReal (amplitudeLevel i)^2
  T := T
  s := s
  scale_pos := hs
  ρ := ρ
  density_continuous := pair.1.continuous
  f i := (amplitudeLevel i)⁻¹ • a
  f_smooth i := ha.const_smul ((amplitudeLevel i)⁻¹)
  b i := (amplitudeLevel i)⁻¹ • b
  b_continuous i := by exact (hb.const_smul ((amplitudeLevel i)⁻¹)).continuous
  charge i x hx := by
    rw [congrFun (lapS_smul _ ha) x]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc, mul_comm (ρ x) ((amplitudeLevel i)⁻¹),mul_assoc,hCharge x hx]
    ring
  a i z := (activatedFactor K (ctx i z.1 z.2))^2
  a_measurable i := by
    have hu : Measurable (activatedFactor K) :=
      ((risingCutoff_smooth (1/3) (2/3)).continuous.comp (activationWeight_smooth K).continuous).measurable
    exact (hu.comp (hctx i)).pow_const 2
  patch_finite i t := by
    let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    refine isFiniteMeasure_of_le (weighted ρ) ?_
    conv_rhs => rw [← withDensity_one (μ := weighted ρ)]
    unfold recoveryPatchLaw
    apply withDensity_mono
    filter_upwards [] with x
    change ENNReal.ofReal ((activatedFactor K (ctx i t x))^2) ≤ 1
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_one₀ (risingCutoff_nonneg ..) (risingCutoff_le_one ..)

theorem actualRecoveryList_mass (pair : SmoothPair ρ A) (hs : 0 < s)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS a x)
    (I : Finset ℕ) (T K : ℝ) (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ)
    (hctx : ∀ i, Measurable (Function.uncurry (ctx i))) :
    (actualRecoveryList pair hs a b ha hb hCharge I T K ctx hctx).mass = commonActivatedMass ρ I T K ctx := by
  let L := actualRecoveryList pair hs a b ha hb hCharge I T K ctx hctx
  unfold RecoveryGradientList.mass recoveryBracket commonActivatedMass
  change (∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*(∫⁻ t,(L.patch i t) univ ∂logTime T)) = _
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  change (L.patch i t) univ = _
  rw [RecoveryGradientList.patch,recoveryPatchLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((activatedFactor K (ctx i t x))^2) = _
  exact ENNReal.ofReal_pow (risingCutoff_nonneg ..) 2

/-- The same exact five-variable representative gives all three nested
weak cutoffs and the signed local charge, independently of how the first
jets are represented. This lemma fixes the pointwise plateau and support
used in the recovery law. -/
theorem actualRecoveryList_nested (pair : SmoothPair ρ A) (hs : 0 < s)
    (a b : Amb n → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS a x)
    (I : Finset ℕ) (T K : ℝ) (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ)
    (hctx : ∀ i, Measurable (Function.uncurry (ctx i))) (hK : 0 < K)
    (hf : ∀ i t x, ctx i t x 0 = a x/amplitudeLevel i) :
    let L := actualRecoveryList pair hs a b ha hb hCharge I T K ctx hctx
    let ψ := fun i t x => (recoveryPsiWindow K).value (ctx i t x)
    let β := fun i t x => (recoveryBetaWindow K).value (ctx i t x)
    let η := fun i t x => (recoveryEtaWindow K).value (ctx i t x)
    (∀ i t x, 0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1) ∧
    (∀ i t x, β i t x ≠ 1 → ψ i t x = 0) ∧
    (∀ i t, ∀ᵐ y ∂L.patch i t, ψ i t y=1 ∧ L.f i y ∈ Icc (1/2:ℝ) 3) ∧
    (∀ i t x, 0 < β i t x → L.b i x=L.localRecoveryCharge η i t x) ∧
    (∀ i t x, 0 < η i t x → 0 ≤ L.f i x) := by
  intro L ψ β η
  have hF (i : ℕ) (t : ℝ) (x : Amb n) : L.f i x = ctx i t x 0 := by
    rw [hf]
    change (amplitudeLevel i)⁻¹*a x = a x/amplitudeLevel i
    rw [div_eq_mul_inv,mul_comm]
  have hAct (i : ℕ) (t : ℝ) (x : Amb n) (hP : 0 < L.a i (t,x)) :
      activationWeight K (ctx i t x) ≠ 0 := by
    intro hz
    change 0 < (activatedFactor K (ctx i t x))^2 at hP
    rw [activatedFactor,hz,risingCutoff_zero (by norm_num : (1:ℝ)/3 < 2/3) (by norm_num : (0:ℝ) ≤ 1/3)] at hP
    norm_num at hP
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i t x
    have hp := (recoveryPsiWindow K).value_between (ctx i t x)
    have hb := (recoveryBetaWindow K).value_between (ctx i t x)
    refine ⟨hp.1,?_,hb.2⟩
    by_cases h : ψ i t x = 0
    · rw [h]; exact hb.1
    · have hh := (recovery_windows_nested hK (ctx i t x)).2.1 h
      change β i t x=1 at hh
      rw [hh]; exact hp.2
  · intro i t x h
    by_contra hn
    exact h ((recovery_windows_nested hK (ctx i t x)).2.1 hn)
  · intro i t
    have hM : MeasurableSet {x | L.a i (t,x) = 0} :=
      measurableSet_eq_fun ((L.a_measurable i).comp (measurable_const.prodMk measurable_id)) measurable_const
    have hZero : L.patch i t {x | L.a i (t,x) = 0} = 0 := by
      rw [RecoveryGradientList.patch,recoveryPatchLaw,withDensity_apply _ hM]
      exact lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_mem hM).mono fun x hx => by
        change L.a i (t,x)=0 at hx
        change ENNReal.ofReal (L.a i (t,x))=0
        rw [hx,ENNReal.ofReal_zero])
    have hPos : ∀ᵐ y ∂L.patch i t, L.a i (t,y) ≠ 0 := by
      rw [ae_iff]; simpa only [not_not] using hZero
    filter_upwards [hPos] with y hy
    have hp : 0 < L.a i (t,y) := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hy)
    have hw := hAct i t y hp
    obtain ⟨h0,_,_,_,_⟩ := activationWeight_support hK hw
    exact ⟨(recovery_windows_nested hK (ctx i t y)).1 hw,by
      rw [hF i t y]; exact ⟨by linarith only [h0.1],by linarith only [h0.2]⟩⟩
  · intro i t x hx
    have he := (recovery_windows_nested hK (ctx i t x)).2.2.1 hx.ne'
    change η i t x=1 at he
    unfold RecoveryGradientList.localRecoveryCharge
    rw [he,one_mul]
  · intro i t x hx
    have h0 := ((recovery_windows_nested hK (ctx i t x)).2.2.2 hx.ne').1.1
    rw [hF i t x]
    linarith only [h0]

end YauGap.Recovery
