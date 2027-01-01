module

public import Gap.Selection.PotentialDyadicCap

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

/-- The identity with a smooth plateau near zero, for each fixed positive width. -/
def plateauIdentity (δ x : ℝ) := x * amplitudeCutoff δ x

theorem plateauIdentity_smooth (δ : ℝ) : ContDiff ℝ ∞ (plateauIdentity δ) :=
  contDiff_id.mul (amplitudeCutoff_smooth δ)

theorem plateauIdentity_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |plateauIdentity δ x-x| ≤ δ := by
  by_cases hx : δ ≤ |x|
  · rw [plateauIdentity,amplitudeCutoff_eq_one hδ hx,mul_one,sub_self,abs_zero]
    exact hδ.le
  have h := amplitudeCutoff_range hδ x
  rw [plateauIdentity,show x*amplitudeCutoff δ x-x = x*(amplitudeCutoff δ x-1) by ring,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith only [h.1,h.2]))).trans
    (le_of_not_ge hx)

theorem plateauIdentity_deriv (δ x : ℝ) :
    deriv (plateauIdentity δ) x = amplitudeCutoff δ x+x*deriv (amplitudeCutoff δ) x := by
  change deriv (id * amplitudeCutoff δ) x = _
  simpa only [plateauIdentity,id_eq,one_mul] using
    ((hasDerivAt_id x).mul (((amplitudeCutoff_smooth δ).differentiable (by simp) x).hasDerivAt)).deriv

theorem plateauIdentity_deriv_zero {δ x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ δ/2) :
    deriv (plateauIdentity δ) x = 0 := by
  rw [plateauIdentity_deriv,amplitudeCutoff_eq_zero hδ hx,
    amplitudeCutoff_deriv_zero hδ (Or.inl hx),mul_zero,zero_add]

theorem plateauIdentity_deriv_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ δ > 0, ∀ x, |deriv (plateauIdentity δ) x| ≤ B := by
  obtain ⟨K,hK,hD⟩ := amplitudeCutoff_deriv_bound
  refine ⟨1+K,by linarith only [hK],?_⟩
  intro δ hδ x
  rw [plateauIdentity_deriv]
  by_cases hx : δ ≤ |x|
  · rw [amplitudeCutoff_eq_one hδ hx,amplitudeCutoff_deriv_zero hδ (Or.inr hx),mul_zero,add_zero,abs_one]
    linarith only [hK]
  calc
    _ ≤ |amplitudeCutoff δ x| + |x * deriv (amplitudeCutoff δ) x| := abs_add_le _ _
    _ ≤ 1+δ*(K/δ) := by
      have h := amplitudeCutoff_range hδ x
      rw [abs_of_nonneg h.1,abs_mul]
      exact add_le_add h.2 (mul_le_mul (le_of_not_ge hx) (hD δ hδ x) (abs_nonneg _) hδ.le)
    _ = _ := by field_simp [hδ.ne']

theorem plateauIdentity_deriv_cap_bound {B δ : ℝ}
    (hB : ∀ x, |deriv (plateauIdentity δ) x| ≤ B) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (x : ℝ) :
    (deriv (plateauIdentity δ) x)^2 ≤ (4*B^2/δ^2)*squareCap 1 x := by
  by_cases hx : |x| ≤ δ/2
  · rw [plateauIdentity_deriv_zero hδ hx,zero_pow (by decide)]
    exact mul_nonneg (by positivity) (le_min (sq_nonneg _) (sq_nonneg _))
  have hx' : (δ/2)^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (show 0 ≤ δ/2 by positivity) (le_of_not_ge hx) 2
  have hcap : (δ/2)^2 ≤ squareCap 1 x := le_min hx'
    (pow_le_pow_left₀ (show 0 ≤ δ/2 by positivity) (show δ/2 ≤ 1 by linarith only [hδ₁]) 2)
  have hd : (deriv (plateauIdentity δ) x)^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  calc
    _ ≤ B^2 := hd
    _ = (4*B^2/δ^2)*(δ/2)^2 := by field_simp [hδ.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (by positivity)

def plateauEnergy (δ x : ℝ) := (deriv (plateauIdentity δ) x)^2

def plateauPrimitive (δ x : ℝ) := ∫ t : ℝ in 0..x, plateauEnergy δ t

def plateauAverage (δ x : ℝ) := ∫ t : ℝ in 0..1, plateauEnergy δ (t*x)

theorem plateauEnergy_smooth (δ : ℝ) : ContDiff ℝ ∞ (plateauEnergy δ) :=
  ((contDiff_infty_iff_deriv.mp (plateauIdentity_smooth δ)).2).pow 2

theorem plateauPrimitive_hasDerivAt (δ x : ℝ) :
    HasDerivAt (plateauPrimitive δ) (plateauEnergy δ x) x := by
  have hc := (plateauEnergy_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem plateauPrimitive_smooth (δ : ℝ) : ContDiff ℝ ∞ (plateauPrimitive δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (plateauPrimitive_hasDerivAt δ x).differentiableAt,?_⟩
  rw [funext fun x => (plateauPrimitive_hasDerivAt δ x).deriv]
  exact plateauEnergy_smooth δ

theorem plateauPrimitive_eq (δ x : ℝ) : plateauPrimitive δ x = x*plateauAverage δ x := by
  by_cases h : x = 0
  · simp [h,plateauPrimitive]
  rw [plateauPrimitive,plateauAverage,intervalIntegral.integral_comp_mul_right (plateauEnergy δ) h,
    zero_mul,one_mul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem plateauAverage_zero {δ x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ δ/2) :
    plateauAverage δ x = 0 := by
  have h : (∫ t : ℝ in 0..1, plateauEnergy δ (t*x)) = ∫ _ : ℝ in 0..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hy : |t*x| ≤ δ/2 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx
    simp only [plateauEnergy,plateauIdentity_deriv_zero hδ hy,zero_pow (by decide : 2 ≠ 0)]
  simpa only [plateauAverage,intervalIntegral.integral_zero] using h

theorem plateauAverage_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (plateauAverage δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ))).contDiffAt.congr_of_eventuallyEq
    have hE := continuous_abs.continuousAt.eventually_lt continuousAt_const
      (show |(0:ℝ)| < δ/2 by rw [abs_zero]; positivity)
    exact hE.mono fun y hy => plateauAverage_zero hδ hy.le
  · have h := ((plateauPrimitive_smooth δ).contDiffAt (x := x)).div
      ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).contDiffAt) hx
    apply h.congr_of_eventuallyEq
    exact (eventually_ne_nhds hx).mono fun y hy => by
      change plateauAverage δ y = plateauPrimitive δ y/y
      rw [plateauPrimitive_eq,eq_div_iff hy,mul_comm]

theorem plateauAverage_bounds {B δ : ℝ} (hB : ∀ x, |deriv (plateauIdentity δ) x| ≤ B)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (x : ℝ) :
    0 ≤ plateauAverage δ x ∧ plateauAverage δ x ≤ (4*B^2/δ^2)*squareCap 1 x := by
  have hc := (plateauEnergy_smooth δ).continuous.comp (continuous_id.mul_const x)
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  · calc
      _ ≤ ∫ _ : ℝ in 0..1, (4*B^2/δ^2)*squareCap 1 x := by
        apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1) intervalIntegrable_const
        intro t ht
        have ht' : |t*x| ≤ |x| := by
          rw [abs_mul,abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        have hSq : (t*x)^2 ≤ x^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht' 2
        exact (plateauIdentity_deriv_cap_bound hB hδ hδ₁ (t*x)).trans
          (mul_le_mul_of_nonneg_left (min_le_min hSq le_rfl) (by positivity))
      _ = _ := by simp

end YauGap.Selection
