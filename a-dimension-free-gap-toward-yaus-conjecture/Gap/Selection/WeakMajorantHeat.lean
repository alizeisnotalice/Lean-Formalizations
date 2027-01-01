module

public import Gap.Selection.AmplitudeTail

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The dual generator bound for a finite positive measure. This formulation
also permits rough spectral components in the closed intrinsic graph. -/
def WeakMajorant (ν : Measure (Amb n)) (A : Amb n → End n) : Prop :=
  ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → (∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) →
    (∫ x, Lop A f x ∂ν) ≤ (3/2)*(∫ x, f x ∂ν)

theorem firstVariationDensity_nonneg {ν : Measure (Amb n)}
    (hn : 0 < n) (hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : 0 ≤ firstVariationDensity ν t x :=
  integral_nonneg_of_ae (hν.mono fun y hy => (kernel_positive hn ht hx hy).le)

theorem weakMajorant_heat_mono {ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hn : 0 < n) (hPair : SmoothPair ρ A) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    (hW : WeakMajorant ν A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    MonotoneOn (fun t => Real.sqrt t * Real.exp ((3/2)*t) * firstVariationDensity ν t x) (Ioi 0) := by
  apply weighted_heat_density_monotone
  intro t ht
  let k := kernel n t x
  have hk := kernel_slice hn ht x
  have hk₀ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 ≤ k y :=
    (kernel_positive hn ht hx hy).le
  let hνP := finite_round_param hν
  have hi := hνP.integrable hk.continuous
  have hj := hνP.integrable (contDiff_lapS hk).continuous
  have hl := hνP.integrable (continuous_Lop hPair.2.1.continuous hk)
  have hMat : -(1/(2*t))*(∫ y, k y ∂ν) ≤ (∫ y, lapS k y ∂ν) + ∫ y, Lop A k y ∂ν := by
    rw [← integral_const_mul,← integral_add hj hl]
    apply integral_mono_ae (hi.const_mul _) (hj.add hl)
    filter_upwards [hν] with y hy
    change -(1/(2*t))*k y ≤ lapS k y+Lop A k y
    have h := complement_lower hn ht hx hy (hPair.2.2.2 y hy).2.1
    convert h using 1 <;> ring
  have hL := hW k hk hk₀
  have hD : HasDerivAt (fun t => firstVariationDensity ν t x) (∫ y, lapS k y ∂ν) t := by
    have h := firstVariationDensity_heat hn hν ht hx
    rw [finite_round_lap_heat_density hn hν ht hx] at h
    apply h.congr_deriv
    unfold Heat.flow
    apply integral_congr_ae
    filter_upwards [hν] with y hy
    simp only [mul_one]
    exact (series_deriv_t hn 0 0 ht (coord x y)).unique (kernel_heat hn hx hy ht)
  exact ⟨_,hD,by change -((3/2)+1/(2*t))*(∫ y,k y ∂ν) ≤ _; linarith only [hMat,hL]⟩

theorem weakMajorant_heat_le {ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hn : 0 < n) (hPair : SmoothPair ρ A) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    (hw : WeakMajorant ν A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    firstVariationDensity ν t x ≤ Real.exp (3/2)/Real.sqrt t * firstVariationDensity ν 1 x := by
  let f (r : ℝ) := firstVariationDensity ν r x
  have hf : 0 ≤ f t := firstVariationDensity_nonneg hn hν ht hx
  have hm := weakMajorant_heat_mono hn hPair hν hw hx ht (show (1:ℝ) ∈ Ioi 0 by norm_num) ht₁
  change Real.sqrt t * Real.exp ((3/2)*t)*f t ≤ Real.sqrt 1*Real.exp ((3/2)*1)*f 1 at hm
  rw [Real.sqrt_one,one_mul,mul_one] at hm
  change f t ≤ Real.exp (3/2)/Real.sqrt t*f 1
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr ht)]
  calc
    f t*Real.sqrt t ≤ Real.sqrt t*Real.exp ((3/2)*t)*f t := by
      rw [mul_comm (f t),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hf (Real.one_le_exp (by positivity))) (Real.sqrt_nonneg _)
    _ ≤ _ := hm

theorem weakMajorant_heat_compare {ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hn : 0 < n) (hPair : SmoothPair ρ A) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    (hw : WeakMajorant ν A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 ≤ l) :
    firstVariationDensity ν 1 x ≤ Real.sqrt (1+l)*Real.exp ((3/2)*l) *
      heatApply (kernel n) l (firstVariationDensity ν 1) x := by
  let u := firstVariationDensity ν
  have he : heatApply (kernel n) l (u 1) x = u (1+l) x := by
    rcases hl.eq_or_lt with h₀|hpos
    · subst l
      simp [heatApply]
    · have h := weightedHeatDensity_semigroup hn hν zero_lt_one hpos
        (w := fun _ => (1:ℝ)) continuous_const hx
      have hEq : weightedHeatDensity (kernel n) ν (fun _ => 1) = u := by
        funext r y
        simp [weightedHeatDensity,u,firstVariationDensity]
      rw [hEq,add_comm l] at h
      exact h
  change u 1 x ≤ _ * _ * heatApply (kernel n) l (u 1) x
  rw [he]
  have hM := weakMajorant_heat_mono hn hPair hν hw hx
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (mem_Ioi.mpr (by positivity : 0 < 1+l)) (by linarith)
  change Real.sqrt 1 * Real.exp ((3/2)*1) * u 1 x ≤
    Real.sqrt (1+l) * Real.exp ((3/2)*(1+l)) * u (1+l) x at hM
  simp only [Real.sqrt_one,one_mul,mul_one] at hM
  rw [show (3/2 : ℝ)*(1+l) = (3/2)+(3/2)*l by ring,Real.exp_add] at hM
  apply le_of_mul_le_mul_left _ (Real.exp_pos (3/2))
  convert hM using 1 <;> ring

end YauGap.Selection
