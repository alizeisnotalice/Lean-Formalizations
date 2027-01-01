module

public import Gap.Moving.HeatBandBootstrap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace YauGap.Moving

theorem logBandDistance_le_iff {B lo hi y : ℝ} (hB : 0 ≤ B) :
    logBandDistance lo hi y ≤ B ↔ lo-B ≤ y ∧ y ≤ hi+B := by
  rw [logBandDistance,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨_,h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨hB,by linarith only [h₁],by linarith only [h₂]⟩

private theorem gaussian_le_shell {r a d : ℝ} (hr : 0 < r) :
    let k := ⌈max 0 (d-a)⌉₊
    d ≤ a+k ∧ Real.exp (-(r*(max 0 (d-a))^2)) ≤ Real.exp (2*r)*Real.exp (-r*k) := by
  let w := max 0 (d-a)
  let k := ⌈w⌉₊
  have hw : 0 ≤ w := le_max_left _ _
  have h₁ : w ≤ k := Nat.le_ceil _
  have h₂ : (k : ℝ) < w+1 := Nat.ceil_lt_add_one hw
  have h₃ : d-a ≤ w := le_max_right _ _
  change d ≤ a+(k:ℝ) ∧ Real.exp (-(r*w^2)) ≤ _
  refine ⟨by linarith only [h₁,h₃],?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₄ : w ≤ w^2+1 := by nlinarith only [sq_nonneg (w-1/2)]
  have h₅ : (k:ℝ) ≤ w^2+2 := by linarith only [h₂,h₄]
  have h₆ := mul_le_mul_of_nonneg_left h₅ hr.le
  linarith only [h₆]

/-- A Gaussian envelope with variable padding, integrated against a logarithmic
occupation measure that assigns at most linear mass to any enlarged sublevel. -/
theorem gaussian_occupation_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : α → ℝ} (hd : Measurable d) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hOcc : ∀ b : ℝ, 0 ≤ b → μ {x | d x ≤ b} ≤ ENNReal.ofReal (L*(1+b)))
    {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(r*(max 0 (d x-a))^2))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (2*r)*L*(1+a)*(1+2/r)/(1-Real.exp (-r/2))) := by
  let q := Real.exp (-r/2)
  let B := Real.exp (2*r)*L*(1+a)*(1+2/r)
  let S := fun k : ℕ => {x : α | d x ≤ a+k}
  let f := fun k : ℕ => (S k).indicator (fun _ => ENNReal.ofReal (Real.exp (2*r)*Real.exp (-r*k)))
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_le hd measurable_const
  have hf (k : ℕ) : AEMeasurable (f k) μ := (measurable_const.indicator (hS k)).aemeasurable
  rw [show Real.exp (2*r)*L*(1+a)*(1+2/r)/(1-Real.exp (-r/2)) = B*(1-q)⁻¹ by
    rfl]
  have hp : ∀ k : ℕ,
      (Real.exp (2*r)*Real.exp (-r*k))*(L*(1+(a+k))) ≤ B*q^k := by
    intro k
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hlin : 1+(a+(k:ℝ)) ≤ (1+a)*(1+(k:ℝ)) := by
      nlinarith only [mul_nonneg ha hk]
    have hexp₂ : Real.exp (-r*(k:ℝ)/2) = q^k := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    have hAux : (1+(k:ℝ))*Real.exp (-r*(k:ℝ)/2) ≤ 1+2/r := by
      have h₁ : (r*(k:ℝ))/2 ≤ Real.exp (r*(k:ℝ)/2) := by linarith only [Real.add_one_le_exp (r*(k:ℝ)/2)]
      have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (-r*(k:ℝ)/2))
      have hInv : Real.exp (r*(k:ℝ)/2)*Real.exp (-r*(k:ℝ)/2)=1 := by
        rw [← Real.exp_add,show r*(k:ℝ)/2 + -r*(k:ℝ)/2 = 0 by ring,Real.exp_zero]
      rw [hInv] at h₂
      have h₃ : (k:ℝ)*Real.exp (-r*(k:ℝ)/2) ≤ 2/r := by
        apply (le_div_iff₀ hr).mpr
        nlinarith only [h₂]
      have h₄ : Real.exp (-r*(k:ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hk) (by norm_num))
      nlinarith only [h₃,h₄]
    calc
      _ ≤ (Real.exp (2*r)*Real.exp (-r*k))*(L*((1+a)*(1+(k:ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin hL) (by positivity)
      _ = (Real.exp (2*r)*L*(1+a)*Real.exp (-r*(k:ℝ)/2))*((1+(k:ℝ))*Real.exp (-r*(k:ℝ)/2)) := by
        have he : Real.exp (-r*(k:ℝ)/2)*Real.exp (-r*(k:ℝ)/2) = Real.exp (-r*k) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring
      _ ≤ (Real.exp (2*r)*L*(1+a)*Real.exp (-r*(k:ℝ)/2))*(1+2/r) :=
        mul_le_mul_of_nonneg_left hAux (by positivity)
      _ = B*q^k := by rw [← hexp₂]; dsimp only [B]; ring
  calc
    _ ≤ ∫⁻ x, ∑' k, f k x ∂μ := by
      apply lintegral_mono
      intro x
      let k := ⌈max 0 (d x-a)⌉₊
      have h := gaussian_le_shell (d := d x) (a := a) hr
      have hk : x ∈ S k := h.1
      have he : f k x = ENNReal.ofReal (Real.exp (2*r)*Real.exp (-r*k)) := by
        exact indicator_of_mem hk (fun _ => ENNReal.ofReal (Real.exp (2*r)*Real.exp (-r*k)))
      exact ((ENNReal.ofReal_le_ofReal h.2).trans_eq he.symm).trans (le_tsum (fun j => f j x) k)
    _ = ∑' k, ∫⁻ x, f k x ∂μ := lintegral_tsum hf
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (B*q^k) := by
      apply tsum_le_tsum
      intro k
      change (∫⁻ x, f k x ∂μ) ≤ ENNReal.ofReal (B*q^k)
      rw [show f k = (S k).indicator _ from rfl,lintegral_indicator (hS k),
        setLIntegral_const]
      refine (mul_le_mul_right (hOcc (a+k) (by positivity)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hp k)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg]
      · rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]
      · intro k
        positivity
      · exact ((summable_geometric_of_lt_one hq₀ hq₁).mul_left B)

end YauGap.Moving
