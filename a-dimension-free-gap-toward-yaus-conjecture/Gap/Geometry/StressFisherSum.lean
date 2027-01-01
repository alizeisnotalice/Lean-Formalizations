module

public import Gap.Geometry.CommonFisherTimeM10

/-! # Convexity of the stress Fisher density under finite positive sums -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ι : Type*}

set_option maxHeartbeats 800000 in
theorem stress_fisher_sum (L : End n) (hS : ∀ u v, ⟪L u,v⟫_ℝ = ⟪u,L v⟫_ℝ)
    (hP : ∀ z, 0 ≤ ⟪L z,z⟫_ℝ) (I : Finset ι) (c W : ι → ℝ) (D : ι → Amb n)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hW : ∀ i ∈ I, 0 ≤ W i) (h0 : ∀ i ∈ I, W i = 0 → D i = 0) :
    let S := ∑ i ∈ I,c i*W i
    let V := ∑ i ∈ I,c i • D i
    ⟪L V,V⟫_ℝ/S ≤ ∑ i ∈ I,c i*(⟪L (D i),D i⟫_ℝ/W i) := by
  intro S V
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hW i hi)
  rcases hS₀.eq_or_lt with hz | hp
  · rw [← hz,div_zero]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (div_nonneg (hP _) (hW i hi))
  let z := S⁻¹ • V
  have hTerm (i : ι) (hi : i ∈ I) :
      0 ≤ c i*(⟪L (D i),D i⟫_ℝ/W i-2*⟪L (D i),z⟫_ℝ+W i*⟪L z,z⟫_ℝ) := by
    rcases (hW i hi).eq_or_lt with hw | hw
    · rw [h0 i hi hw.symm,← hw]
      simp
    · have he := hP ((W i)⁻¹ • D i-z)
      have hpos := mul_nonneg hw.le he
      simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at hpos
      have hCross : ⟪L z,D i⟫_ℝ = ⟪L (D i),z⟫_ℝ := (hS z _).trans (real_inner_comm _ _)
      rw [hCross] at hpos
      apply mul_nonneg (hc i hi)
      convert hpos using 1
      field_simp [hw.ne']
      ring
  have hSum := Finset.sum_nonneg hTerm
  have hExpand : (∑ i ∈ I,c i*(⟪L (D i),D i⟫_ℝ/W i-2*⟪L (D i),z⟫_ℝ+W i*⟪L z,z⟫_ℝ)) =
      (∑ i ∈ I,c i*(⟪L (D i),D i⟫_ℝ/W i))-2*⟪L V,z⟫_ℝ+S*⟪L z,z⟫_ℝ := by
    have he (i : ι) : c i*(⟪L (D i),D i⟫_ℝ/W i-2*⟪L (D i),z⟫_ℝ+W i*⟪L z,z⟫_ℝ) =
        c i*(⟪L (D i),D i⟫_ℝ/W i)-2*⟪L (c i • D i),z⟫_ℝ+(c i*W i)*⟪L z,z⟫_ℝ := by
      rw [show L (c i • D i) = c i • L (D i) from map_smul L _ _,real_inner_smul_left]
      ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    unfold V S
    rw [map_sum,sum_inner]
  rw [hExpand] at hSum
  have hLast : 2*⟪L V,z⟫_ℝ-S*⟪L z,z⟫_ℝ = ⟪L V,V⟫_ℝ/S := by
    unfold z
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp [hp.ne']
    ring
  linarith only [hSum,hLast]

end YauGap.Geometry
