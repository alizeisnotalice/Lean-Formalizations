module

public import Gap.Angular.CommonW16ProfileRootBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

/-- The weighted component hypotheses give the dimension independent
product of the global physical budget and the W19 energy budget. -/
theorem common_W16_profile_budget_normalize (Q : CommonPhysicalSources hn p h s ι)
    {c C T k a E : ℝ} (B : Transport.Range Q c C T) {D₃ D : ι → ℝ} {D₁ : ℝ}
    (hD : ∀ i ∈ Q.indices, 0 ≤ D i) (hD₁ : 0 ≤ D₁) (y : ι → RoundDomain n)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hE : s*E ≤ a) :
    let W i := commonBandLength 1 64*commonComponentGlobalCurlBudget Q T y i+
      s*(∫ x,(Q.component i).weight x ∂weighted ρ)
    (∑ i ∈ Q.indices,Real.sqrt (Q.c i)*Real.sqrt (D₃ i)*Real.sqrt (commonComponentGlobalCurlBudget Q T y i))^2 ≤ k →
    (∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (W i)) ≤ Real.sqrt k →
    s*(∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ)) ≤ k →
    s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+s*(∫ x,Q.weight x ∂weighted ρ) ≤ k →
    let L := commonBandLength c C
    let U := Components.traceConstant C
    commonW16ProfileBound Q c C T D₃ D D₁ y E ≤
      (Real.sqrt (2*L*(1+C)+8*U)+D₁*Real.sqrt (4*U*(L+1)))*Real.sqrt k*Real.sqrt (k+a) := by
  intro W hS₃ hS hJ hL₁ L U
  let S₃ := ∑ i ∈ Q.indices,Real.sqrt (Q.c i)*Real.sqrt (D₃ i)*Real.sqrt (commonComponentGlobalCurlBudget Q T y i)
  let S := ∑ i ∈ Q.indices,D i*Real.sqrt (Q.c i)*Real.sqrt (W i)
  let J := ∑ i ∈ Q.indices,Q.c i*(∫ x,componentFisherBase (Q.component i) x ∂weighted ρ)
  let L₁ := s*commonBandLength 1 64*(∫ x,commonFisherBase Q x ∂weighted ρ)+s*(∫ x,Q.weight x ∂weighted ρ)
  let α := 2*L*(1+C)
  let β := 8*U
  let γ := 4*U*L
  let δ := 4*U
  have hC := (B.hc.trans_le B.hcc).le
  have hL : 0 ≤ L := commonBandLength_nonneg B.hc B.hcc
  have hU : 0 ≤ U := Components.traceConstant_nonneg hC
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hαβ := add_nonneg hα hβ
  have hγδ := add_nonneg hγ hδ
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (mul_nonneg (hD i hi) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hB₃ : α*S₃^2+β*(s*E) ≤ (α+β)*(k+a) := by
    have h₁ := mul_le_mul_of_nonneg_left hS₃ hα
    have h₂ := mul_le_mul_of_nonneg_left hE hβ
    change α*S₃^2 ≤ α*k at h₁
    nlinarith only [h₁,h₂,mul_nonneg hα ha,mul_nonneg hβ hk]
  have hB₁ : γ*(s*J)+δ*(s*E) ≤ (γ+δ)*(k+a) := by
    have h₁ := mul_le_mul_of_nonneg_left hJ hγ
    have h₂ := mul_le_mul_of_nonneg_left hE hδ
    change γ*(s*J) ≤ γ*k at h₁
    nlinarith only [h₁,h₂,mul_nonneg hγ ha,mul_nonneg hδ hk]
  have he₃ : 2*L*(1+C)*S₃^2+8*U*s*E = α*S₃^2+β*(s*E) := by unfold α β; ring
  have he₁ : 2*U*s*(2*L*J+2*E) = γ*(s*J)+δ*(s*E) := by unfold γ δ; ring
  have he : 4*U*(L+1) = γ+δ := by unfold γ δ; ring
  change Real.sqrt (2*L*(1+C)*S₃^2+8*U*s*E)*S+
      D₁*Real.sqrt (2*U*s*(2*L*J+2*E))*Real.sqrt L₁ ≤
    (Real.sqrt (α+β)+D₁*Real.sqrt (4*U*(L+1)))*Real.sqrt k*Real.sqrt (k+a)
  rw [he₃,he₁,he]
  calc
    _ ≤ Real.sqrt ((α+β)*(k+a))*Real.sqrt k+D₁*Real.sqrt ((γ+δ)*(k+a))*Real.sqrt k :=
      add_le_add (mul_le_mul (Real.sqrt_le_sqrt hB₃) hS hS₀ (Real.sqrt_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB₁) hD₁) (Real.sqrt_le_sqrt hL₁)
          (Real.sqrt_nonneg _) (mul_nonneg hD₁ (Real.sqrt_nonneg _)))
    _ = _ := by rw [Real.sqrt_mul hαβ,Real.sqrt_mul hγδ]; ring

end YauGap.Geometry
