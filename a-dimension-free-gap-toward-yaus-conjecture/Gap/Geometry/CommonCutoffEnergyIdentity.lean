module

public import Gap.Geometry.CommonWeakStressGreen
public import Gap.Geometry.CommonHighCutoffJet
public import Gap.Moving.StressHeatPrimitive

/-! # The common cutoff Green identity with the actual moving primitive -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem commonGradient_integrable (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s) :
    Integrable (commonGradient S) (weighted ρ) := by
  unfold commonGradient
  exact integrable_finsetSum S.indices fun i _ =>
    (obstacleWeightedGrad_integrable p pair (S.component i).u (commonComponent_value_bound S hs i)).smul (S.c i)

theorem commonWeight_integrable (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s) :
    Integrable S.weight (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hW := S.weight_bounded hs
  exact Integrable.of_bound hW.2.1 _ (hW.2.2.mono fun x hx => by rwa [Real.norm_of_nonneg (hW.1 x)])

set_option maxHeartbeats 1200000 in
theorem common_cutoff_energy_identity (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s)
    {χ J : Amb n → ℝ} {dχ dJ : Amb n → Amb n}
    (hχ : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-f x| ≤ δ ∧ ‖dχ x-gradS f x‖ ≤ δ)
    (hJ : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |J x-f x| ≤ δ ∧ ‖dJ x-gradS f x‖ ≤ δ) :
    (∫ x,⟪χ x • commonGradient S x+S.weight x • dχ x,A x (dJ x)⟫_ℝ ∂weighted ρ) =
      (∫ x,commonStressSource S x*(χ x*J x) ∂weighted ρ) -
      (∫ x,J x*⟪commonGradient S x,A x (dχ x)⟫_ℝ ∂weighted ρ) +
      ∫ x,S.weight x*⟪dχ x,A x (dJ x)⟫_ℝ ∂weighted ρ := by
  let τ := weighted ρ
  let D := commonGradient S
  let W := S.weight
  let Q₁ x := χ x*⟪D x,A x (dJ x)⟫_ℝ
  let Q₂ x := J x*⟪D x,A x (dχ x)⟫_ℝ
  let Q₃ x := W x*⟪dχ x,A x (dJ x)⟫_ℝ
  have hτ := pair.2.2.1.2.1
  have hiD := commonGradient_integrable S hs
  have hiW := commonWeight_integrable S hs
  have hχm := uniform_jet_aestronglyMeasurable hτ hχ
  have hJm := uniform_jet_aestronglyMeasurable hτ hJ
  obtain ⟨B,hB,hχB⟩ := uniform_jet_bounded hχ
  obtain ⟨C,hC,hJB⟩ := uniform_jet_bounded hJ
  obtain ⟨R,hR⟩ := norm_ae_bounded_round hτ pair.2.1.continuous.continuousOn
  let M := max 0 R
  have hM : 0 ≤ M := le_max_left _ _
  have hMR : ∀ᵐ x ∂τ, ‖A x‖ ≤ M := hR.mono fun x hx => hx.trans (le_max_right _ _)
  have h₁ (x : Amb n) (hx : ‖A x‖ ≤ M) {y : Amb n} {P : ℝ} (hy : ‖y‖ ≤ P) :
      ‖A x y‖ ≤ M*P := ((A x).le_opNorm y).trans (mul_le_mul hx hy (norm_nonneg _) hM)
  have hAp {Z : Amb n → Amb n} (hZ : AEStronglyMeasurable Z τ) :
      AEStronglyMeasurable (fun x => A x (Z x)) τ :=
    (show Continuous (fun q : End n × Amb n => q.1 q.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hZ)
  have hi₁ : Integrable Q₁ τ := by
    refine (hiD.norm.const_mul (B*M*C)).mono' (hχm.1.mul (hiD.aestronglyMeasurable.inner (hAp hJm.2))) ?_
    filter_upwards [hτ,hMR] with x hx hM'
    change ‖χ x*⟪D x,A x (dJ x)⟫_ℝ‖ ≤ (B*M*C)*‖D x‖
    rw [norm_mul,Real.norm_eq_abs]
    have hh := (norm_inner_le_norm (𝕜 := ℝ) (D x) (A x (dJ x))).trans
      (mul_le_mul_of_nonneg_left (h₁ x hM' (hJB x hx).2) (norm_nonneg _))
    exact (mul_le_mul (hχB x hx).1 hh (norm_nonneg _) (zero_le_one.trans hB.le)).trans_eq (by ring)
  have hi₂ : Integrable Q₂ τ := by
    refine (hiD.norm.const_mul (C*M*B)).mono' (hJm.1.mul (hiD.aestronglyMeasurable.inner (hAp hχm.2))) ?_
    filter_upwards [hτ,hMR] with x hx hM'
    change ‖J x*⟪D x,A x (dχ x)⟫_ℝ‖ ≤ (C*M*B)*‖D x‖
    rw [norm_mul,Real.norm_eq_abs]
    have hh := (norm_inner_le_norm (𝕜 := ℝ) (D x) (A x (dχ x))).trans
      (mul_le_mul_of_nonneg_left (h₁ x hM' (hχB x hx).2) (norm_nonneg _))
    exact (mul_le_mul (hJB x hx).1 hh (norm_nonneg _) (zero_le_one.trans hC.le)).trans_eq (by ring)
  have hi₃ : Integrable Q₃ τ := by
    refine (hiW.norm.const_mul (B*M*C)).mono' (hiW.aestronglyMeasurable.mul (hχm.2.inner (hAp hJm.2))) ?_
    filter_upwards [hτ,hMR] with x hx hM'
    change ‖W x*⟪dχ x,A x (dJ x)⟫_ℝ‖ ≤ (B*M*C)*‖W x‖
    rw [norm_mul]
    have hh := (norm_inner_le_norm (𝕜 := ℝ) (dχ x) (A x (dJ x))).trans
      (mul_le_mul (hχB x hx).2 (h₁ x hM' (hJB x hx).2) (norm_nonneg _) (zero_le_one.trans hB.le))
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
  have hG := commonStressSource_weakGreen S hs (F := fun x => χ x*J x)
    (G := fun x => χ x • dJ x+J x • dχ x) (fun δ hδ => uniform_first_jet_approx_mul hχ hJ hδ)
  have hG' (x : Amb n) : ⟪D x,A x (χ x • dJ x+J x • dχ x)⟫_ℝ = Q₁ x+Q₂ x := by
    rw [map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change (∫ x,⟪D x,A x (χ x • dJ x+J x • dχ x)⟫_ℝ ∂τ) = _ at hG
  simp_rw [hG',integral_add hi₁ hi₂] at hG
  have he (x : Amb n) : ⟪χ x • D x+W x • dχ x,A x (dJ x)⟫_ℝ = Q₁ x+Q₃ x := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  change (∫ x,⟪χ x • D x+W x • dχ x,A x (dJ x)⟫_ℝ ∂τ) = _ - (∫ x,Q₂ x ∂τ)+(∫ x,Q₃ x ∂τ)
  simp_rw [he,integral_add hi₁ hi₃,← hG,add_sub_cancel_right]

theorem actual_common_cutoff_energy_identity (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L B : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) (hL : 0 < L)
    {f : Lp ℝ 2 (weighted ρ)} (hB : 0 ≤ B) (hf₀ : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ))
    (hf₁ : ∀ᵐ x ∂weighted ρ, f x ≤ B) :
    let χ := sharpHighMovingCutoff s t (S.scale t)
    let W x := 1-χ x
    let dW x := -gradS χ x
    let J := stressHeatPrimitive (weighted ρ) f t L
    let dJ := stressHeatPrimitiveGradient (weighted ρ) f t L
    (∫ x,⟪W x • commonGradient S x+S.weight x • dW x,A x (dJ x)⟫_ℝ ∂weighted ρ) =
      (∫ x,commonStressSource S x*(W x*J x) ∂weighted ρ) -
      (∫ x,J x*⟪commonGradient S x,A x (dW x)⟫_ℝ ∂weighted ρ) +
      ∫ x,S.weight x*⟪dW x,A x (dJ x)⟫_ℝ ∂weighted ρ := by
  exact common_cutoff_energy_identity S hs.le (actual_common_high_cutoff_jet S hs ht htU).2.1
    (fun _ hδ => stressHeatPrimitive_uniform_jet hn p pair hB hf₀ hf₁ ht hL hδ)

end YauGap.Geometry
