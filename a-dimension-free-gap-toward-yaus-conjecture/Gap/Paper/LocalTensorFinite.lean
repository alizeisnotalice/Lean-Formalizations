module
public import Gap.Geometry.TensorBorelM15

@[expose] public noncomputable section

namespace YauGap.Paper
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/-- (M:15) in any finite tensor-component list: the same constant before
the component count, with true weak temporal traces and squared costs. -/
theorem lemma_8_5_tensor_finite.{u} {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ {ι : Type u} (I : Finset ι) (m : ι → ℝ), (∀ i∈I,0≤m i) →
    ∀ Y : ι → (r : ℝ) → tensorSobolevSpace n (L r),
    (∀ i∈I,∀ r, Real.exp r ≤ T →
      TensorDistributionSupported (Y i r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ i∈I,∀ W : SmoothTensorFields n, Measurable (fun r => ⟪Y i r,tensorSobolevJet n (L r) W⟫_ℝ)) →
    ∀ N : ι → ℝ → ℝ, (∀ i∈I,Integrable (fun r => (N i r)^2) τ) →
    (∀ i∈I,∀ r, Real.exp r ≤ T → ‖Y i r‖ ≤ N i r) →
    let U i r := tensorDistributionPrimitive hn (hL r) (hL r).le (Y i r)
    ∃ J : ι → tensorSobolevSpace n 1,
      (∀ i∈I,Integrable (fun r => ‖U i r‖^2) τ) ∧
      (∑ i∈I, m i*((∫ r,‖U i r‖^2 ∂τ)+‖J i‖^2)) ≤ C*(∑ i∈I,m i*(∫ r,(N i r)^2 ∂τ)) ∧
      ∀ i∈I,∀ W : Lp (TensorValueJet n) 2 (round n),
        Integrable (fun r => ⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ) τ ∧
        ⟪(J i).val,W⟫_ℝ = ∫ r,⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ ∂τ := by
  classical
  obtain ⟨C,hC,hEstimate⟩:=tensorDistribution_Borel_M15 hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL ι I m hm Y hSupp hBorel N hN hCost U
  have hJ (i : ι) (hi : i∈I) : ∃ J : tensorSobolevSpace n 1,
      Integrable (fun r => ‖U i r‖^2) τ ∧
      (∫ r,‖U i r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N i r)^2 ∂τ) ∧
      ∀ W : Lp (TensorValueJet n) 2 (round n),
        Integrable (fun r => ⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ ∂τ :=
    hEstimate n hn V T hT hT₁ h hh hh₁ hLim (Y i) (hSupp i hi) (hBorel i hi) (N i) (hN i hi) (hCost i hi)
  choose J hJi hB hPair using hJ
  let Z (i:ι):tensorSobolevSpace n 1 := if hi:i∈I then J i hi else 0
  have hZ {i:ι}(hi:i∈I): Z i=J i hi:=dif_pos hi
  refine ⟨Z,hJi,?_,?_⟩
  · calc
      _ ≤ ∑ i∈I,m i*(C*(∫ r,(N i r)^2∂τ)) :=
        Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (by rw [hZ hi];exact hB i hi) (hm i hi)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  · intro i hi W
    rw [hZ hi]
    exact hPair i hi W
end YauGap.Paper
