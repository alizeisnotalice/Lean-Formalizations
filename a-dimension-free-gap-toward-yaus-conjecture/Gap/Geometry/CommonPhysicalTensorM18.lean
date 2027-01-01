module

public import Gap.Geometry.CommonWeakMovingTensorM18
public import Gap.Geometry.WeakCurlCostMeasurable

/-! # Actual common weak charge and its physical corrected tensor bound -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped ContDiff InnerProductSpace Topology ENNReal
namespace YauGap.Geometry

set_option maxHeartbeats 1700000 in
theorem common_physical_tensor_m18 (c C : ℝ) (hC : 0 ≤ C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι) (B : Transport.Range S c C T)
      (hT₁ : T ≤ 1) (h : ℝ) (hh : h ∈ Ioc 0 1), 2*(1+h)*T ≤ S.U →
      ∀ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
        (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (fun x => g t x^2/S.weight x) (weighted ρ)) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (currentFisher A (d t) S.weight) (weighted ρ)) →
      let E₁ t := ∫ x, currentFisher A (d t) S.weight x ∂weighted ρ
      let E₂ t := Components.cost S (g t)
      let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
      Integrable E₁ (logTime T) → Integrable E₂ (logTime T) →
      ∀ N₃ : ℝ → ℝ, Integrable (fun t => (N₃ t)^2) (logTime T) →
      (∀ r, Real.exp r ≤ T → ‖F r‖ ≤ N₃ (Real.exp r)) →
      ∀ K : ℝ, 0 ≤ K →
      (∫ t, E₁ t ∂logTime T) ≤ K → (∫ t, E₂ t ∂logTime T) ≤ K →
      (∫ t, (N₃ t)^2 ∂logTime T) ≤ s*K →
      ∃ Q : WeakLocalMovingLoads hn (commonMovingHeatLevel S B.hs) (Components.radius c C) T h, Q.curl = F ∧
        (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangent n,
          ⟪Q.current r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ =
            ∫ x, ⟪A x (d (Real.exp r) x),W.val x⟫_ℝ ∂weighted ρ) ∧
        (∀ r, Real.exp r ≤ T → TensorDistributionLoad (Q.curvature r)
          (tensorCurvatureSource (normalChargeTensor ρ A (g (Real.exp r))))) ∧
        let Z t := Q.correctedTensor hh.1 (Real.log t)
        ∃ Zsum : Lp (TensorCoordinates n) 2 (round n), Integrable (fun t => ‖Z t‖^2) (logTime T) ∧
          (∫ t, ‖Z t‖^2 ∂logTime T)+‖Zsum‖^2 ≤ C₀*s*K ∧
          ∀ W : SmoothSymTangentTensorFields n,
            Integrable (fun t => ⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
            ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ t, ⟪Z t,smoothSymTangentToLp W⟫_ℝ ∂logTime T := by
  obtain ⟨C₀,hC₀,hEstimate⟩ := common_weak_moving_tensor_m18 c C hC
  refine ⟨C₀,hC₀,?_⟩
  intro n hn₂ hn ρ A s T p pair ι S B hT₁ h hh hLim g d hG hg hd hgS hgZ hgB hdS hdZ hdB
    E₁ E₂ F hi₁ hi₂ N₃ hI₃ hNF K hK hE₁ hE₂ hE₃
  have hFB := common_weak_curl_trajectory_borel hn pair hT₁ hh hG hg hd
  have hgS' (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → g t x = 0 :=
    pair.2.2.1.2.1.mono (hgS t ht)
  have hFS := common_weak_curl_trajectory_support B hT₁ hh hG hgS' hdS
  exact hEstimate hn₂ hn S B hT₁ h hh hLim g d hg hd hgS hgZ hgB hdS hdZ hdB hi₁ hi₂
    F hFS hFB N₃ hI₃ hNF K hK hE₁ hE₂ hE₃

set_option maxHeartbeats 1700000 in
theorem common_physical_tensor_m18_of_curl_cost (c C : ℝ) (hC : 0 ≤ C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι) (B : Transport.Range S c C T)
      (hT₁ : T ≤ 1) (h : ℝ) (hh : h ∈ Ioc 0 1), 2*(1+h)*T ≤ S.U →
      ∀ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
        (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (fun x => g t x^2/S.weight x) (weighted ρ)) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (currentFisher A (d t) S.weight) (weighted ρ)) →
      let E₁ t := ∫ x, currentFisher A (d t) S.weight x ∂weighted ρ
      let E₂ t := Components.cost S (g t)
      let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
      Integrable E₁ (logTime T) → Integrable E₂ (logTime T) →
      ∀ K : ℝ, 0 ≤ K →
      (∫ t, E₁ t ∂logTime T) ≤ K → (∫ t, E₂ t ∂logTime T) ≤ K →
      Integrable (fun t => ‖F (Real.log t)‖^2) (logTime T) →
      (∫ t, ‖F (Real.log t)‖^2 ∂logTime T) ≤ s*K →
      ∃ Q : WeakLocalMovingLoads hn (commonMovingHeatLevel S B.hs) (Components.radius c C) T h, Q.curl = F ∧
        (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangent n,
          ⟪Q.current r,rankThreeSobolevJet n (h*Real.exp r) (smoothEmbed n W)⟫_ℝ =
            ∫ x, ⟪A x (d (Real.exp r) x),W.val x⟫_ℝ ∂weighted ρ) ∧
        (∀ r, Real.exp r ≤ T → TensorDistributionLoad (Q.curvature r)
          (tensorCurvatureSource (normalChargeTensor ρ A (g (Real.exp r))))) ∧
        let Z t := Q.correctedTensor hh.1 (Real.log t)
        ∃ Zsum : Lp (TensorCoordinates n) 2 (round n), Integrable (fun t => ‖Z t‖^2) (logTime T) ∧
          (∫ t, ‖Z t‖^2 ∂logTime T)+‖Zsum‖^2 ≤ C₀*s*K ∧
          ∀ W : SmoothSymTangentTensorFields n,
            Integrable (fun t => ⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
            ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ t, ⟪Z t,smoothSymTangentToLp W⟫_ℝ ∂logTime T := by
  obtain ⟨C₀,hC₀,hMain⟩ := common_physical_tensor_m18 c C hC
  refine ⟨C₀,hC₀,?_⟩
  intro n hn₂ hn ρ A s T p pair ι S B hT₁ h hh hLim g d hG hg hd hgS hgZ hgB hdS hdZ hdB
    E₁ E₂ F hi₁ hi₂ K hK hE₁ hE₂ hI₃ hE₃
  let N₃ (t : ℝ) := ‖F (Real.log t)‖
  have hNF (r : ℝ) (_ : Real.exp r ≤ T) : ‖F r‖ ≤ N₃ (Real.exp r) := by
    unfold N₃
    rw [Real.log_exp]
  exact hMain hn₂ hn S B hT₁ h hh hLim g d hG hg hd hgS hgZ hgB hdS hdZ hdB
    hi₁ hi₂ N₃ hI₃ hNF K hK hE₁ hE₂ hE₃

end YauGap.Geometry
