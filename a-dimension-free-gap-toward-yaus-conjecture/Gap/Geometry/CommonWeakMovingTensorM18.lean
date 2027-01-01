module

public import Gap.Geometry.CommonWeakLowerRankLoads
public import Gap.Geometry.WeakLocalMovingTensorM18

/-! # The weak common-charge tensor estimate in physical logarithmic time -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped ContDiff InnerProductSpace Topology ENNReal
namespace YauGap.Geometry

set_option maxHeartbeats 1900000 in
theorem common_weak_moving_tensor_m18 (c C : ℝ) (hC : 0 ≤ C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι) (B : Transport.Range S c C T),
      T ≤ 1 → ∀ (h : ℝ) (hh : h ∈ Ioc 0 1), 2*(1+h)*T ≤ S.U →
      ∀ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (fun x => g t x^2/S.weight x) (weighted ρ)) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0) →
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → d t x = 0) →
      (∀ t ∈ Ioc 0 T, Integrable (currentFisher A (d t) S.weight) (weighted ρ)) →
      let V := commonMovingHeatLevel S B.hs
      let b := Components.radius c C
      let E₁ t := ∫ x, currentFisher A (d t) S.weight x ∂weighted ρ
      let E₂ t := Components.cost S (g t)
      Integrable E₁ (logTime T) → Integrable E₂ (logTime T) →
      ∀ F : (r : ℝ) → rankThreeSobolevSpace n (h*Real.exp r),
      (∀ r, Real.exp r ≤ T →
        RankThreeDistributionSupported (F r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ b}) →
      (∀ W : SmoothRankThreeFields n,
        Measurable (fun r => ⟪F r,rankThreeSobolevJet n (h*Real.exp r) W⟫_ℝ)) →
      ∀ N₃ : ℝ → ℝ, Integrable (fun t => (N₃ t)^2) (logTime T) →
      (∀ r, Real.exp r ≤ T → ‖F r‖ ≤ N₃ (Real.exp r)) →
      ∀ K : ℝ, 0 ≤ K →
      (∫ t, E₁ t ∂logTime T) ≤ K → (∫ t, E₂ t ∂logTime T) ≤ K →
      (∫ t, (N₃ t)^2 ∂logTime T) ≤ s*K →
      ∃ Q : WeakLocalMovingLoads hn V b T h, Q.curl = F ∧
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
  obtain ⟨A₀,hA₀,hM18⟩ := weak_local_moving_tensor_m18 (Components.radius_nonneg c C)
  let H := Components.traceConstant C
  have hH : 0 ≤ H := Components.traceConstant_nonneg hC
  refine ⟨A₀*(11*H+1),by positivity,?_⟩
  intro n hn₂ hn ρ A s T p pair ι S B hT₁ h hh hLim g d hg hd hgS hgZ hgB hdS hdZ hdB
    V b E₁ E₂ hi₁ hi₂ F hFS hFB N₃ hI₃ hNF K hK hE₁ hE₂ hE₃
  obtain ⟨R,hRw,hRs,hRb,hRp,hRn⟩ := common_current_load_trajectory B hh hd hdS hdZ hdB
  obtain ⟨P,hPs,hPb,hPp,hPn⟩ := common_curvature_load_trajectory B hn₂ hh hg hgS hgZ hgB
  let Q : WeakLocalMovingLoads hn V b T h :=
    ⟨R,P,F,hRw,hRs,hPs,hFS,hRb,hPb,hFB⟩
  refine ⟨Q,rfl,hRp,hPp,?_⟩
  let M := H*s*h^(49/100 : ℝ)
  let ν := volume.restrict {r | Real.exp r ≤ T}
  let R₁ (t : ℝ) := Real.sqrt (M*E₁ t)*Real.sqrt 2
  let R₂ (t : ℝ) := 3*Real.sqrt (M*E₂ t)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hH B.hs.le) (Real.rpow_nonneg hh.1.le _)
  have he₁ (t : ℝ) : 0 ≤ E₁ t := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) ((S.weight_bounded B.hs.le).1 x)
  have he₂ (t : ℝ) : 0 ≤ E₂ t := Components.cost_nonneg S B.hs.le _
  have hR₁ (t : ℝ) : (R₁ t)^2 = (2*M)*E₁ t := by
    unfold R₁
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hM (he₁ t)),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hR₂ (t : ℝ) : (R₂ t)^2 = (9*M)*E₂ t := by
    unfold R₂
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hM (he₂ t))]
    ring
  have hIR₁ : Integrable (fun t => (R₁ t)^2) (logTime T) := by
    simp_rw [hR₁]
    exact hi₁.const_mul (2*M)
  have hIR₂ : Integrable (fun t => (R₂ t)^2) (logTime T) := by
    simp_rw [hR₂]
    exact hi₂.const_mul (9*M)
  have hπ₁ : Integrable (fun r => (R₁ (Real.exp r))^2) ν :=
    (Components.time_integrable B.hT _).mp hIR₁
  have hπ₂ : Integrable (fun r => (R₂ (Real.exp r))^2) ν :=
    (Components.time_integrable B.hT _).mp hIR₂
  have hπ₃ : Integrable (fun r => (N₃ (Real.exp r))^2) ν :=
    (Components.time_integrable B.hT _).mp hI₃
  have hb (r : ℝ) (hr : Real.exp r ≤ T) :
      ‖Q.current r‖ ≤ R₁ (Real.exp r) ∧ ‖Q.curvature r‖ ≤ R₂ (Real.exp r) ∧
      ‖Q.curl r‖ ≤ N₃ (Real.exp r) :=
    ⟨hRn r hr,hPn r hr,hNF r hr⟩
  obtain ⟨Zsum,hI,hE,hPair⟩ := hM18 n hn V T B.hT hT₁ h hh.1 hh.2 hLim Q
    (R₁ ∘ Real.exp) (R₂ ∘ Real.exp) (N₃ ∘ Real.exp) hπ₁ hπ₂ hπ₃ hb
  let Z t := Q.correctedTensor hh.1 (Real.log t)
  have hZ (r : ℝ) : Z (Real.exp r) = Q.correctedTensor hh.1 r := by
    unfold Z
    rw [Real.log_exp]
  have hI' : Integrable (fun t => ‖Z t‖^2) (logTime T) := by
    apply (Components.time_integrable B.hT _).mpr
    simp_rw [hZ]
    exact hI
  have hCost₁ : (∫ r, (R₁ (Real.exp r))^2 ∂ν) ≤ (2*M)*K := by
    rw [← Components.time_integral B.hT (fun t => (R₁ t)^2)]
    simp_rw [hR₁]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE₁ (by positivity)
  have hCost₂ : (∫ r, (R₂ (Real.exp r))^2 ∂ν) ≤ (9*M)*K := by
    rw [← Components.time_integral B.hT (fun t => (R₂ t)^2)]
    simp_rw [hR₂]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE₂ (by positivity)
  have hCost₃ : (∫ r, (N₃ (Real.exp r))^2 ∂ν) ≤ s*K :=
    (Components.time_integral B.hT _).symm.trans_le hE₃
  have hPow : h^(49/100 : ℝ) ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  have hMs : M ≤ H*s := mul_le_of_le_one_right (mul_nonneg hH B.hs.le) hPow
  have hScale : (2*M)*K+(9*M)*K+s*K ≤ (11*H+1)*s*K := by
    have hp := mul_le_mul_of_nonneg_right hMs hK
    linarith only [hp]
  refine ⟨Zsum,hI',?_,?_⟩
  · rw [Components.time_integral B.hT]
    change (∫ r, ‖Z (Real.exp r)‖^2 ∂ν)+‖Zsum‖^2 ≤ _
    simp_rw [hZ]
    exact hE.trans ((mul_le_mul_of_nonneg_left
      ((add_le_add (add_le_add hCost₁ hCost₂) hCost₃).trans hScale) hA₀.le).trans_eq (by ring))
  · intro W
    have h' := hPair W
    refine ⟨?_,?_⟩
    · apply (Components.time_integrable B.hT _).mpr
      change Integrable (fun r => ⟪Z (Real.exp r),smoothSymTangentToLp W⟫_ℝ) ν
      simp_rw [hZ]
      exact h'.1
    · rw [Components.time_integral B.hT]
      change _ = ∫ r, ⟪Z (Real.exp r),smoothSymTangentToLp W⟫_ℝ ∂ν
      simp_rw [hZ]
      exact h'.2

end YauGap.Geometry
