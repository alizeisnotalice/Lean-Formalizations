module

public import Gap.Recovery.AnnulusWeakLeftEnergy
public import Gap.Recovery.AnnulusWeakDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- At fixed positive regularization padding, the actual smooth annulus
inequality is closed under strong volume jets for the charge, strong
value convergence for the weight, and the actual root-energy limit. -/
theorem annulus_weak_transfer {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V p : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      (D : RoundDensityBounds ρ) {dp de₁ : Amb n → Amb n}
      (hV : MemLp V 2 (round n)) (hp : Integrable (ρ*p) (round n))
      (hdp : MemLp dp 2 (round n)) (hde : MemLp de₁ 2 (round n))
      (hVm : Measurable V)
      {l s d K M : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d)
      (hd₁ : d ≤ 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
      (hVb : ∀ x, ‖x‖ = Real.sqrt n → |V x| ≤ M)
      (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A dp) Y)^2 ≤
          K*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
      {P W E : ℕ → Amb n → ℝ} (hP : ∀ j, ContDiff ℝ ∞ (P j))
      (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hE : ∀ j, ContDiff ℝ ∞ (E j))
      (hW₀ : ∀ j x, ‖x‖ = Real.sqrt n → 0 ≤ W j x)
      (hWb : ∀ j x, ‖x‖ = Real.sqrt n → |W j x| ≤ M)
      (hWJ : ∀ j (x : RoundSupport n), Endpoint.roundHeatPrimitive n l (ρ*W j) x.1 ≤ C₀*s)
      (hEJ : ∀ j, ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*(E j y)^2) x ≤ d*s)
      (hpB : ∀ j, ∀ᵐ x ∂weighted ρ, |P j x| ≤ C₀*|E j x| *Real.sqrt (W j x))
      (hP₀ : Tendsto (fun j => ∫ x, |ρ x*P j x-ρ x*p x| ∂round n) atTop (𝓝 0))
      (hP₁ : Tendsto (fun j => ∫ x, ‖gradS (P j) x-dp x‖^2 ∂round n) atTop (𝓝 0))
      (hWlim : Tendsto (fun j => ∫ x, (W j x-V x)^2 ∂round n) atTop (𝓝 0))
      (hElim : Tendsto (fun j => ∫ x, ‖gradS (E j) x-de₁ x‖^2 ∂round n) atTop (𝓝 0)),
      let L := scaledChargeAnnulus n l s ρ p
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) ≤
        C*(s⁻¹*(2*K))+C*Real.sqrt d*(B₀+∫ x,⟪A x (de₁ x),de₁ x⟫_ℝ ∂weighted ρ) := by
  obtain ⟨C,hC,hSmooth⟩ := actual_annulus_charge_change_smooth hC₀
  refine ⟨C,hC,?_⟩
  intro n hn ρ V p A h D dp de₁ hV hp hdp hde hVm l s d K M hl hl₁ hs hd hd₁ hK hM hVb hDual
    P W E hP hW hE hW₀ hWb hWJ hEJ hpB hP₀ hP₁ hWlim hElim
  let hn₀ : 0 < n := by omega
  let θ := fun j => 2*K+2*l*D.upper^2*(∫ x,‖gradS (P j) x-dp x‖^2 ∂round n)
  have hθ₀ (j : ℕ) : 0 ≤ θ j := by
    have hN : 0 ≤ ∫ x, ‖gradS (P j) x-dp x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    dsimp [θ]
    positivity
  let B := fun U => (∫ x,U x ∂weighted ρ)+(2/(s*l))*
    (∫ t in l/2..l, RoundNormal.angularI n hn₀ ρ A t (U ∘ radial n) (U ∘ radial n))
  let J := fun (u : Amb n → Amb n) => ∫ x,⟪A x (u x),u x⟫_ℝ ∂weighted ρ
  let L := fun u => scaledChargeAnnulus n l s ρ u
  let I := fun (u V : Amb n → ℝ) => ∫ x,⟪gradS (L u) x,A x (gradS (L u) x)⟫_ℝ*V x ∂weighted ρ
  have hWeak := fun j => weak_annulus_current_dual_stable h D hdp (hP j) hl hDual
  have hStep (j : ℕ) : I (P j) (W j) ≤ C*(s⁻¹*θ j)+C*Real.sqrt d*(B (W j)+J (gradS (E j))) := by
    have h₀ := hSmooth n hn h (hW j) (hE j) (hP j) (hW₀ j) hl hl₁ hs hd hd₁
      (hθ₀ j) (hWJ j) (hEJ j) (hpB j) (hWeak j)
    have he : energy (weighted ρ) A (E j) = J (gradS (E j)) := by
      unfold energy J
      apply integral_congr_ae
      filter_upwards [h.2.2.1.2.2.2.1] with x hx
      let g := gradient (E j) x
      have h1 : A x (proj x g) = A x g := DFunLike.congr_fun (comp_proj_of_annihilates hx.1) g
      have h2 : proj x (A x g) = A x g := DFunLike.congr_fun (proj_comp_of_admissible hx) g
      change ⟪A x g,g⟫_ℝ = ⟪A x (proj x g),proj x g⟫_ℝ
      rw [h1,← proj_inner_swap,h2]
    dsimp only at h₀
    rw [he] at h₀
    exact h₀
  have hWL (j : ℕ) : MemLp (W j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hW j).continuous
  have hEL (j : ℕ) : MemLp (gradS (E j)) 2 (round n) :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hE j)).continuous
  have hL := weak_weighted_integral_convergence D hWL hV hWlim
  have hA := weak_annulus_angle_convergence hn₀ h hl hM hW hVm hWb hVb
    (round_bounded_lone_of_ltwo hWL hV hWlim)
  have hJ := weak_stress_gradient_energy_convergence h D hEL hde hElim
  have hI := annulus_energy_convergence (s := s) hn₀ h D hl hW hP hV hp hWb hP₀ hWlim
  dsimp only at hA hI
  have hB := hL.add (hA.const_mul (2/(s*l)))
  have hθ : Tendsto θ atTop (𝓝 (2*K)) := by
    simpa only [θ,mul_zero,add_zero] using (hP₁.const_mul (2*l*D.upper^2)).const_add (2*K)
  have hR := ((hθ.const_mul s⁻¹).const_mul C).add ((hB.add hJ).const_mul (C*Real.sqrt d))
  exact le_of_tendsto_of_tendsto' hI hR hStep

end YauGap.Recovery
