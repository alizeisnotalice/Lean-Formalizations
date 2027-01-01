module

public import Gap.Recovery.PerturbationWeakDefect
public import Gap.Core.Transfer.ChargePair

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

noncomputable def perturbationDefectBudget (s D E H : ℝ) : ℝ :=
  let c := 16+8/(1-Real.exp (-1))
  s⁻¹*(4*D+24*(8+c/2)*E+12*(8+5*c)*H)

noncomputable def perturbationFisherConstant : ℝ :=
  let g := 1-Real.exp (-1)
  4*(1+180/g)+8*(264/g+1)

theorem perturbationFisherConstant_nonneg : 0 ≤ perturbationFisherConstant := by
  unfold perturbationFisherConstant
  have hg : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  positivity

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
/-- Closure of the single-time positive perturbation inequality at fixed
positive denominator padding. The normal curl uses the actual weak
first derivative of the physical normal tensor. -/
theorem actual_padded_positive_perturbation (hn : 2 ≤ n)
    {ρ v : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (D : RoundDensityBounds ρ)
    {dv : Amb n → Amb n} (hv : MemLp v 2 (round n)) (hd : MemLp dv 2 (round n))
    (hvm : Measurable v) {M ε s l q E H : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVb : ∀ x, ‖x‖ = Real.sqrt n → v x ∈ Icc 0 M)
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (K : Lp (RankThree n) 2 (round n))
    (hCurl : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n))
    {W : ℕ → Amb n → ℝ} (hW : ∀ j, ContDiff ℝ ∞ (W j))
    (hWb : ∀ j x, ‖x‖ = Real.sqrt n → W j x ∈ Icc 0 M)
    (hWJ : ∀ j x, ‖x‖ = Real.sqrt n →
      Endpoint.roundHeatPrimitive n l (ρ*(fun y => W j y+ε)) x ≤ s*q)
    (hPoint : ∀ᵐ x ∂round n, Tendsto (fun j => W j x) atTop (𝓝 (v x)))
    (hMass : Tendsto (fun j => ∫ x,(W j x-v x)^2 ∂round n) atTop (𝓝 0))
    (hGrad : Tendsto (fun j => ∫ x,‖gradS (W j) x-dv x‖^2 ∂round n) atTop (𝓝 0)) :
    let hn₀ : 0 < n := by omega
    let u := fun x => v x+ε
    let u₂ := (hv.add (memLp_const ε)).toLp u
    let K₀ := weakAnnulusNormalCurl hn₀ h u₂ (hd.toLp dv)
    s⁻¹*RoundNormal.angularI n hn₀ ρ A l (u ∘ radial n) (u ∘ radial n) ≤
      perturbationDefectBudget s (normalDefect ρ A u) (2*E) (2*H+2*l*‖K₀-K‖^2) +
        perturbationFisherConstant*Real.sqrt q*
          ((∫ x,u x ∂weighted ρ)+(∫ x,weakFisherDensity A u dv x ∂weighted ρ)) := by
  intro hn₀ u u₂ K₀
  let U : ℕ → Amb n → ℝ := fun j x => W j x+ε
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := (hW j).add contDiff_const
  have hUpos (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ε ≤ U j x :=
    le_add_of_nonneg_left (hWb j x hx).1
  have hu₂ : MemLp u 2 (round n) := hv.add (memLp_const ε)
  have hUL (j : ℕ) : MemLp (U j) 2 (round n) := memLp_roundSupport (round_support n) (hU j).continuous
  have hUG (j : ℕ) : gradS (U j) = gradS (W j) := by
    have he : U j = W j + fun _ => ε := rfl
    rw [he,gradS_add (hW j) contDiff_const]
    funext x
    simp [gradS,gradient]
  have hGL (j : ℕ) : MemLp (gradS (U j)) 2 (round n) :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hUM : Tendsto (fun j => ∫ x, (U j x-u x)^2 ∂round n) atTop (𝓝 0) := by
    simpa only [U,u,add_sub_add_right_eq_sub] using hMass
  have hDG : Tendsto (fun j => ∫ x, ‖gradS (U j) x-dv x‖^2 ∂round n) atTop (𝓝 0) := by
    simpa only [hUG] using hGrad
  have hUF := tendsto_toLp_of_norm_sq_difference hUL hu₂
    (by simpa only [Real.norm_eq_abs,sq_abs] using hUM)
  have hUD := tendsto_toLp_of_norm_sq_difference hGL hd hDG
  let C := fun j => weakAnnulusNormalCurl hn₀ h ((hUL j).toLp (U j)) ((hGL j).toLp (gradS (U j)))
  have hC : Tendsto C atTop (𝓝 K₀) := by
    let b := (u₂,hd.toLp dv)
    let a := fun j => ((hUL j).toLp (U j),(hGL j).toLp (gradS (U j)))
    have hPair : Tendsto a atTop (𝓝 b) := hUF.prodMk_nhds hUD
    have hCt : ContinuousAt (Function.uncurry (weakAnnulusNormalCurl hn₀ h)) b :=
      (weakAnnulusNormalCurl_continuous hn₀ h).continuousAt
    change Tendsto ((Function.uncurry (weakAnnulusNormalCurl hn₀ h)) ∘ a) atTop
      (𝓝 ((Function.uncurry (weakAnnulusNormalCurl hn₀ h)) b))
    exact hCt.tendsto.comp hPair
  let E₁ := fun j => 2*E+2*l*D.upper^2*(∫ x,‖gradS (U j) x-dv x‖^2 ∂round n)
  let H₁ := fun j => 2*H+2*l*‖C j-K‖^2
  have hE₁ (j : ℕ) : 0 ≤ E₁ j := by
    have hh : 0 ≤ ∫ x, ‖gradS (U j) x-dv x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    dsimp [E₁]
    positivity
  have hH₁ (j : ℕ) : 0 ≤ H₁ j := by dsimp [H₁]; positivity
  have hDiv₁ (j : ℕ) := weak_annulus_current_dual_stable h D hd (hU j) hl hDiv
  have hCurl₁ (j : ℕ) := weakNormalCurl_dual_stable hn₀ h (hU j) hl K hCurl
  let N := fun (f : Amb n → ℝ) => RoundNormal.angularI n hn₀ ρ A l (f ∘ radial n) (f ∘ radial n)
  let I := fun (f : Amb n → ℝ) => ∫ x,f x ∂weighted ρ
  let J := fun j => ∫ x,weakFisherDensity A (U j) (gradS (U j)) x ∂weighted ρ
  have hStep (j : ℕ) : s⁻¹*N (U j) ≤
      perturbationDefectBudget s (normalDefect ρ A (U j)) (E₁ j) (H₁ j)+
        perturbationFisherConstant*Real.sqrt q*(I (U j)+J j) := by
    have hStep := actual_positive_angular_perturbation_smooth hn h (hU j) hs hl hl₁ hq hq₁
      (hE₁ j) (hH₁ j) (fun x hx => hε.le.trans (hUpos j x hx)) (hWJ j)
      (paddedFisher_integrable h (hU j) hε (hUpos j)) (hDiv₁ j) (hCurl₁ j)
    dsimp only at hStep
    rw [charge_pair hn₀ h hl (hU j)] at hStep
    exact hStep
  have huB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |u x| ≤ M+ε := by
    change |v x+ε| ≤ M+ε
    rw [abs_of_nonneg (add_nonneg (hVb x hx).1 hε.le)]
    exact add_le_add (hVb x hx).2 le_rfl
  have hUB (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |U j x| ≤ M+ε := by
    change |W j x+ε| ≤ M+ε
    rw [abs_of_nonneg (add_nonneg (hWb j x hx).1 hε.le)]
    exact add_le_add (hWb j x hx).2 le_rfl
  obtain ⟨C₀,hC₀,hLip⟩ := round_angular_boundedLone_lipschitz hn₀ h (add_nonneg hM hε.le)
  have hL := round_bounded_lone_of_ltwo hUL hu₂ hUM
  have hN : Tendsto (fun j => N (U j)) atTop (𝓝 (N u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hT := hL.const_mul C₀
    rw [mul_zero] at hT
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact hLip l (hU j).continuous.measurable (hvm.add measurable_const) (hUB j) huB)
  have hPt : ∀ᵐ x ∂round n, Tendsto (fun j => U j x) atTop (𝓝 (u x)) :=
    hPoint.mono fun x hx => hx.add_const ε
  have hDef := normalDefect_bounded_convergence h
    (fun j => (hU j).continuous.aestronglyMeasurable)
    (fun j => (round_support n).mono (hUB j)) hPt
  have hF := padded_fisher_convergence h D hv hd ((round_support n).mono fun x hx => (hVb x hx).1)
    hW (fun j => (round_support n).mono fun x hx => (hWb j x hx).1) hPoint hGrad hε
  have hF' : Tendsto J atTop (𝓝 (∫ x,weakFisherDensity A u dv x ∂weighted ρ)) := by
    simpa only [J,U,u,hUG] using hF
  have hI := weak_weighted_integral_convergence D hUL hu₂ hUM
  have hELim : Tendsto E₁ atTop (𝓝 (2*E)) := by
    simpa only [E₁,mul_zero,add_zero] using (hDG.const_mul (2*l*D.upper^2)).const_add (2*E)
  have hHLim : Tendsto H₁ atTop (𝓝 (2*H+2*l*‖K₀-K‖^2)) :=
    (((hC.sub_const K).norm.pow 2).const_mul (2*l)).const_add (2*H)
  let c := 16+8/(1-Real.exp (-1))
  have hLeft := hN.const_mul s⁻¹
  have hRight := ((((hDef.const_mul 4).add (hELim.const_mul (24*(8+c/2)))).add
    (hHLim.const_mul (12*(8+5*c)))).const_mul s⁻¹).add
      ((hI.add hF').const_mul (perturbationFisherConstant*Real.sqrt q))
  exact le_of_tendsto_of_tendsto' hLeft hRight hStep

end YauGap.Recovery
