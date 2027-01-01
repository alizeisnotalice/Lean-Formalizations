module

public import Gap.Recovery.RoundPrimitiveGraphMap
public import Gap.Recovery.PerturbationWeakDefect
public import Gap.Core.Transfer.ChargePair

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- Genuine H² heat-primitive gradients and the physical angular law
pass the single-time smooth estimate to strong weak charge jets. -/
theorem actual_singleTimeAngular_weak_transfer (hn : 2 ≤ n)
    {ρ V G : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (D : RoundDensityBounds ρ) {dG : Amb n → Amb n}
    (hV : MemLp V 2 (round n)) (hG : VolumeHOne G dG)
    (hGm : Measurable G) (hρG : MemLp (ρ*G) 2 (round n))
    {s C l q E H M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hGB : ∀ x, ‖x‖ = Real.sqrt n → |G x| ≤ M)
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dG) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hG.1.toLp G) (hG.2.1.toLp dG)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n))
    {W P : ℕ → Amb n → ℝ} (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hP : ∀ j, ContDiff ℝ ∞ (P j))
    (hW₀ : ∀ j x, ‖x‖ = Real.sqrt n → 0 ≤ W j x)
    (hPB : ∀ j x, ‖x‖ = Real.sqrt n → |P j x| ≤ M)
    (hpDom : ∀ j x, ‖x‖ = Real.sqrt n → |P j x| ≤ C*W j x)
    (hWJ : ∀ j, ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*W j) x ≤ s*q)
    (hWlim : Tendsto (fun j => ∫ x,(W j x-V x)^2 ∂round n) atTop (𝓝 0))
    (hPpoint : ∀ᵐ x ∂round n, Tendsto (fun j => P j x) atTop (𝓝 (G x)))
    (hPmass : Tendsto (fun j => ∫ x,(P j x-G x)^2 ∂round n) atTop (𝓝 0))
    (hPgrad : Tendsto (fun j => ∫ x,‖gradS (P j) x-dG x‖^2 ∂round n) atTop (𝓝 0))
    (hρPmass : Tendsto (fun j => ∫ x, (ρ x*P j x-ρ x*G x)^2 ∂round n) atTop (𝓝 0)) :
    let hn₀ : 0 < n := by omega
    let U := s⁻¹ • roundPrimitiveGraphMap hn₀ hl.le (hρG.toLp (ρ*G))
    |s⁻¹*RoundNormal.angularI n hn₀ ρ A l (G ∘ radial n) (G ∘ radial n) +
      2*(∫ x,⟪A x (dG x),roundH2Gradient U x⟫_ℝ ∂weighted ρ)| ≤
      s⁻¹*(normalDefect ρ A G+12*(2*E)+6*(2*H)) +
        (1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  intro hn₀ U
  let μ := round n
  let K := weakAnnulusNormalCurl hn₀ h (hG.1.toLp G) (hG.2.1.toLp dG)
  have hPL (j : ℕ) : MemLp (P j) 2 μ := memLp_roundSupport (round_support n) (hP j).continuous
  have hGL (j : ℕ) : MemLp (gradS (P j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hP j)).continuous
  have hML := tendsto_toLp_of_norm_sq_difference hPL hG.1
    (by simpa only [Real.norm_eq_abs,sq_abs] using hPmass)
  have hDL := tendsto_toLp_of_norm_sq_difference hGL hG.2.1 hPgrad
  let Q := fun j => weakAnnulusNormalCurl hn₀ h ((hPL j).toLp (P j)) ((hGL j).toLp (gradS (P j)))
  have hQ : Tendsto Q atTop (𝓝 K) := by
    let a := fun j => ((hPL j).toLp (P j),(hGL j).toLp (gradS (P j)))
    let b := (hG.1.toLp G,hG.2.1.toLp dG)
    have hPair : Tendsto a atTop (𝓝 b) := hML.prodMk_nhds hDL
    have hCt : ContinuousAt (Function.uncurry (weakAnnulusNormalCurl hn₀ h)) b :=
      (weakAnnulusNormalCurl_continuous hn₀ h).continuousAt
    change Tendsto (Function.uncurry (weakAnnulusNormalCurl hn₀ h) ∘ a) atTop
      (𝓝 (Function.uncurry (weakAnnulusNormalCurl hn₀ h) b))
    exact hCt.tendsto.comp hPair
  let E₁ := fun j => 2*E+2*l*D.upper^2*(∫ x,‖gradS (P j) x-dG x‖^2 ∂μ)
  let H₁ := fun j => 2*H+2*l*‖Q j-K‖^2
  have hE₁ (j : ℕ) : 0 ≤ E₁ j := by
    have hh : 0 ≤ ∫ x,‖gradS (P j) x-dG x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    dsimp [E₁]
    positivity
  have hH₁ (j : ℕ) : 0 ≤ H₁ j := by dsimp [H₁]; positivity
  have hD₁ (j : ℕ) := weak_annulus_current_dual_stable h D hG.2.1 (hP j) hl hDiv
  have hC₁ (j : ℕ) := weakNormalCurl_dual_stable hn₀ h (hP j) hl K hCurl
  let N := fun (f : Amb n → ℝ) => RoundNormal.angularI n hn₀ ρ A l (f ∘ radial n) (f ∘ radial n)
  let C₀ := (1+180/(1-Real.exp (-1)))*C^2*q
  have hStep (j : ℕ) : ∃ Z : Amb n → ℝ, ContDiff ℝ ∞ Z ∧
      (∀ x, ‖x‖ = Real.sqrt n → Z x = s⁻¹*Endpoint.roundHeatPrimitive n l (ρ*P j) x) ∧
      |s⁻¹*N (P j)+2*mixedEnergy (weighted ρ) A (P j) Z| ≤
        s⁻¹*(normalDefect ρ A (P j)+12*E₁ j+6*H₁ j)+C₀*(∫ x,W j x ∂weighted ρ) := by
    obtain ⟨Z,hz,hzRep,hBound⟩ := actual_singleTimeAngular_real hn h (hW j).continuous (hP j)
      (hW₀ j) hs hC hl hl₁ hq (hE₁ j) (hH₁ j) (hpDom j) (hWJ j) (hD₁ j) (hC₁ j)
    rw [charge_pair hn₀ h hl (hP j)] at hBound
    exact ⟨Z,hz,hzRep,hBound⟩
  choose Z hZ hZRep hEst using hStep
  have hρP (j : ℕ) : MemLp (ρ*P j) 2 μ := memLp_roundSupport (round_support n) (h.1.mul (hP j)).continuous
  let T := fun j => (hρP j).toLp (ρ*P j)
  let T₀ := hρG.toLp (ρ*G)
  have hT : Tendsto T atTop (𝓝 T₀) := tendsto_toLp_of_norm_sq_difference hρP hρG
    (by simpa only [Pi.mul_apply,Real.norm_eq_abs,sq_abs] using hρPmass)
  let R := roundPrimitiveGraphMap hn₀ hl.le
  let U' := fun j => s⁻¹ • R (T j)
  have hU' : Tendsto U' atTop (𝓝 U) :=
    (R.continuous.tendsto T₀ |>.comp hT).const_smul s⁻¹
  have hUZ (j : ℕ) : U' j = smoothRoundH2 (round n) (round_support n) (Z j) (hZ j) :=
    roundPrimitiveGraphMap_smooth_rep hn₀ hl.le (h.1.mul (hP j)).continuous (hZ j) (hZRep j)
  have hZgrad (j : ℕ) : MemLp (gradS (Z j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hZ j)).continuous
  have hGrad : Tendsto (fun j => ∫ x,‖gradS (Z j) x-roundH2Gradient U x‖^2 ∂μ) atTop (𝓝 0) := by
    have hRep (j : ℕ) : roundH2Gradient (U' j) =ᵐ[μ] gradS (Z j) := by
      rw [hUZ j]
      exact (hZgrad j).coeFn_toLp
    exact roundLp_sq_error_of_limit (roundH2Gradient.continuous.tendsto U |>.comp hU') hRep (EventuallyEq.rfl)
  have hPair := weak_stress_gradient_pair_convergence h D hGL hG.2.1 hZgrad
    (Lp.memLp (roundH2Gradient U)) hPgrad hGrad
  have hNative (j : ℕ) : mixedEnergy (weighted ρ) A (P j) (Z j) =
      ∫ x,⟪A x (gradS (P j) x),gradS (Z j) x⟫_ℝ ∂weighted ρ := by
    unfold mixedEnergy
    apply integral_congr_ae
    filter_upwards [h.2.2.1.2.2.2.1] with x hx
    let f := gradient (P j) x
    let g := gradient (Z j) x
    have h1 : A x (proj x f) = A x f := DFunLike.congr_fun (comp_proj_of_annihilates hx.1) f
    have h2 : proj x (A x f) = A x f := DFunLike.congr_fun (proj_comp_of_admissible hx) f
    change ⟪A x f,g⟫_ℝ = ⟪A x (proj x f),proj x g⟫_ℝ
    rw [h1,← proj_inner_swap,h2]
  obtain ⟨B,hB,hLip⟩ := round_angular_boundedLone_lipschitz hn₀ h hM
  have hL := round_bounded_lone_of_ltwo hPL hG.1 hPmass
  have hN : Tendsto (fun j => N (P j)) atTop (𝓝 (N G)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hUp := hL.const_mul B
    rw [mul_zero] at hUp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact hLip l (hP j).continuous.measurable hGm (hPB j) hGB)
  have hWl (j : ℕ) : MemLp (W j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hW j).continuous
  have hWm := weak_weighted_integral_convergence D hWl hV hWlim
  have hDef := normalDefect_bounded_convergence h (fun j => (hP j).continuous.aestronglyMeasurable)
    (fun j => (round_support n).mono (hPB j)) hPpoint
  have hEL : Tendsto E₁ atTop (𝓝 (2*E)) := by
    simpa only [E₁,mul_zero,add_zero] using (hPgrad.const_mul (2*l*D.upper^2)).const_add (2*E)
  have hHL : Tendsto H₁ atTop (𝓝 (2*H)) := by
    simpa only [H₁,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (((hQ.sub_const K).norm.pow 2).const_mul (2*l)).const_add (2*H)
  have hLeft := ((hN.const_mul s⁻¹).add (hPair.const_mul 2)).abs
  have hRight := (((hDef.add (hEL.const_mul 12)).add (hHL.const_mul 6)).const_mul s⁻¹).add (hWm.const_mul C₀)
  exact le_of_tendsto_of_tendsto' hLeft hRight (fun j => by simpa only [hNative] using hEst j)

end YauGap.Recovery
