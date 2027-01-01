module

public import Gap.Recovery.SingleTimeAngularWeakTransfer
public import Gap.Recovery.RoundDensityMassApproximation
public import Gap.Recovery.AnnulusRootApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem physicalDensity_memLp {ρ f : Amb n → ℝ} (hρ : Continuous ρ)
    (hf : MemLp f 2 (round n)) : MemLp (ρ*f) 2 (round n) := by
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hρ.continuousOn
  exact memLp_round_bdd_smul hρ.aestronglyMeasurable hf
    (hC.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)


set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
/-- The actual single-time angular energy estimate for a real volume
(H^1) charge. The positive majorant needs only bounded values and
one positive heat primitive budget. -/
theorem actual_singleTimeAngular_weak_real (hn : 2 ≤ n)
    {ρ V G : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dG : Amb n → Amb n}
    (hV : MemLp V 2 (round n)) (hG : VolumeHOne G dG)
    (hGm : Measurable G)
    {s C l q E H M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hVB : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 M)
    (hGB : ∀ x, ‖x‖ = Real.sqrt n → |G x| ≤ C*V x)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dG) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hG.1.toLp G) (hG.2.1.toLp dG)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let hρG := physicalDensity_memLp h.1.continuous hG.1
    let hn₀ : 0 < n := by omega
    let U := s⁻¹ • roundPrimitiveGraphMap hn₀ hl.le (hρG.toLp (ρ*G))
    |s⁻¹*RoundNormal.angularI n hn₀ ρ A l (G ∘ radial n) (G ∘ radial n) +
      2*(∫ x,⟪A x (dG x),roundH2Gradient U x⟫_ℝ ∂weighted ρ)| ≤
      s⁻¹*(normalDefect ρ A G+12*(2*E)+6*(2*H)) +
        (1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  intro hρG hn₀ U
  let μ := round n
  obtain ⟨D⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  obtain ⟨x₀,hx₀⟩ := (round_support n).exists
  have hUp : 0 < D.upper := (D.lower_pos.trans_le (D.lower_le _ hx₀)).trans_le (D.le_upper _ hx₀)
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  let P₀ := fun j => regularizedCharge D (t j) G
  let W₀ := fun j => regularizedCharge D (t j) V
  have hρB : ∀ᵐ x ∂μ, |ρ x| ≤ D.upper := (round_support n).mono fun x hx => by
    rw [abs_of_nonneg ((h.2.2.2 x hx).1.le)]
    exact D.le_upper _ hx
  have hρV : MemLp (ρ*V) 2 μ := memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable hV hρB
  have hV₀ : 0 ≤ᵐ[μ] V := (round_support n).mono fun x hx => (hVB x hx).1
  have hVb : ∀ᵐ x ∂μ, |ρ x*V x| ≤ D.upper*M := by
    filter_upwards [round_support n,hρB] with x hx hy
    rw [abs_mul,abs_of_nonneg (hVB x hx).1]
    exact mul_le_mul hy (hVB x hx).2 (hVB x hx).1 hUp.le
  have hDom : ∀ᵐ x ∂μ, G x^2 ≤ C^2*V x*V x := by
    filter_upwards [round_support n] with x hx
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hGB x hx) 2
    rw [sq_abs,mul_pow] at hh
    exact hh.trans_eq (by ring)
  have hWS (j : ℕ) : ContDiff ℝ ∞ (W₀ j) :=
    regularizedCharge_smooth hn₀ D h.1 (ht j) (hρV.integrable (by norm_num))
  have hWM := regularizedCharge_ltwo_convergence hn₀ D h.1 hV hρV
  obtain ⟨hPS,hPM,hPD⟩ := round_density_heat_volumeHOne hn₀ D h.1 hG
  have hPL (j : ℕ) : MemLp (P₀ j) 2 μ := memLp_roundSupport (round_support n) (hPS j).2.continuous
  have hPConv := tendsto_toLp_of_norm_sq_difference hPL hG.1
    (by simpa only [P₀,t,regularizedCharge,Real.norm_eq_abs,sq_abs] using hPM)
  obtain ⟨k,hk,hPpos⟩ := (tendstoInMeasure_of_tendsto_Lp hPConv).exists_seq_tendsto_ae
  have hPRep : ∀ᵐ x ∂μ, ∀ j, (hPL (k j)).toLp (P₀ (k j)) x = P₀ (k j) x :=
    ae_all_iff.mpr fun j => (hPL (k j)).coeFn_toLp
  let P := P₀ ∘ k
  let W := W₀ ∘ k
  have hPPoint : ∀ᵐ x ∂μ, Tendsto (fun j => P j x) atTop (𝓝 (G x)) := by
    filter_upwards [hPpos,hPRep,hG.1.coeFn_toLp] with x hx hy hz
    have hh : Tendsto (fun j => (hPL (k j)).toLp (P₀ (k j)) x) atTop (𝓝 (hG.1.toLp G x)) := hx
    rw [hz] at hh
    exact hh.congr hy
  have hWpos (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W j x :=
    regularizedCharge_nonneg hn₀ D (ht _) hV₀ hx
  have hDom' (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |P j x| ≤ C*W j x := by
    have hh := regularizedCharge_domination hn₀ D (ht (k j)) hC
      (hρV.integrable (by norm_num)) (hρV.integrable (by norm_num)) hV₀ hV₀ hDom hx
    change |P j x| ≤ C*Real.sqrt (W j x)*Real.sqrt (W j x) at hh
    rwa [mul_assoc,← pow_two,Real.sq_sqrt (hWpos j x hx)] at hh
  have hWJ (j : ℕ) : ∀ᵐ x ∂μ, Endpoint.roundHeatPrimitive n l (ρ*W j) x ≤ s*q :=
    (round_support n).mono fun x hx => regularizedCharge_primitive hn₀ D h.1 hl.le (ht _)
      (mul_nonneg hUp.le hM) hρV hVb hVJ hx
  let M' := max (C*M) (C*(D.upper*M/D.lower))
  have hM' : 0 ≤ M' := (mul_nonneg hC hM).trans (le_max_left _ _)
  have hWb (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : W j x ≤ D.upper*M/D.lower :=
    (le_abs_self _).trans (regularizedCharge_abs_le hn₀ D (ht _) (mul_nonneg hUp.le hM)
      (hρV.integrable (by norm_num)) hVb hx)
  have hPB (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |P j x| ≤ M' :=
    (hDom' j x hx).trans ((mul_le_mul_of_nonneg_left (hWb j x hx) hC).trans (le_max_right _ _))
  have hGB' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |G x| ≤ M' :=
    (hGB x hx).trans ((mul_le_mul_of_nonneg_left (hVB x hx).2 hC).trans (le_max_left _ _))
  have hPML : Tendsto (fun j => ∫ x,(P j x-G x)^2 ∂μ) atTop (𝓝 0) :=
    hPM.comp hk.tendsto_atTop
  have hρPM := round_fixed_mul_ltwo_convergence hG.1 (fun j => hPL (k j)) h.1.continuous hPML
  exact actual_singleTimeAngular_weak_transfer hn h D hV hG hGm hρG hs hC hl hl₁ hq hE hH hM' hGB'
    hDiv hCurl (fun j => hWS (k j)) (fun j => (hPS (k j)).2) hWpos hPB hDom' hWJ
    (hWM.comp hk.tendsto_atTop) hPPoint hPML (hPD.comp hk.tendsto_atTop) hρPM

end YauGap.Recovery
