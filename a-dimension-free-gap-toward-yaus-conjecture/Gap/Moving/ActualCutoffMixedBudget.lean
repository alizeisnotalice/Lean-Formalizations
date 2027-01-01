module

public import Gap.Moving.ActualCutoffEnergyBudget
public import Gap.Moving.ActualCutoffAngleSource
public import Gap.Moving.MovingPrimitiveGradientBorel

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection

set_option maxHeartbeats 2100000 in
/-- Apply the true (W17) estimate to the actual Borel central charge
and the cutoff gradient used in (W20). -/
theorem actual_cutoff_mixed_budget {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T)
    (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ ε^2/32)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ y,⟪A y (roundH2Gradient B.u y),roundH2Gradient B.u y⟫_ℝ ∂weighted ρ) ≤ 9*K)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hLaw : raw (ρ*W) = B.law) {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let χ t := sharpHighMovingCutoff s t (B.scale t)
    let dH t x := (1-χ t x) • obstacleWeightedGrad b B.p B.u x+W x • (-gradS (χ t) x)
    let J t := stressHeatPrimitiveGradient τ (W*F t) t (cutoffTime t)
    let C₁ := 192*C*Real.exp 1935000+bandHeatConstant C
    let C₂ := 2*(24*C*Real.exp 1935000)*C₁
    let C₃ := (68*(D:ℝ)/Real.log 2)*((145/2:ℝ)*(96/95:ℝ)*C₁+(384/191:ℝ)*Real.sqrt C₂)
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal
      |∫ x,⟪dH (Real.exp w) x,A x (J (Real.exp w) x)⟫_ℝ ∂τ|) ≤
      ENNReal.ofReal ((((96/94:ℝ)*bandLogTimeConstant c C*(8*Real.exp 2/ε)+C₃/3)*M^2)*s*K) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let Z t := W*F t
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  have hMem (t : ℝ) (ht : t ∈ Ioc 0 T) : MemLp (Z t) 2 τ := by
    let hZ := hW.mul (m.bd _ ht).charge
    obtain ⟨M',hM'⟩ := hZ.bdd
    exact MemLp.of_bound hZ.meas.aestronglyMeasurable M'
      (pair.2.2.1.2.1.mono fun x hx => by simpa only [Real.norm_eq_abs] using hM' x hx)
  let f (t : ℝ) : Lp ℝ 2 τ := if ht : t ∈ Ioc 0 T then (hMem t ht).toLp (Z t) else 0
  have hf (t : ℝ) (ht : t ∈ Ioc 0 T) : f t =ᵐ[τ] Z t := by
    unfold f
    rw [dite_eq_left ht]
    exact (hMem t ht).coeFn_toLp
  have huM : ∀ᵐ (x : Amb n) ∂τ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with x h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hfB (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (0 ≤ᵐ[τ] (f t : Amb n → ℝ)) ∧ (∀ᵐ x ∂τ,f t x ≤ M^4) ∧
      (τ.withDensity fun x => ENNReal.ofReal (f t x)) ≤ B.law.restrict (B.central t) := by
    have hZ := hW.mul (m.bd _ ht).charge
    have hZ₀ : ∀ᵐ x ∂τ, Z t x ≤ M^4 := by
      filter_upwards [hWL,huM,pair.2.2.1.2.1] with x hX hU hx
      change W x*F t x ≤ M^4
      have hM₀ : max (weightedH2Value B.p B.u x-b) 0 ≤ M :=
        max_le ((sub_le_self _ B.hb).trans hU) B.hM
      exact (mul_le_of_le_one_right (hW.pos _ hx) ((m.bd _ ht).sup _ hx)).trans
        (hX.trans_le (pow_le_pow_left₀ (le_max_right _ _) hM₀ 4))
    have hF₀ : (τ.withDensity fun x => ENNReal.ofReal (f t x)) = raw (ρ*Z t) := by
      have he : τ.withDensity (fun x => ENNReal.ofReal (f t x)) =
          τ.withDensity (fun x => ENNReal.ofReal (Z t x)) :=
        withDensity_congr_ae ((hf t ht).mono fun x hx => congrArg ENNReal.ofReal hx)
      refine he.trans ?_
      rw [show τ = (round n).withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl,
        ← withDensity_mul _ pair.1.continuous.measurable.ennreal_ofReal hZ.meas.ennreal_ofReal]
      apply withDensity_congr_ae
      filter_upwards [round_support n] with x hx
      exact (ENNReal.ofReal_mul (pair.2.2.2 x hx).1.le).symm
    refine ⟨(pair.2.2.1.2.1.and (hf t ht)).mono
        (fun x hx => hx.2.symm ▸ hZ.pos x hx.1),
      ((hf t ht).and hZ₀).mono (fun _ hx => hx.1.trans_le hx.2),?_⟩
    rw [hF₀,show ρ*Z t = (ρ*W)*F t from (mul_assoc _ _ _).symm]
    simpa only [ENNReal.ofReal_one,one_smul] using
      B.mask_le ht ((rho_charge B.p pair).mul hW) hLaw (m.bd _ ht)
  have hW17 := actual_cutoff_energy_budget hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq hqK B.hq₀
    B.hu hE B.hc B.hcc B.hT hT₁ B.hTU B.hsmall hCut hN hLog hD f hfB
  refine le_trans (le_of_eq ?_) hW17
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  let t := Real.exp w
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  apply congrArg (fun z : ℝ => ENNReal.ofReal |z|)
  unfold cutoffPrimitiveEnergy
  apply integral_congr_ae
  filter_upwards [hWL] with x hx
  have hJ := stressHeatPrimitiveGradient_congr (hf t ht) t (cutoffTime t) x
  change ⟪(1-sharpHighMovingCutoff s t (B.scale t) x) • obstacleWeightedGrad b B.p B.u x+
      W x • (-gradS (sharpHighMovingCutoff s t (B.scale t)) x),
      A x (stressHeatPrimitiveGradient τ (Z t) t (cutoffTime t) x)⟫_ℝ = _
  rw [hx,← hJ]
  rfl

end YauGap.Moving
