module

public import Gap.Angular.AngularParetoBoundary
public import Gap.Angular.RetainedChargeBorel
public import Gap.Moving.ActualAngularInitialBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison YauGap.Selection YauGap.Endpoint

set_option maxHeartbeats 950000 in
/-- The retained angular boundary at zero is a real log-integrable
observable with the original defect budget. -/
theorem actual_W20_initial_real {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {D K : ℝ} {F : ℝ → Amb n → ℝ}
    (hD : 0 ≤ D) (hW : Charge W)
    (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (m : MovingMask B D F) (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (y : RoundDomain n) (hq : weightedH2Value B.p B.q = weightedH2X B.p pair.1.continuous s y)
    (hK : ⟪weightedH2Value B.p y,weightedH2L B.p A pair.2.1.continuous y⟫_ℝ +
      ⟪weightedH2Value B.p B.q,weightedH2L B.p A pair.2.1.continuous B.q⟫_ℝ ≤ K) :
    let H t x := (1-sharpHighMovingCutoff s t (B.scale t) x)*W x
    let I w := RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) (H (Real.exp w) ∘ radial n)
    let O := Iic (Real.log T)
    IntegrableOn I O ∧ (∫ w in O,I w) ≤ M^6*D*movingBandResidence c C*s*K := by
  let H t x := (1-sharpHighMovingCutoff s t (B.scale t) x)*W x
  let I w := RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) (H (Real.exp w) ∘ radial n)
  let O := Iic (Real.log T)
  let μ := volume.restrict O
  obtain ⟨H₀,hH₀m,hH₀⟩ := actual_retained_charge_borel B hW
  have hRet (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H₀ t x ≤ W x := by
    have hχ := sharpHighScalarCutoff_mem_Icc (s/t^18) (B.scale t x)
    rw [(hH₀ t ht).2 x hx]
    exact mul_le_of_le_one_left (hW.pos x hx) (sub_le_self _ hχ.1)
  let I₀ w := physicalAngularBoundary hn ρ A 0 (W*F (Real.exp w)) (H₀ (Real.exp w))
  have hF : Measurable (Function.uncurry (fun t => W*F t)) := (hW.meas.comp measurable_snd).mul m.hm
  have hI₀ : Measurable I₀ := by
    have h := physical_angular_boundary_borel hn pair hF hH₀m
    exact h.comp (Real.measurable_exp.prodMk (measurable_const (a := (0:ℝ))))
  have hW₀ : ∀ᵐ w ∂μ, w ∈ O := ae_restrict_mem measurableSet_Iic
  have hTime (w : ℝ) (hw : w ∈ O) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hEq (w : ℝ) (hw : w ∈ O) :
      RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) (H₀ (Real.exp w) ∘ radial n) = I w := by
    have he : H₀ (Real.exp w) ∘ radial n = H (Real.exp w) ∘ radial n :=
      funext (fun x => (hH₀ _ (hTime w hw)).2 (radial n x) (norm_radial x))
    unfold I
    rw [he]
  have hIe : I₀ =ᵐ[μ] I := hW₀.mono fun w hw => by
    unfold I₀
    rw [physicalAngularBoundary_eq_angularI hn B.p pair 0 (hW.mul (m.bd _ (hTime w hw)).charge)
      (hH₀ _ (hTime w hw)).1,hEq w hw]
  have hIpos : 0 ≤ᵐ[μ] I := hW₀.mono fun w hw => by
    rw [← hEq w hw,actual_rotation_angle_zero hn B.p pair (hW.mul (m.bd _ (hTime w hw)).charge) (hH₀ _ (hTime w hw)).1]
    apply integral_nonneg_of_ae
    filter_upwards [round_support n] with x hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le ((hW.mul (m.bd _ (hTime w hw)).charge).pos _ hx))
      (mul_nonneg (pair.2.2.2 x hx).1.le ((hH₀ _ (hTime w hw)).1.pos _ hx)))
      (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1))
  have hBudget := actual_angular_initial_log_budget B hD hW hWL m (fun t ht => (hH₀ t ht).1) hRet y hq hK
  have hB := (lintegral_congr_ae (hW₀.mono fun w hw => congrArg ENNReal.ofReal (hEq w hw).symm)).trans_le hBudget
  have hInt : Integrable I μ :=
    ⟨hI₀.aestronglyMeasurable.congr hIe,(hasFiniteIntegral_iff_ofReal hIpos).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hCoeff : 0 ≤ M^6*D*movingBandResidence c C*s*K := by
    have := (sq_nonneg ‖weightedH2Value B.p B.q‖).trans hqK
    have := movingBandResidence_nonneg B.hc B.hcc
    have := B.hs
    have := B.hM
    positivity
  exact ⟨hInt,(ENNReal.ofReal_le_ofReal_iff hCoeff).mp ((ofReal_integral_eq_lintegral_ofReal hInt hIpos).trans_le hB)⟩

end YauGap.Geometry
