module

public import Gap.Geometry.PhysicalRotationPairBounds

/-! # The actual integrated curvature term in the weak angular identity -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Transfer YauGap.Heat
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}

def physicalAngularCurvature (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (a b : ℝ) (F W : Amb n → ℝ) : ℝ :=
  (((n : ℝ)+1)/n)*(physicalRotationTimePair angularTensorAction hn a b
    (fun x => tensorCoordinates (normalChargeTensor ρ A F x))
    (fun x => tensorCoordinates (normalChargeTensor ρ A W x))-
    physicalRotationTimePair angularScalarAction hn a b (ρ*F) (ρ*W)/((n : ℝ)+1))

theorem normalChargeCoordinates_norm_le (hn : 0 < n) (h : SmoothPair ρ A) (hF : Charge F) :
    ∀ᵐ x ∂round n, ‖tensorCoordinates (normalChargeTensor ρ A F x)‖ ≤ (ρ*F) x := by
  filter_upwards [round_support n] with x hx
  have h₀ : 0 ≤ ρ x*F x := mul_nonneg (h.2.2.2 x hx).1.le (hF.pos x hx)
  have hB : ‖tensorCoordinates (complement A x)‖ ≤ 1 := by
    have hB := complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1
    change ‖tensorCoordinates (complement A x)‖^2 ≤ 1 at hB
    nlinarith only [hB,norm_nonneg (tensorCoordinates (complement A x))]
  rw [normalChargeTensor,map_smul,norm_smul,Real.norm_of_nonneg h₀]
  exact mul_le_of_le_one_right h₀ hB

theorem normalChargeCoordinates_memLp (hn : 0 < n) (h : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    (hF : Charge F) : MemLp (fun x => tensorCoordinates (normalChargeTensor ρ A F x)) 2 (round n) := by
  have h₁ := (rho_charge p h).mul hF
  obtain ⟨M,hM⟩ := h₁.bdd
  have hB : Continuous (fun x => tensorCoordinates (complement A x)) :=
    (LinearMap.continuous_of_finiteDimensional tensorCoordinates).comp
      (continuous_complement h.2.1.continuous)
  have hM' : Measurable (fun x => tensorCoordinates (normalChargeTensor ρ A F x)) := by
    have hm : Measurable (fun x => (ρ*F) x • tensorCoordinates (complement A x)) := h₁.meas.smul hB.measurable
    simpa only [normalChargeTensor,map_smul,Pi.mul_apply] using hm
  refine MemLp.of_bound hM'.aestronglyMeasurable M ?_
  filter_upwards [normalChargeCoordinates_norm_le hn h hF,round_support n] with x hx hy
  exact hx.trans ((le_abs_self _).trans (hM x hy))

theorem physicalScalarTimePair_eq_heat (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {L : ℝ} (hL : 0 ≤ L) (hF : Charge F) (hW : Charge W) :
    physicalRotationTimePair angularScalarAction hn 0 L (ρ*F) (ρ*W) =
      ∫ l in 0..L,∫ x,F x*heatApply (kernel n) l (ρ*W) x ∂weighted ρ := by
  let f := ρ*F
  let w := ρ*W
  have hw := (rho_charge p h).mul hW
  have hf := (rho_charge p h).mul hF
  have hf₂ := charge_memLp hf
  have hw₂ := charge_memLp hw
  unfold physicalRotationTimePair
  rw [← weakRotationVolumePair_eq _ angularScalarAction_continuous.measurable angularScalarAction_isometry _
    hf₂.coeFn_toLp hw₂.coeFn_toLp,weakRotationVolumePair_interval hn hL]
  apply intervalIntegral.integral_congr_ae
  refine ae_of_all _ fun l hl => ?_
  rw [uIoc_of_le hL] at hl
  rw [weakRotationVolumePair_eq _ _ _ _ hf₂.coeFn_toLp hw₂.coeFn_toLp,weighted_integral_eq_mul h]
  let μ := tensorHeatLaw n hn (Real.toNNReal l)
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let J (q : Amb n × TensorRotationGroup n) := f q.1*w ((q.2 : End n) q.1)
  have hJ : Integrable J ((round n).prod μ) := by
    have hD₁ : Observable (fun (_ : Amb n) (_ : TensorRotationGroup n) => 1) :=
      ⟨continuous_const,fun _ _ _ => zero_le_one,fun _ _ _ => rfl⟩
    have he : J = signedPair f w (fun _ _ => 1) := by funext q; exact (mul_one _).symm
    have hm : Measurable J := he ▸ signed_measurable hf hw hD₁
    obtain ⟨M,hM⟩ := hf.bdd
    obtain ⟨N,hN⟩ := hw.bdd
    apply Integrable.of_bound hm.aestronglyMeasurable (max M 0*N)
    have hS : ∀ᵐ q ∂(round n).prod μ, ‖(q : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
      measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
    filter_upwards [hS] with q hq
    have hq' : ‖(q.2 : End n) q.1‖ = Real.sqrt n := by rw [Unitary.norm_map,hq]
    change ‖f q.1*w ((q.2 : End n) q.1)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ((hM _ hq).trans (le_max_left _ _)) (hN _ hq') (abs_nonneg _) (le_max_right _ _)
  change (∫ g,∫ x,⟪f x,angularScalarAction g (w ((g : End n) x))⟫_ℝ ∂round n ∂μ) =
    ∫ x,ρ x*(F x*heatApply (kernel n) l w x) ∂round n
  simp only [angularScalarAction,ContinuousLinearMap.id_apply,Real.inner_apply]
  change (∫ g,∫ x,J (x,g) ∂round n ∂μ) = _
  rw [← integral_prod_symm _ hJ,integral_prod _ hJ]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change (∫ g, f x*w ((g : End n) x) ∂μ) = _
  rw [integral_const_mul]
  change f x*scalarRotationHeat hn l.toNNReal w x = _
  rw [borel_orbit hn hl.1 hw.meas hx]
  simp only [f,Pi.mul_apply]
  ring

theorem physicalAngularCurvature_abs_le (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {L : ℝ} (hL : 0 ≤ L) (hF : Charge F) (hW : Charge W) :
    |physicalAngularCurvature hn ρ A 0 L F W| ≤
      4*(∫ l in 0..L,∫ x,F x*heatApply (kernel n) l (ρ*W) x ∂weighted ρ) := by
  let f := ρ*F
  let w := ρ*W
  let U x := tensorCoordinates (normalChargeTensor ρ A F x)
  let V x := tensorCoordinates (normalChargeTensor ρ A W x)
  let μ := rotationTimeMixture hn 0 L
  let J := physicalRotationTimePair angularScalarAction hn 0 L f w
  let P := physicalRotationTimePair angularTensorAction hn 0 L U V
  have hP : |P| ≤ J := by
    have h := physicalRotationPair_abs_le angularTensorAction angularTensorAction_continuous.measurable
      angularTensorAction_isometry μ (normalChargeCoordinates_memLp hn h p hF)
      (normalChargeCoordinates_memLp hn h p hW) ((rho_charge p h).mul hF) ((rho_charge p h).mul hW)
      (normalChargeCoordinates_norm_le hn h hF) (normalChargeCoordinates_norm_le hn h hW)
    simpa only [P,J,f,w,μ,physicalRotationTimePair,angularScalarAction,
      ContinuousLinearMap.id_apply,Real.inner_apply] using h
  have hJ₀ := (abs_nonneg P).trans hP
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  have hCoef₀ : 0 ≤ (((n : ℝ)+1)/n) := by positivity
  have hCoef : (((n : ℝ)+1)/n) ≤ 2 := (div_le_iff₀ hn₀).mpr (by linarith only [hn'])
  have hd : 0 ≤ J/((n:ℝ)+1) := by positivity
  have hd' : J/((n:ℝ)+1) ≤ J := div_le_self hJ₀ (by linarith only [hn'])
  have hAbs : |P-J/((n:ℝ)+1)| ≤ 2*J := by
    have h := abs_sub P (J/((n:ℝ)+1))
    rw [abs_of_nonneg hd] at h
    linarith only [h,hP,hd']
  change |(((n : ℝ)+1)/n)*(P-J/((n:ℝ)+1))| ≤ _
  rw [abs_mul,abs_of_nonneg hCoef₀,← physicalScalarTimePair_eq_heat hn p h hL hF hW]
  change (((n : ℝ)+1)/n)*|P-J/((n:ℝ)+1)| ≤ 4*J
  exact (mul_le_mul hCoef hAbs (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end YauGap.Geometry
