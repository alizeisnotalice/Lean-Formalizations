module

public import Gap.Core.Transfer.ChargePair
public import Gap.Angular.ChargeTensorAdjoint

/-! # Angular order and domination in the actual rotation law -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Transfer Endpoint InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem tangentLoss_nonneg (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (g : TensorRotationGroup n) :
    0 ≤ tangentLoss A x g := by
  let L : End n →ₗ[ℝ] TensorCoordinates n := Geometry.tensorCoordinates
  let y := (g : End n) x
  let T := complement A
  have hy : ‖y‖ = Real.sqrt n := (Unitary.norm_map g x).trans hx
  have hS : ∀ u v, ⟪T y u,v⟫_ℝ = ⟪u,T y v⟫_ℝ :=
    complement_symmetric (h.2.2.2 y hy).2.1
  have hB : ‖L (T x)‖ ≤ 1 := by
    have hb : ‖L (T x)‖^2 ≤ 1 := complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1
    nlinarith only [hb,norm_nonneg (L (T x))]
  have hRy : ‖L (T y)‖ ≤ 1 := by
    have hb : ‖L (T y)‖^2 ≤ 1 := complement_hsSq_le_one hn hy (h.2.2.2 y hy).2.1
    nlinarith only [hb,norm_nonneg (L (T y))]
  have hR : ‖L (rotateTensor g T x)‖ ≤ 1 := by
    have he : ‖L (rotateTensor g T x)‖^2 = ‖L (T y)‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using rotateTensor_inner g T T x hS
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp
      (he.trans_le (by simpa using pow_le_pow_left₀ (norm_nonneg _) hRy 2))
  have hI := (real_inner_le_norm (L (T x)) (L (rotateTensor g T x))).trans
    (mul_le_mul hB hR (norm_nonneg _) zero_le_one)
  change 0 ≤ 1-⟪L (T x),L (rotateTensor g T x)⟫_ℝ
  simpa only [one_mul] using sub_nonneg.mpr hI

theorem round_rotationTangentAngle_nonneg (hn : 0 < n) (h : SmoothPair ρ A)
    (a : sphere (0 : Amb n) 1 × RoundRotationGroup n) :
    0 ≤ RoundNormal.rotationTangentAngle n hn A a := by
  rcases a with ⟨x,g⟩
  exact (actual_stress_center_pair_angle hn h x g) ▸ tangentLoss_nonneg hn h (norm_radial x) g

set_option maxHeartbeats 500000 in
/-- Absolute domination of the true signed angular quadratic by one
nonnegative angular weight on the same joint rotation law. -/
theorem actual_angular_abs_le_positive (hn : 0 < n) (h : SmoothPair ρ A)
    {F V : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hDom : ∀ x, ‖x‖ = Real.sqrt n → |F x| ≤ C*V x) :
    |chargeAngularAt hn (Real.toNNReal t) ρ A F| ≤ C^2*chargeAngularAt hn (Real.toNNReal t) ρ A V := by
  let S := sphere (0 : Amb n) 1
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let ν := RoundNormal.pairMeasure L ρ (Real.sqrt n) t
  let R := fun p : S × RoundRotationGroup n => L.roundRotation p.2 p.1
  let a := RoundNormal.rotationTangentAngle n hn A
  let j := fun (W : Amb n → ℝ) (p : S × RoundRotationGroup n) => W (radial n p.1)*W (radial n (R p))*a p
  rw [charge_pair hn h ht hF,charge_pair hn h ht hV]
  change |∫ p,j F p ∂ν| ≤ C^2*(∫ p,j V p ∂ν)
  rw [← integral_const_mul]
  have hVj : Integrable (j V) ν := by
    let m := fun p : S × RoundRotationGroup n => tangentLoss A (radial n p.1) p.2
    let Φ := fun p : S × RoundRotationGroup n => (radial n p.1,p.2)
    have hΦ : Continuous Φ := ((continuous_radial n).comp continuous_fst).prodMk continuous_snd
    have hM : Continuous m := by
      change Continuous (Function.uncurry (tangentLoss A) ∘ Φ)
      exact (continuous_loss h).comp hΦ
    have hEq : m = a := funext fun p => actual_stress_center_pair_angle hn h p.1 p.2
    rw [hEq] at hM
    have hR : Continuous R := by
      apply continuous_induced_rng.mpr
      change Continuous (fun p : S × RoundRotationGroup n => (p.2 : End n) p.1.val)
      exact (continuous_subtypeVal.comp continuous_snd).clm_apply (continuous_subtypeVal.comp continuous_fst)
    have hj : Continuous (j V) := ((hV.continuous.comp ((continuous_radial n).comp continuous_fst)).mul
      (hV.continuous.comp ((continuous_radial n).comp hR))).mul hM
    have : IsProbabilityMeasure μ := L.probability t ht
    let ρ₀ : S → ℝ := ρ ∘ radial n
    have hρ₀ : Continuous ρ₀ := h.1.continuous.comp (continuous_radial n)
    unfold ν RoundNormal.pairMeasure weightedRotationMeasure
    let vol := Rotation.sphericalProbability (Amb n)
    have hψ : Measurable (fun p : S × RoundRotationGroup n =>
        ENNReal.ofReal (ρ₀ p.1 * ρ₀ (R p))) :=
      (((hρ₀.comp continuous_fst).mul (hρ₀.comp hR)).measurable).ennreal_ofReal
    have hν : Integrable (fun p => (ρ₀ p.1*ρ₀ (R p))*j V p) (vol.prod μ) :=
      (((hρ₀.comp continuous_fst).mul (hρ₀.comp hR)).mul hj).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    apply (integrable_withDensity_iff_integrable_smul₀' hψ.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    apply hν.congr
    exact ae_of_all _ fun p => by
      change ρ₀ p.1*ρ₀ (R p)*j V p = (ENNReal.ofReal (ρ₀ p.1*ρ₀ (R p))).toReal • j V p
      have hp (x : S) : 0 ≤ ρ₀ x := (h.2.2.2 _ (norm_radial x)).1.le
      rw [ENNReal.toReal_ofReal (mul_nonneg (hp p.1) (hp (R p))),smul_eq_mul]
  have hP (p : S × RoundRotationGroup n) : |j F p| ≤ C^2*j V p := by
    have ha := round_rotationTangentAngle_nonneg hn h p
    have h1 := hDom _ (norm_radial p.1)
    have h2 := hDom _ (norm_radial (R p))
    have h3 := hVpos _ (norm_radial p.1)
    change |F (radial n p.1) * F (radial n (R p)) * a p| ≤ C^2*(V (radial n p.1)*V (radial n (R p))*a p)
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC h3)) ha).trans_eq (by ring)
  exact (abs_integral_le_integral_abs (μ := ν) (f := j F)).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hVj.const_mul _) (ae_of_all _ hP))

end YauGap.Recovery
