module

public import Gap.Selection.PotentialScalarPairing

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem potentialEnergy_product_bound (hPair : SmoothPair ρ A)
    {a φ : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x, ‖x‖ = Real.sqrt n → |φ x| ≤ M ∧ ‖gradS φ x‖ ≤ M) :
    energy (weighted ρ) A (a*φ) ≤
      2*M^2*(energy (weighted ρ) A a + massSq (weighted ρ) a) := by
  let τ := weighted ρ
  let e := potentialEnergyDensity A
  have hA := hPair.2.2.1
  have hI : Integrable (e a) τ := hA.integrable (potentialEnergyDensity_continuous hPair ha)
  have hJ : Integrable (fun x => a x^2) τ := hA.integrable (ha.continuous.pow 2)
  rw [← potentialEnergyDensity_integral hPair (a*φ),← potentialEnergyDensity_integral hPair a]
  unfold massSq
  rw [← integral_add hI hJ,← integral_const_mul]
  apply integral_mono_ae (hA.integrable (potentialEnergyDensity_continuous hPair (ha.mul hφ)))
    ((hI.add hJ).const_mul _)
  filter_upwards [hA.2.1] with x hx
  have hT := (hPair.2.2.2 x hx).2.1
  let T := A x
  let p := a x • gradS φ x
  let q := φ x • gradS a x
  have hSum : ⟪T (p+q),p+q⟫_ℝ ≤ 2*(⟪T p,p⟫_ℝ+⟪T q,q⟫_ℝ) := by
    have h := hT.2.2.1 (p-q)
    change 0 ≤ ⟪T (p-q),p-q⟫_ℝ at h
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at h
    rw [map_add,inner_add_left,inner_add_right,inner_add_right]
    linarith only [h]
  have hP : ⟪T p,p⟫_ℝ ≤ a x^2*M^2 := by
    have hN := mul_le_mul_of_nonneg_left
      ((hT.2.2.2.1 (gradS φ x)).trans (pow_le_pow_left₀ (norm_nonneg _) (hB x hx).2 2))
      (sq_nonneg (a x))
    unfold p
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    nlinarith only [hN]
  have hQ : ⟪T q,q⟫_ℝ ≤ M^2*e a x := by
    have hE : 0 ≤ e a x := hT.2.2.1 (gradS a x)
    have hφ₂ : φ x^2 ≤ M^2 := by
      rw [← sq_abs (φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx).1 2
    have hN := mul_le_mul_of_nonneg_right hφ₂ hE
    unfold q
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    change φ x * (φ x * e a x) ≤ _
    nlinarith only [hN]
  change e (a*φ) x ≤ 2*M^2*(e a x+a x^2)
  unfold e potentialEnergyDensity
  rw [round_gradient_product ha hφ]
  change ⟪T (p+q),p+q⟫_ℝ ≤ _
  exact hSum.trans (by change _ ≤ 2*M^2*(e a x+a x^2); nlinarith only [hP,hQ])

theorem commonPotential_energy_tendsto (I : ℕ → Input) {C : ℝ} (r : CommonTestResponses I C) :
    Tendsto (fun i => energy (weighted (I i).ρ) (I i).A (r.a i)) atTop (𝓝 (1/2)) ∧
      Tendsto (fun i => energy (weighted (I i).ρ) (I i).A (r.b i)) atTop (𝓝 (1/2)) := by
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  have haEnergy : Tendsto (fun i => energy (τ i) (I i).A (a i)) atTop (𝓝 (1/2)) := by
    have hDef := (selected_response_defects_tendsto I r).2.1
    have hEq (i : ℕ) : defectFormValue (τ i) (I i).A (a i) = energy (τ i) (I i).A (a i)-1/2 := by
      unfold defectFormValue
      rw [show variance (τ i) (a i) = massSq (τ i) (a i) by
        unfold variance massSq
        rw [(r.centered i).2.1]
        simp only [sub_zero],r.unit_mass i,mul_one]
    change Tendsto (fun i => defectFormValue (τ i) (I i).A (a i)) atTop (𝓝 0) at hDef
    simp_rw [hEq] at hDef
    convert hDef.add_const (1/2) using 1
    · funext i; ring
    · simp
  have hbMass : Tendsto (fun i => massSq (τ i) (b i)) atTop (𝓝 1) := by
    have hMass := (show Tendsto (fun i => massSq (τ i) (a i-b i)) atTop (𝓝 0) from
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
        (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => le_add_of_nonneg_right
        ((I i).pair.2.2.1.energy_nonneg _)))
    have hDist : ∀ i, |Real.sqrt (massSq (τ i) (b i))-1| ≤ Real.sqrt (massSq (τ i) (a i-b i)) := by
      intro i
      let : IsProbabilityMeasure (τ i) := (I i).pair.2.2.1.1
      let A₀ := (YauGap.Moving.memLp_roundSupport (I i).pair.2.2.1.2.1
        (r.smooth i).2.1.continuous).toLp (a i)
      let B₀ := (YauGap.Moving.memLp_roundSupport (I i).pair.2.2.1.2.1
        (r.smooth i).2.2.1.continuous).toLp (b i)
      have hAa : A₀ =ᵐ[τ i] a i := MemLp.coeFn_toLp _
      have hBb : B₀ =ᵐ[τ i] b i := MemLp.coeFn_toLp _
      have hCC : A₀-B₀ =ᵐ[τ i] a i-b i := by
        filter_upwards [Lp.coeFn_sub A₀ B₀,hAa,hBb] with x hx hax hbx
        rw [hx,Pi.sub_apply,Pi.sub_apply,hax,hbx]
      have hSq (z : Lp ℝ 2 (τ i)) (f : Amb (I i).dim → ℝ) (h : z =ᵐ[τ i] f) :
          Real.sqrt (massSq (τ i) f) = ‖z‖ := by
        rw [show massSq (τ i) f = ‖z‖^2 by
          rw [real_Lp_normSq]
          exact integral_congr_ae (h.mono fun x hx => (congrArg (fun y : ℝ => y^2) hx).symm),
          Real.sqrt_sq (norm_nonneg _)]
      have hAnorm : ‖A₀‖ = 1 := by rw [← hSq A₀ _ hAa, r.unit_mass i,Real.sqrt_one]
      rw [hSq B₀ _ hBb, hSq (A₀-B₀) _ hCC,← hAnorm]
      rw [← norm_sub_rev]
      exact abs_norm_sub_norm_le B₀ A₀
    have hB : Tendsto (fun i => Real.sqrt (massSq (τ i) (b i))) atTop (𝓝 1) := by
      have hM := hMass.sqrt
      rw [Real.sqrt_zero] at hM
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hM.eventually_lt_const hε] with i hi
      rw [Real.dist_eq]
      exact (hDist i).trans_lt hi
    have hSq := hB.pow 2
    have hEq (i : ℕ) : Real.sqrt (massSq (τ i) (b i))^2 = massSq (τ i) (b i) :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    simpa only [hEq,one_pow] using hSq
  have hDef := (selected_response_defects_tendsto I r).2.2.1
  have hE (i : ℕ) : energy (τ i) (I i).A (b i) =
      defectFormValue (τ i) (I i).A (b i)+(1/2)*massSq (τ i) (b i) := by
    unfold defectFormValue variance massSq
    rw [(r.centered i).2.2.1]
    simp only [sub_zero]
    ring
  refine ⟨haEnergy,?_⟩
  change Tendsto (fun i => energy (τ i) (I i).A (b i)) atTop (𝓝 (1/2))
  change Tendsto (fun i => defectFormValue (τ i) (I i).A (b i)) atTop (𝓝 0) at hDef
  simp_rw [hE]
  simpa only [mul_one,zero_add] using hDef.add (hbMass.const_mul (1/2))

theorem potential_uniform_bound_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto f atTop (𝓝 l)) : ∃ B ≥ 0, ∀ i, f i ≤ B := by
  obtain ⟨b,hb⟩ := (Metric.isBounded_range_of_tendsto f h).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun i => (hb (Set.mem_range_self i)).trans (le_max_right _ _)⟩

theorem commonPotential_mass_difference_tendsto (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    Tendsto (fun i => massSq (weighted (I i).ρ) (r.a i-r.b i)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i => le_add_of_nonneg_right ((I i).pair.2.2.1.energy_nonneg _))

theorem potential_scalar_mass_error_le (hPair : SmoothPair ρ A)
    {a b φ : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x, ‖x‖ = Real.sqrt n → |φ x| ≤ M)
    (hMass : massSq (weighted ρ) a = 1) :
    |∫ x, φ x*a x*(a x-b x) ∂weighted ρ| ≤ M*Real.sqrt (massSq (weighted ρ) (a-b)) := by
  let τ := weighted ρ
  let f := fun x => φ x*a x
  let g := fun x => a x-b x
  have hI : Integrable (fun x => ‖f x‖^2) τ :=
    hPair.2.2.1.integrable ((hφ.continuous.mul ha.continuous).norm.pow 2)
  have hJ : Integrable (fun x => ‖g x‖^2) τ :=
    hPair.2.2.1.integrable ((ha.continuous.sub hb.continuous).norm.pow 2)
  have h := integral_inner_abs_le_norm_factors hI hJ
  have hS : (∫ x, ‖f x‖^2 ∂τ) ≤ M^2 := by
    rw [← mul_one (M^2),← hMass, massSq,← integral_const_mul]
    apply integral_mono_ae hI ((hPair.2.2.1.integrable (ha.continuous.pow 2)).const_mul _)
    filter_upwards [hPair.2.2.1.2.1] with x hx
    change ‖φ x*a x‖^2 ≤ M^2*a x^2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,← sq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2) (sq_nonneg _)
  have hLeft : (∫ x, ⟪f x,g x⟫_ℝ ∂τ) = ∫ x, φ x*a x*(a x-b x) ∂τ := by
    exact integral_congr_ae (ae_of_all _ fun x => by
      change ⟪f x,g x⟫_ℝ = f x*g x
      simp [RCLike.inner_apply,mul_comm])
  have hG : (∫ x, ‖g x‖^2 ∂τ) = massSq τ (a-b) := by
    exact integral_congr_ae (ae_of_all _ fun x => by change ‖g x‖^2 = (g x)^2; rw [Real.norm_eq_abs,sq_abs])
  rw [hLeft,hG] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hS).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _))

/-- The scalar distributional comparison (4.4) for the selected common
tests, with genuinely uniform first and second derivative bounds. -/
theorem commonPotential_scalar_pair_tendsto (I : ℕ → Input) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (r : CommonTestResponses I C) {φ : ∀ i, Amb (I i).dim → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hB : ∀ i x, ‖x‖ = Real.sqrt (I i).dim →
      |φ i x| ≤ M ∧ ‖gradS (φ i) x‖ ≤ M ∧ hsSq (hessS (φ i) x) ≤ M^2) :
    let v i := Real.sqrt (r.s i) • r.a i
    Tendsto (fun i =>
      (∫ x, φ i x*potentialEnergyDensity (I i).A (r.a i) x ∂weighted (I i).ρ) -
      (∫ x, φ i x*‖gradS (v i) x‖^2 ∂round (I i).dim) +
      (1/2)*(∫ x, φ i x*(r.a i x)^2 ∂weighted (I i).ρ)) atTop (𝓝 0) := by
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  let v i (x : Amb (I i).dim) := Real.sqrt (r.s i) * a i x
  let d i := defectFormValue (τ i) (I i).A (a i)
  let f i := a i * φ i
  let B i := mixedEnergy (τ i) (I i).A (a i) (f i) - stressCovariance (τ i) (a i) (f i)/2
  let R i := ∫ x, φ i x*a i x*(a i x-b i x) ∂τ i
  have hD (i : ℕ) : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  have ha (i : ℕ) := (r.smooth i).2.1
  have hb (i : ℕ) := (r.smooth i).2.2.1
  have hf (i : ℕ) := (ha i).mul (hφ i)
  have hdef := (selected_response_defects_tendsto I r).2.1
  obtain ⟨K,hK,hK'⟩ := potential_uniform_bound_of_tendsto (commonPotential_energy_tendsto I r).1
  have hProd (i : ℕ) : defectFormValue (τ i) (I i).A (f i) ≤ 2*M^2*(K+1) := by
    have hE := potentialEnergy_product_bound (I i).pair (ha i) (hφ i) hM
      (fun x hx => ⟨(hB i x hx).1,(hB i x hx).2.1⟩)
    have hE₀ : 0 ≤ (1/2)*variance (τ i) (f i) := by
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    unfold defectFormValue
    refine (sub_le_self _ hE₀).trans (hE.trans ?_)
    rw [r.unit_mass i]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hK' i) _) (by positivity)
  have hBnd (i : ℕ) : |B i| ≤ Real.sqrt (d i*(2*M^2*(K+1))) := by
    have hD₀ : 0 ≤ d i := sub_nonneg.mpr (by
      have h := regularHalfBound (I i).dim (I i).dim_ge (I i).ρ (I i).A (I i).pair (a i) (ha i)
      simpa only [add_zero] using h)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((smooth_half_defect_sq_le (hD i) (I i).pair (ha i) (hf i)).trans
      (mul_le_mul_of_nonneg_left (hProd i) hD₀))
  have hBLim : Tendsto B atTop (𝓝 0) := by
    have hLim : Tendsto (fun i => Real.sqrt (d i*(2*M^2*(K+1)))) atTop (𝓝 0) := by
      have h : Tendsto d atTop (𝓝 0) := hdef
      simpa only [zero_mul,Real.sqrt_zero] using (h.mul_const (2*M^2*(K+1))).sqrt
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hLim.eventually_lt_const hε] with i hi
    rw [Real.dist_eq,sub_zero]
    exact (hBnd i).trans_lt hi
  have hRLim : Tendsto R atTop (𝓝 0) := by
    have hLim : Tendsto (fun i => M*Real.sqrt (massSq (τ i) (a i-b i))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero] using ((commonPotential_mass_difference_tendsto I r).sqrt.const_mul M)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hLim.eventually_lt_const hε] with i hi
    rw [Real.dist_eq,sub_zero]
    exact (potential_scalar_mass_error_le (I i).pair (ha i) (hb i) (hφ i) hM
      (fun x hx => (hB i x hx).1) (r.unit_mass i)).trans_lt hi
  have hV := commonPotential_vector_pair_tendsto I hC hM r (fun i => contDiff_gradS (hφ i))
    (fun i x hx => proj_tangent (hD i) hx _) (fun i x hx => (hB i x hx).2)
  change Tendsto (fun i =>
      (∫ x, a i x*⟪(I i).A x (gradS (a i) x),gradS (φ i) x⟫_ℝ ∂τ i) -
      (∫ x, v i x*⟪gradS (v i) x,gradS (φ i) x⟫_ℝ ∂round (I i).dim)) atTop (𝓝 0) at hV
  have hMain := (hBLim.sub hV).add hRLim
  have hEq (i : ℕ) :
      (∫ x, φ i x*potentialEnergyDensity (I i).A (a i) x ∂τ i) -
      (∫ x, φ i x*‖gradS (v i) x‖^2 ∂round (I i).dim) +
      (1/2)*(∫ x, φ i x*(a i x)^2 ∂τ i) =
      B i - ((∫ x, a i x*⟪(I i).A x (gradS (a i) x),gradS (φ i) x⟫_ℝ ∂τ i) -
        (∫ x, v i x*⟪gradS (v i) x,gradS (φ i) x⟫_ℝ ∂round (I i).dim)) + R i :=
    potential_scalar_pair_exact (hD i) (I i).pair (r.scale_pos i) (ha i) (hb i)
      (hφ i) (r.centered i).2.1 (fun x hx => (r.chain i x hx).2.1)
  apply Tendsto.congr' (Eventually.of_forall fun i => (hEq i).symm)
  simpa only [sub_zero,add_zero] using hMain

end YauGap.Selection
