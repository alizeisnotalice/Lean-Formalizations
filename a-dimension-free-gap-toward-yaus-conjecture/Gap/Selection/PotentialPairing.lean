module

public import Gap.Selection.UniformPotentialBounds
public import Gap.Selection.AmplitudeAverage
public import Gap.Endpoint.ProjectionPairing
public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Selection.FirstVariationError

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Pointwise conversion from the quadratic stress energy to the squared
norm of the applied stress. It has constant one in every dimension. -/
theorem potential_stress_apply_sq_le {x : Amb n} {T : End n} (h : Admissible x T)
    (u : Amb n) : ‖T u‖^2 ≤ ⟪T u,u⟫_ℝ := by
  have he := h.2.2.1 (u-T u)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.2.1 (T u) u,
    real_inner_self_eq_norm_sq] at he
  nlinarith only [he,h.2.2.2.1 (T u)]

theorem potential_stress_grad_bound (hn : 0 < n) (hPair : SmoothPair ρ A)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, ‖A x (gradS f x)‖^2 ∂weighted ρ) ≤ energy (weighted ρ) A f := by
  have hA := hPair.2.2.1
  have hh := hA.integrable ((hPair.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).norm.pow 2)
  apply integral_mono_ae hh (hA.energy_integrable hf)
  filter_upwards [hA.2.1] with x hx
  have hAx := (hPair.2.2.2 x hx).2.1
  have he := DFunLike.congr_fun (comp_proj_of_annihilates hAx.1) (gradient f x)
  change ‖A x (gradS f x)‖^2 ≤ _
  rw [show A x (gradS f x) = A x (gradient f x) from he]
  exact potential_stress_apply_sq_le hAx _

theorem integral_inner_abs_le_norm_factors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure (Amb n)} {f g : Amb n → V} (hf : Integrable (fun x => ‖f x‖^2) μ)
    (hg : Integrable (fun x => ‖g x‖^2) μ) :
    |∫ x, ⟪f x,g x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have he := integral_sqrt_mul_sqrt μ hf hg (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => sq_nonneg _)
  have hI := he.1
  simp only [Real.sqrt_sq (norm_nonneg _)] at hI
  have hB := he.2
  simp only [Real.sqrt_sq (norm_nonneg _)] at hB
  refine (norm_integral_le_integral_norm (fun x => ⟪f x,g x⟫_ℝ)).trans ?_
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI
    (ae_of_all _ fun x => abs_real_inner_le_norm _ _)).trans hB

theorem potential_charge_of_chain (hPair : SmoothPair ρ A)
    {s : ℝ} {a b : Amb n → ℝ}
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : ρ x*b x = -s*lapS a x := by
  have h := (div_eq_iff (hPair.2.2.2 x hx).1.ne').mp (hab x hx)
  unfold Xop at *
  change -(s * lapS a x) = b x * ρ x at h
  linarith only [h]

/-- The difference of the two pairings in (4.5) as one corrected
divergence and one genuine stress-gradient difference. -/
theorem potential_vector_pair_exact (hn : 0 < n) (hPair : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {a b : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    let v := fun x => Real.sqrt s * a x
    let Z := fun x => (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
    (∫ x, a x*⟪A x (gradS a x),Y x⟫_ℝ ∂weighted ρ) -
      (∫ x, v x*⟪gradS v x,Y x⟫_ℝ ∂round n) =
      (∫ x, ⟪Geometry.tensorCoordinates (Z x),
        Geometry.tensorCoordinates (covD (fun y => v y • Y y) x)⟫_ℝ ∂round n) +
      (∫ x, a x*⟪A x (gradS (a-b) x),Y x⟫_ℝ ∂weighted ρ) := by
  let τ := weighted ρ
  let v := fun x => Real.sqrt s * a x
  let Z := fun x => (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
  let Z₀ := correctedTensor ρ A s a b
  let W := fun y => v y • Y y
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul ha
  have hW : ContDiff ℝ ∞ W := hv.smul hY
  have hA := hPair.2.2.1
  have hT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪W x,x⟫_ℝ = 0 := by
    change ⟪v x • Y x,x⟫_ℝ = 0
    rw [real_inner_smul_left,hTan x hx,mul_zero]
  have hPairing := first_projection_weak_pairing hn hPair ha hb
    (M := Real.sqrt s) (fun x hx => potential_charge_of_chain hPair hab hx) hv hY hTan
  dsimp only at hPairing
  have hvG : gradS v = Real.sqrt s • gradS a := gradS_smul _ ha
  have hi : (∫ x, ρ x * ⟪A x (gradS ((Real.sqrt s)⁻¹ • b) x), W x⟫_ℝ ∂round n) =
      ∫ x, a x*⟪A x (gradS b x),Y x⟫_ℝ ∂τ := by
    rw [weighted_integral_eq_mul hPair, gradS_smul _ hb]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ρ x * ⟪A x ((Real.sqrt s)⁻¹ • gradS b x),v x • Y x⟫_ℝ =
        ρ x * (a x * ⟪A x (gradS b x),Y x⟫_ℝ)
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      unfold v
      field_simp [(Real.sqrt_pos.mpr hs).ne']
  have hj : (∫ x, v x*⟪gradS v x,Y x⟫_ℝ ∂round n) =
      Real.sqrt s * (∫ x, ⟪gradS a x,W x⟫_ℝ ∂round n) := by
    rw [← integral_const_mul,hvG]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change v x * ⟪Real.sqrt s • gradS a x,Y x⟫_ℝ =
        Real.sqrt s * ⟪gradS a x,v x • Y x⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_right]
      ring
  have hk : (∫ x, ⟪Geometry.tensorCoordinates (Z x),Geometry.tensorCoordinates (covD W x)⟫_ℝ ∂round n) =
      (Real.sqrt s)⁻¹ * (∫ x,
        ⟪Geometry.tensorCoordinates (Z₀ x),Geometry.tensorCoordinates (covD W x)⟫_ℝ ∂round n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change ⟪Geometry.tensorCoordinates ((Real.sqrt s)⁻¹ • Z₀ x),_⟫_ℝ = _
      rw [map_smul,real_inner_smul_left])
  have hB : (∫ x, a x*⟪A x (gradS b x),Y x⟫_ℝ ∂τ) =
      (∫ x, ⟪Geometry.tensorCoordinates (Z x),Geometry.tensorCoordinates (covD W x)⟫_ℝ ∂round n) +
        (∫ x, v x*⟪gradS v x,Y x⟫_ℝ ∂round n) := by
    rw [← hi,hj,hk,hPairing]
    have hS : (Real.sqrt s)⁻¹ * s = Real.sqrt s := by
      apply (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hs).ne').mpr
      nlinarith only [Real.sq_sqrt hs.le]
    rw [mul_add,← mul_assoc,hS]
  have hMinus :
      (∫ x, a x*⟪A x (gradS (a-b) x),Y x⟫_ℝ ∂τ) =
        (∫ x, a x*⟪A x (gradS a x),Y x⟫_ℝ ∂τ) -
        (∫ x, a x*⟪A x (gradS b x),Y x⟫_ℝ ∂τ) := by
    have hAi : Integrable (fun x => a x*⟪A x (gradS a x),Y x⟫_ℝ) τ :=
      hA.integrable (ha.continuous.mul
        ((hPair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).inner hY.continuous))
    have hBi : Integrable (fun x => a x*⟪A x (gradS b x),Y x⟫_ℝ) τ :=
      hA.integrable (ha.continuous.mul
        ((hPair.2.1.continuous.clm_apply (contDiff_gradS hb).continuous).inner hY.continuous))
    rw [← integral_sub hAi hBi]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hGrad : gradS (a-b) x = gradS a x-gradS b x := by
        unfold gradS
        rw [← map_sub]
        congr 1
        apply ext_inner_right ℝ
        intro u
        rw [inner_sub_left,inner_gradient_left,inner_gradient_left,inner_gradient_left,
          fderiv_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
        rfl
      change a x * ⟪A x (gradS (a-b) x), Y x⟫_ℝ = _
      rw [hGrad]
      rw [map_sub,inner_sub_left,mul_sub]
  change (∫ x, a x*⟪A x (gradS a x),Y x⟫_ℝ ∂τ) -
      (∫ x, v x*⟪gradS v x,Y x⟫_ℝ ∂round n) = _ + _
  rw [hMinus,hB]
  ring

theorem potential_vector_pair_bound (hn : 0 < n) (hPair : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {a b : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hYB : ∀ x, ‖x‖ = Real.sqrt n → ‖Y x‖ ≤ M ∧ hsSq (covD Y x) ≤ M^2) :
    let v := fun x => Real.sqrt s * a x
    let Z := fun x => (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
    |(∫ x, a x*⟪A x (gradS a x),Y x⟫_ℝ ∂weighted ρ) -
      (∫ x, v x*⟪gradS v x,Y x⟫_ℝ ∂round n)| ≤
      Real.sqrt (∫ x, hsSq (Z x) ∂round n) *
        Real.sqrt (2*M^2*cutoffEnergy v) +
      Real.sqrt (energy (weighted ρ) A (a-b)) * Real.sqrt (M^2*massSq (weighted ρ) a) := by
  let τ := weighted ρ
  let v := fun x => Real.sqrt s * a x
  let Z := fun x => (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
  let W := fun x => v x • Y x
  let R := fun x => a x • Y x
  let G := fun x => A x (gradS (a-b) x)
  have hA := hPair.2.2.1
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul ha
  have hW : ContDiff ℝ ∞ W := hv.smul hY
  have hZ : ContDiff ℝ ∞ Z := ((contDiff_covD (contDiff_gradS ha)).const_smul s |>.add
    ((hPair.1.mul hb).smul (contDiff_proj.sub hPair.2.1))).const_smul _
  have hR : ContDiff ℝ ∞ R := ha.smul hY
  have hG : ContDiff ℝ ∞ G := hPair.2.1.clm_apply (contDiff_gradS (ha.sub hb))
  have hT : Continuous (Geometry.tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hZ2 := (Smoothing.round_param n).integrable (hT.comp hZ.continuous |>.norm.pow 2)
  have hW2 := (Smoothing.round_param n).integrable
    (hT.comp (contDiff_covD hW).continuous |>.norm.pow 2)
  have hR2 := hA.integrable (hR.continuous.norm.pow 2)
  have hG2 := hA.integrable (hG.continuous.norm.pow 2)
  have hC1 := integral_inner_abs_le_norm_factors hZ2 hW2
  have hC2 := integral_inner_abs_le_norm_factors hG2 hR2
  have hWSq : (∫ x, hsSq (covD W x) ∂round n) ≤ 2*M^2*cutoffEnergy v := by
    unfold cutoffEnergy
    have hVm : Integrable (fun x => v x^2) (round n) :=
      (Smoothing.round_param n).integrable (hv.continuous.pow 2)
    have hVg : Integrable (fun x => ‖gradS v x‖^2) (round n) :=
      (Smoothing.round_param n).integrable ((contDiff_gradS hv).continuous.norm.pow 2)
    rw [← integral_add hVm hVg, ← integral_const_mul]
    apply integral_mono_ae hW2
      (((Smoothing.round_param n).integrable (hv.continuous.pow 2 |>.add
        ((contDiff_gradS hv).continuous.norm.pow 2))).const_mul _)
    filter_upwards [round_support n] with x hx
    have q := round_covariant_derivative_multiplier_bound hv hY (hTan x hx)
    refine q.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hYB x hx).1 2)
      (sq_nonneg ‖gradS v x‖)
    have h₂ := mul_le_mul_of_nonneg_left (hYB x hx).2 (sq_nonneg (v x))
    change 2*(‖gradS v x‖^2*‖Y x‖^2+v x^2*hsSq (covD Y x)) ≤
      2*M^2*(v x^2+‖gradS v x‖^2)
    nlinarith only [h₁,h₂]
  have hRSq : (∫ x, ‖R x‖^2 ∂τ) ≤ M^2*massSq τ a := by
    unfold massSq
    rw [← integral_const_mul]
    apply integral_mono_ae hR2 ((hA.integrable (ha.continuous.pow 2)).const_mul _)
    filter_upwards [hA.2.1] with x hx
    change ‖a x • Y x‖^2 ≤ M^2*a x^2
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm (M^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hYB x hx).1 2) (sq_nonneg _)
  have hGSq : (∫ x, ‖G x‖^2 ∂τ) ≤ energy τ A (a-b) :=
    potential_stress_grad_bound hn hPair (ha.sub hb)
  have hEx := potential_vector_pair_exact hn hPair hs ha hb hab hY hTan
  dsimp only at hEx
  dsimp only
  rw [hEx]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact hC1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWSq) (Real.sqrt_nonneg _))
  · have hEq : (∫ x, a x*⟪A x (gradS (a-b) x),Y x⟫_ℝ ∂τ) =
        ∫ x, ⟪G x,R x⟫_ℝ ∂τ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change a x*⟪G x,Y x⟫_ℝ = ⟪G x,a x • Y x⟫_ℝ
        rw [real_inner_smul_right]
    rw [hEq]
    exact hC2.trans (mul_le_mul (Real.sqrt_le_sqrt hGSq) (Real.sqrt_le_sqrt hRSq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The physical weak vector-field comparison (4.5) for arbitrary
uniformly bounded smooth tangent tests along the selected common tests. -/
theorem commonPotential_vector_pair_tendsto (I : ℕ → Input) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (r : CommonTestResponses I C) {Y : ∀ i, Amb (I i).dim → Amb (I i).dim}
    (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hTan : ∀ i x, ‖x‖ = Real.sqrt (I i).dim → ⟪Y i x,x⟫_ℝ = 0)
    (hYB : ∀ i x, ‖x‖ = Real.sqrt (I i).dim → ‖Y i x‖ ≤ M ∧ hsSq (covD (Y i) x) ≤ M^2) :
    let v : ∀ i, Amb (I i).dim → ℝ := fun i x => Real.sqrt (r.s i) * r.a i x
    Tendsto (fun i =>
      (∫ x, r.a i x*⟪(I i).A x (gradS (r.a i) x),Y i x⟫_ℝ ∂weighted (I i).ρ) -
      (∫ x, v i x*⟪gradS (v i) x,Y i x⟫_ℝ ∂round (I i).dim)) atTop (𝓝 0) := by
  let v : ∀ i, Amb (I i).dim → ℝ := fun i x => Real.sqrt (r.s i)*r.a i x
  let Z i (x : Amb (I i).dim) := (Real.sqrt (r.s i))⁻¹ •
    correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x
  let τ i := weighted (I i).ρ
  let W i := ∫ x, hsSq (Z i x) ∂round (I i).dim
  let E i := energy (τ i) (I i).A (r.a i-r.b i)
  obtain ⟨K,hK,hK'⟩ := commonPotential_uniform_bounds C hC
  have hV (i : ℕ) : cutoffEnergy (v i) ≤ K := (hK' I r i).2
  have hN (i : ℕ) : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
      (fun i => (I i).pair.2.2.1.energy_nonneg _) (fun i => le_add_of_nonneg_left
        (integral_nonneg fun _ => sq_nonneg _))
  have hW (i : ℕ) : 0 ≤ W i := integral_nonneg fun _ => sq_nonneg _
  have hZraw := (selected_response_corrected_tendsto I r).2.1
  have hW' : Tendsto W atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZraw hW ?_
    intro i
    unfold W Z
    simp_rw [hsSq_smul]
    rw [integral_const_mul, inv_pow, Real.sq_sqrt (r.scale_pos i).le,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (normalDefect_nonneg (hN i) (I i).pair (r.b i))) (r.scale_pos i).le
  let B i := Real.sqrt (W i)*Real.sqrt (2*M^2*K) + Real.sqrt (E i)*M
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Real.sqrt_zero, zero_mul, add_zero] using
      (hW'.sqrt.mul_const (Real.sqrt (2*M^2*K))).add (hE.sqrt.mul_const M)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hB.eventually_lt_const hε] with i hi
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hi
  have h := potential_vector_pair_bound (hN i) (I i).pair (r.scale_pos i)
    (r.smooth i).2.1 (r.smooth i).2.2.1 (fun x hx => (r.chain i x hx).2.1)
    (hY i) (hTan i) hM (hYB i)
  dsimp only at h
  apply h.trans
  rw [r.unit_mass i,mul_one,Real.sqrt_sq hM]
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hV i)
    (by positivity))) (Real.sqrt_nonneg _)

end YauGap.Selection
