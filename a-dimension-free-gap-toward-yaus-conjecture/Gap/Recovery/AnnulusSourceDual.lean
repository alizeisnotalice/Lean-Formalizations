module

public import Gap.Recovery.AnnulusDivergenceSmoothing
public import Gap.Recovery.PerturbationVectorEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ}

theorem weighted_current_abs_sq (hn : 0 < n) {ρ e : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (he : ContDiff ℝ ∞ e)
    {Y : Amb n → Amb n} (hY : Continuous Y) :
    (roundVectorPair n (chargeCurrent ρ A (fun x => e x^2)) Y)^2 ≤
      4*energy (weighted ρ) A e*(∫ x,e x^2*‖Y x‖^2 ∂weighted ρ) := by
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let N := fun x => ⟪A x (gradS e x),gradS e x⟫_ℝ
  let B := fun x => A x (gradS e x)
  let F := fun x => Real.sqrt (N x)
  let G := fun x => |e x| *‖Y x‖
  have hB : Continuous B := h.2.1.continuous.clm_apply (contDiff_gradS he).continuous
  have hN : Continuous N := hB.inner (contDiff_gradS he).continuous
  have hF : MemLp F 2 τ := memLp_roundSupport h.2.2.1.2.1 (Real.continuous_sqrt.comp hN)
  have hG : MemLp G 2 τ := memLp_roundSupport h.2.2.1.2.1 (he.continuous.abs.mul hY.norm)
  have hN₀ : ∀ᵐ x ∂τ, 0 ≤ N x := h.2.2.1.2.2.2.1.mono fun x hx => hx.2.2.1 _
  have hPoint : ∀ᵐ x ∂τ,
      |2*e x*⟪B x,Y x⟫_ℝ| ≤ 2*(|F x| *|G x|) := by
    filter_upwards [hN₀,h.2.2.1.2.2.2.1] with x hNx hAx
    have hSq : ‖B x‖^2 ≤ N x := actual_stress_image_normSq_le hAx
    have hSqrt : ‖B x‖ ≤ F x := le_of_sq_le_sq
      (by rwa [Real.sq_sqrt hNx]) (Real.sqrt_nonneg _)
    have hA := (abs_real_inner_le_norm (B x) (Y x)).trans
      (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg _))
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ F x),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _) : 0 ≤ G x)]
    have hT := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (e x)))
    exact hT.trans_eq (by ring)
  have hRep : roundVectorPair n (chargeCurrent ρ A (fun x => e x^2)) Y =
      ∫ x, 2*e x*⟪B x,Y x⟫_ℝ ∂τ := by
    unfold roundVectorPair
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    have hG₂ : gradS (fun x => e x^2) x = (2*e x) • gradS e x := by
      have hd := ((he.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
      change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => e y^2) x)) = _
      rw [hd,map_smul,map_smul]
      simp [gradS,gradient]
    change ⟪ρ x • A x (gradS (fun y => e y^2) x),Y x⟫_ℝ =
      ρ x*(2*e x*⟪B x,Y x⟫_ℝ)
    rw [hG₂,map_smul,real_inner_smul_left,real_inner_smul_left]
  have hAbs := abs_integral_le_integral_abs (μ := τ) (f := fun x => 2*e x*⟪B x,Y x⟫_ℝ)
  have hI := h.2.2.1.integrable (((he.continuous.const_mul 2).mul (hB.inner hY)).abs)
  have hIG := memLp_one_iff_integrable.mp (hF.norm.mul hG.norm)
  have hMono := integral_mono_ae hI (hIG.const_mul 2) (hPoint.mono fun x hx => by
    simpa [Real.norm_eq_abs] using hx)
  rw [integral_const_mul] at hMono
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hF hG
  have hEqN : (∫ x,N x ∂τ) = energy τ A e := by
    unfold energy
    apply integral_congr_ae
    filter_upwards [h.2.2.1.2.2.2.1] with x hx
    change ⟪A x (proj x (gradient e x)),proj x (gradient e x)⟫_ℝ = _
    simp only [proj_apply,map_sub,map_smul,hx.1,smul_zero,sub_zero,inner_sub_right,real_inner_smul_right]
    rw [hx.2.1 (gradient e x) x,hx.1,inner_zero_right,mul_zero,mul_zero,sub_zero]
  have hEqF : (∫ x,F x^2 ∂τ) = energy τ A e :=
    (integral_congr_ae (hN₀.mono fun _ hx => Real.sq_sqrt hx)).trans hEqN
  have hEqG : (∫ x,G x^2 ∂τ) = ∫ x,e x^2*‖Y x‖^2 ∂τ := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [G,mul_pow,sq_abs]
  rw [hEqF,hEqG] at hCS
  have hBound := (hAbs.trans hMono).trans (mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hCS) (by norm_num : (0:ℝ) ≤ 2))
  rw [hRep]
  have hE : 0 ≤ energy τ A e := hEqN ▸ integral_nonneg_of_ae hN₀
  have hM : 0 ≤ ∫ x,e x^2*‖Y x‖^2 ∂τ := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hPow := pow_le_pow_left₀ (abs_nonneg _) hBound 2
  simpa only [sq_abs,mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hM,show (2:ℝ)^2=4 by norm_num,mul_assoc] using hPow

/-- The actual charge current of e² has the squared dual scale
(J_l(
ho e^2)) times its physical Dirichlet energy. -/
theorem actual_annulus_square_charge_dual (hn : 0 < n) {ρ e : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (he : ContDiff ℝ ∞ e) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hJ : ∀ᵐ x ∂round n, (∫ t in 0..l,
      heatApply (Heat.kernel n) t (fun y => ρ y*e y^2) x) ≤ B)
    (Y : Amb n → Amb n) (hY : ContDiff ℝ ∞ Y)
    (hYT : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (roundVectorPair n (chargeCurrent ρ A (fun x => e x^2)) Y)^2 ≤
      (4*B/(1-Real.exp (-1))*energy (weighted ρ) A e) *
        (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
  have hPos : ∀ᵐ x ∂round n, 0 ≤ ρ x := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hTr := actual_round_weighted_positive_trace_vector hn h.1.continuous (he.continuous.pow 2)
    hY hYT hl hB hPos (ae_of_all _ fun _ => sq_nonneg _) hJ
  have he₀ : 0 ≤ energy (weighted ρ) A e :=
    integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  refine (weighted_current_abs_sq hn h he hY.continuous).trans ?_
  have hTr' : (∫ x,e x^2*‖Y x‖^2 ∂weighted ρ) ≤ B/(1-Real.exp (-1))*
      (∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
    simpa only [Pi.pow_apply,mul_comm (‖Y _‖^2)] using hTr
  exact (mul_le_mul_of_nonneg_left hTr' (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he₀)).trans_eq (by ring)

end YauGap.Recovery
