module

public import Gap.Recovery.ActualAnnulusWeakClosed
public import Gap.Recovery.SingleTimeAngularComplex

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

/-- The weak complex annulus estimate on the actual weighted sphere.
The real and imaginary parts are measured against the same (V),
the same annulus, and the same positive angular budget. -/
theorem actual_annulus_charge_weak_complex {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e : Amb n → ℝ} {p : Amb n → ℂ} {A : Amb n → End n} (h : SmoothPair ρ A)
      {dv de : Amb n → Amb n} {dp : Bool → Amb n → Amb n}
      (hV : VolumeHOne V dv) (he : VolumeHOne e de)
      (hp : ∀ b, VolumeHOne (chargeComponent p b) (dp b)) (hVm : Measurable V)
      {Mv Me : ℝ} (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
      (hVb : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 Mv)
      (heB : ∀ᵐ x ∂round n, |e x| ≤ Me)
      {l s d : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d)
      (hd₁ : d ≤ 1) (N : Bool → ℝ) (hN : ∀ b, 0 ≤ N b)
      (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂round n, ‖p x‖ ≤ C₀*|e x| * Real.sqrt (V x))
      (hDual : ∀ b, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A (dp b)) Y)^2 ≤
          N b*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let L := fun b => scaledChargeAnnulus n l s ρ (chargeComponent p b)
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x,(⟪gradS (L false) x,A x (gradS (L false) x)⟫_ℝ+
        ⟪gradS (L true) x,A x (gradS (L true) x)⟫_ℝ)*V x ∂weighted ρ) ≤
        C*(s⁻¹*(N false+N true))+C*Real.sqrt d*(B₀+∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ) := by
  obtain ⟨C,hC,hReal⟩ := actual_annulus_charge_weak_real hC₀
  refine ⟨2*C,by positivity,?_⟩
  intro n hn ρ V e p A h dv de dp hV he hp hVm Mv Me hMv hMe hVb heB l s d hl hl₁ hs hd hd₁ N hN
    hVJ heJ hpB hDual
  let hn₀ : 0 < n := by omega
  let L := fun b => scaledChargeAnnulus n l s ρ (chargeComponent p b)
  let B := (∫ x,V x ∂weighted ρ) +
    (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n hn₀ ρ A t (V ∘ radial n) (V ∘ radial n))
  let E := ∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ
  let G := fun b x => ⟪gradS (L b) x,A x (gradS (L b) x)⟫_ℝ
  have hDom (b : Bool) : ∀ᵐ x ∂round n, |chargeComponent p b x| ≤ C₀*|e x| * Real.sqrt (V x) := by
    filter_upwards [hpB] with x hx
    cases b
    · exact (Complex.abs_re_le_norm _).trans hx
    · exact (Complex.abs_im_le_norm _).trans hx
  have hStep (b : Bool) : (∫ x,G b x*V x ∂weighted ρ) ≤ C*(s⁻¹*N b)+C*Real.sqrt d*(B+E) :=
    hReal n hn h hV he (hp b) hVm hMv hMe hVb heB hl hl₁ hs hd hd₁ (hN b) hVJ heJ (hDom b) (hDual b)
  have hG (b : Bool) : Continuous (G b) := by
    have hpρ : Integrable (ρ*chargeComponent p b) (round n) := by
      simpa only [mul_comm ρ (chargeComponent p b)] using
        (volumeHOne_mul_smooth (hp b) h.1).1.integrable (by norm_num)
    have hsmooth : ContDiff ℝ ∞ (L b) := contDiff_const.mul (chargeAnnulus_smooth_integrable hn₀ hl hpρ).1
    have hd := (contDiff_gradS hsmooth).continuous
    exact hd.inner (h.2.1.continuous.clm_apply hd)
  have hI (b : Bool) : Integrable (fun x => G b x*V x) (weighted ρ) := by
    have hi := h.2.2.1.integrable (hG b).norm
    apply (hi.mul_const Mv).mono' ((hG b).aestronglyMeasurable.mul hVm.aestronglyMeasurable)
    filter_upwards [h.2.2.1.2.1] with x hx
    change ‖G b x*V x‖ ≤ ‖G b x‖*Mv
    rw [norm_mul,Real.norm_of_nonneg (hVb x hx).1]
    exact mul_le_mul_of_nonneg_left (hVb x hx).2 (norm_nonneg _)
  change (∫ x,(G false x+G true x)*V x ∂weighted ρ) ≤ (2*C)*(s⁻¹*(N false+N true))+
    (2*C)*Real.sqrt d*(B+E)
  simp_rw [add_mul]
  rw [integral_add (hI false) (hI true)]
  refine (add_le_add (hStep false) (hStep true)).trans ?_
  have hCost := mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hs.le)) (add_nonneg (hN false) (hN true))
  linarith only [hCost]

end YauGap.Recovery
