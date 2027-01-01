module

public import Gap.Recovery.AnnulusSmoothEnergy
public import Gap.Recovery.AnnulusSmallParameter

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving Transfer InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

/-- Smooth representative of the difference of the two real heat
primitives divided by the common scale. -/
def scaledChargeAnnulus (n : ℕ) (l s : ℝ) (ρ p : Amb n → ℝ) : Amb n → ℝ :=
  fun x => s⁻¹ * chargeAnnulusPrimitive n l ρ p x

theorem scaledChargeAnnulus_eq (hn : 0 < n) {l s : ℝ} (hl : 0 < l)
    {ρ p : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hp : ContDiff ℝ ∞ p)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    scaledChargeAnnulus n l s ρ p x =
      (Endpoint.roundHeatPrimitive n l (ρ*p) x - Endpoint.roundHeatPrimitive n (l/2) (ρ*p) x)/s := by
  rw [scaledChargeAnnulus,chargeAnnulusPrimitive_eq hn hl hρ hp hx]
  ring

/-- The real smooth charge-change estimate (M:40) with annular-average
`B₀`. The one-form dual bound is witnessed by `Dp`. The constant is
uniform over the physical dimension, heat time, common scale and all
stress and charge inputs with the stated positive-primitive bounds. -/
theorem actual_annulus_charge_change_smooth {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e p : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      (hV : ContDiff ℝ ∞ V) (he : ContDiff ℝ ∞ e) (hp : ContDiff ℝ ∞ p)
      (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l s d Dp : ℝ}
      (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hDp : 0 ≤ Dp)
      (hVJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l (ρ*V) x.1 ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂weighted ρ, |p x| ≤ C₀*|e x| *Real.sqrt (V x))
      (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (chargeCurrent ρ A p) Y)^2 ≤
          Dp*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let L := scaledChargeAnnulus n l s ρ p
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x, ⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) ≤
        C*(s⁻¹*Dp)+C*Real.sqrt d*(B₀+energy (weighted ρ) A e) := by
  obtain ⟨Cq,hCq,hRaw⟩ := actual_annulus_unscaled_energy
  let c := 1-Real.exp (-1)
  let α := 1+4096*C₀
  let γ := 5440*C₀/c^2
  let Ct := 54*C₀/c
  let Cp := 2*C₀^2*(Cq*α+Real.sqrt (C₀*α*γ))
  let C := Ct+Cp
  have hc : 0 < c := by dsimp [c]; rw [sub_pos,Real.exp_lt_one_iff]; norm_num
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  refine ⟨C,add_nonneg hCt hCp,?_⟩
  intro n hn ρ V e p A h hV he hp hV₀ l s d Dp hl hl₁ hs hd hd₁ hDp hVJ heJ hpB hDual
  let hn₀ : 0 < n := by omega
  let L := scaledChargeAnnulus n l s ρ p
  let Z := chargeAnnulusPrimitive n l ρ p
  let H := fun t => RoundNormal.angularI n hn₀ ρ A t (V ∘ radial n) (V ∘ radial n)
  let W := ∫ x,V x ∂weighted ρ
  let I := ∫ t in l/2..l,H t
  let B₀ := W+(2/(s*l))*I
  let E := energy (weighted ρ) A e
  let M := 2*I+4096*l*(C₀*s)*W
  have hW : 0 ≤ W := integral_nonneg_of_ae (h.2.2.1.2.1.mono hV₀)
  have hE : 0 ≤ E := integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  have hI : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have ht' : 0 < t := (half_pos hl).trans_le ht.1
    have ha := actual_angular_abs_le_positive hn₀ h hV hV ht' (by norm_num : (0:ℝ) ≤ 1)
      hV₀ (fun x hx => by rw [abs_of_nonneg (hV₀ x hx),one_mul])
    have ha' : 0 ≤ chargeAngularAt hn₀ t.toNNReal ρ A V :=
      (abs_nonneg _).trans (by simpa using ha)
    simpa only [H, charge_pair hn₀ h ht' hV] using ha'
  have hB : 0 ≤ B₀ := add_nonneg hW (mul_nonneg (by positivity) hI)
  have hM : M ≤ α*s*l*B₀ := by
    have heq : s*l*B₀ = s*l*W+2*I := by
      dsimp [B₀]
      field_simp
    have heq' : α*s*l*B₀ = α*(s*l*W+2*I) := by rw [mul_assoc α s l,mul_assoc,heq]
    rw [heq']
    change (2*I+4096*l*(C₀*s)*W) ≤ (1+4096*C₀)*(s*l*W+2*I)
    nlinarith only [mul_nonneg (mul_nonneg hs.le hl.le) hW,mul_nonneg hC₀ hI]
  have hpB' : ∀ᵐ x ∂weighted ρ, p x^2 ≤ C₀^2*e x^2*V x := by
    filter_upwards [hpB,h.2.2.1.2.1] with x hpx hx
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hpx 2
    simpa only [mul_pow,sq_abs,Real.sq_sqrt (hV₀ x hx)] using hSq
  have hUn := hRaw n hn h hV he hp hV₀ hl hl₁ hs hd hC₀ hDp hVJ heJ hpB' hDual
  have hScore := annulus_small_parameter hs hl hd hd₁ hCq hα hB hE hC₀ hγ hM
  have hUpper : (∫ x,⟪gradS Z x,A x (gradS Z x)⟫_ℝ*V x ∂weighted ρ) ≤
      Ct*s*Dp+s^2*Cp*Real.sqrt d*(B₀+E) := by
    change _ ≤ (54*C₀*s*Dp/(1-Real.exp (-1))) + 2*C₀^2*((Cq*d*s/l)*M+
      Real.sqrt ((C₀*s)*M*(γ*(d*s^2*E/l)))) at hUn
    have hCmp := mul_le_mul_of_nonneg_left hScore (by positivity : 0 ≤ 2*C₀^2)
    refine hUn.trans (add_le_add le_rfl hCmp |>.trans_eq ?_)
    dsimp [Ct,Cp,c]
    ring
  have hZ : ContDiff ℝ ∞ Z := weightedAnnulusHeat_smooth hn₀ (half_pos hl) (by linarith)
    contDiff_const (h.1.mul hp)
  have hGrad (x : Amb n) : gradS L x = s⁻¹ • gradS Z x := by
    have hd := (hZ.differentiable (by simp) x).hasFDerivAt
    change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => s⁻¹*Z y) x)) = _
    rw [(hd.const_mul _).fderiv,map_smul,map_smul]
    rfl
  have hInt : (∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) =
      (s⁻¹)^2*(∫ x,⟪gradS Z x,A x (gradS Z x)⟫_ℝ*V x ∂weighted ρ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (⟪gradS L x,A x (gradS L x)⟫_ℝ * V x) = (s⁻¹)^2 * (⟪gradS Z x,A x (gradS Z x)⟫_ℝ * V x)
      rw [hGrad,map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
  change (∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) ≤
    C*(s⁻¹*Dp)+C*Real.sqrt d*(B₀+E)
  rw [hInt]
  refine (mul_le_mul_of_nonneg_left hUpper (sq_nonneg _)).trans ?_
  have hEq : (s⁻¹)^2*(Ct*s*Dp+s^2*Cp*Real.sqrt d*(B₀+E)) =
      Ct*(s⁻¹*Dp)+Cp*Real.sqrt d*(B₀+E) := by field_simp
  rw [hEq]
  exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
    (by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg hCt (Real.sqrt_nonneg d)) (add_nonneg hB hE)])

end YauGap.Recovery
