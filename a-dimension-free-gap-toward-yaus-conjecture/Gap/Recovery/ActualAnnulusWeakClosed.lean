module

public import Gap.Recovery.ActualAnnulusWeak
public import Gap.Recovery.AnnulusChargeLinearity
public import Gap.Angular.WeakFirstJetLinear

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

/-- The actual weak real annulus estimate, including the closed endpoint
of the small primitive parameter. The hypotheses use bounded physical
H¹ data and the tested squared current dual bound. -/
theorem actual_annulus_charge_weak_real {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e p : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      {dv de dp : Amb n → Amb n} (hV : VolumeHOne V dv) (he : VolumeHOne e de)
      (hp : VolumeHOne p dp) (hVm : Measurable V)
      {Mv Me : ℝ} (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
      (hVb : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 Mv)
      (heB : ∀ᵐ x ∂round n, |e x| ≤ Me)
      {l s d N : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d)
      (hd₁ : d ≤ 1) (hN : 0 ≤ N)
      (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂round n, |p x| ≤ C₀*|e x| *Real.sqrt (V x))
      (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A dp) Y)^2 ≤
          N*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let L := scaledChargeAnnulus n l s ρ p
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) ≤
        C*(s⁻¹*N)+C*Real.sqrt d*(B₀+∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ) := by
  obtain ⟨C,hC,hOpen⟩ := actual_annulus_charge_weak_real_open hC₀
  refine ⟨2*C,by positivity,?_⟩
  intro n hn ρ V e p A h dv de dp hV he hp hVm Mv Me hMv hMe hVb heB l s d N hl hl₁ hs hd hd₁ hN
    hVJ heJ hpB hDual
  let hn₀ : 0 < n := by omega
  let a : ℝ := 1/2
  have ha : 0 ≤ a := by norm_num [a]
  have ha₂ : a^2 = 1/4 := by norm_num [a]
  have heB' : ∀ᵐ x ∂round n, |(a • e) x| ≤ a*Me := by
    filter_upwards [heB] with x hx
    change |a*e x| ≤ a*Me
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hx ha
  have heJ' : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*((a • e) y)^2) x ≤ (d/4)*s := by
    have heq : (fun y => ρ y*((a • e) y)^2) = a^2 • (fun y => ρ y*e y^2) := by
      funext y
      change ρ y*(a*e y)^2 = a^2*(ρ y*e y^2)
      ring
    filter_upwards [heJ] with x hx
    rw [heq,round_heat_primitive_smul,ha₂]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1:ℝ)/4)).trans_eq (by ring)
  have hpB' : ∀ᵐ x ∂round n, |(a • p) x| ≤ C₀*|(a • e) x| * Real.sqrt (V x) := by
    filter_upwards [hpB] with x hx
    change |a*p x| ≤ C₀*|a*e x| * Real.sqrt (V x)
    simp only [abs_mul,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hx ha).trans_eq (by ring)
  have hDual' (Y : Amb n → Amb n) (hY : ContDiff ℝ ∞ Y)
      (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
      (roundVectorPair n (weakChargeCurrent ρ A (a • dp)) Y)^2 ≤
        (N/4)*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n) := by
    rw [weakChargeCurrent_smul,roundVectorPair_smul_left,mul_pow,ha₂]
    exact (mul_le_mul_of_nonneg_left (hDual Y hY hTan) (by positivity : 0 ≤ (1:ℝ)/4)).trans_eq (by ring)
  let B := (∫ x,V x ∂weighted ρ) +
    (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n hn₀ ρ A t (V ∘ radial n) (V ∘ radial n))
  let E := ∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ
  let L := scaledChargeAnnulus n l s ρ p
  let I := ∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ
  have hA := hOpen n hn h hV (volumeHOne_smul a he) (volumeHOne_smul a hp) hVm hMv
    (mul_nonneg ha hMe) hVb heB' hl hl₁ hs (by positivity : 0 ≤ d/4)
    (by linarith : d/4 < 1) (by positivity : 0 ≤ N/4) hVJ heJ' hpB' hDual'
  have hρ := volumeHOne_mul_smooth hp h.1
  have hρP : Integrable (ρ*p) (round n) := by
    simpa only [mul_comm ρ p] using hρ.1.integrable (by norm_num)
  have hL : (∫ x,⟪gradS (scaledChargeAnnulus n l s ρ (a • p)) x,
      A x (gradS (scaledChargeAnnulus n l s ρ (a • p)) x)⟫_ℝ*V x ∂weighted ρ) = a^2*I := by
    rw [scaledChargeAnnulus_gradient_smul hn₀ hl hρP a,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪a • gradS L x,A x (a • gradS L x)⟫_ℝ*V x =
        a^2*(⟪gradS L x,A x (gradS L x)⟫_ℝ*V x)
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      ring
  dsimp only at hA
  rw [hL,weakStressEnergy_smul,ha₂] at hA
  have hE : 0 ≤ E := integral_nonneg_of_ae (h.2.2.1.2.2.2.1.mono fun x hx => hx.2.2.1 _)
  have hsqrt : Real.sqrt (d/4) = Real.sqrt d/2 := by
    rw [Real.sqrt_div hd]
    norm_num
  change (1/4)*I ≤ C*(s⁻¹*(2*(N/4)))+C*Real.sqrt (d/4)*(B+(1/4)*E) at hA
  rw [hsqrt] at hA
  change I ≤ (2*C)*(s⁻¹*N)+(2*C)*Real.sqrt d*(B+E)
  have hh : (2*C)*Real.sqrt d*(E-E/4) ≥ 0 :=
    mul_nonneg (by positivity) (by linarith only [hE])
  linarith only [hA,hh]

end YauGap.Recovery
