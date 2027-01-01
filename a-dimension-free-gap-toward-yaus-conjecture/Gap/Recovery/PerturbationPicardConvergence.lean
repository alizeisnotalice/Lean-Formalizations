module

public import Gap.Recovery.SmoothPerturbationPicard

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The actual smoothing step is a contraction in the sphere sup norm,
with factor κq using only the single-time positive heat primitive. -/
theorem smooth_perturbation_picard_contract (hn : 0 < n)
    {ρ V u v U W : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V)
    (hu : Continuous u) (hv : Continuous v) {s l κ q M : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hρPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hVPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hPot : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (hU : ∀ x, ‖x‖ = Real.sqrt n → U x = s⁻¹*Endpoint.roundHeatPrimitive n l
      (fun y => (ρ y*V y)*(1+κ*u y)) x)
    (hW : ∀ x, ‖x‖ = Real.sqrt n → W x = s⁻¹*Endpoint.roundHeatPrimitive n l
      (fun y => (ρ y*V y)*(1+κ*v y)) x)
    (hDiff : ∀ x, ‖x‖ = Real.sqrt n → |u x-v x| ≤ M) :
    ∀ x, ‖x‖ = Real.sqrt n → |U x-W x| ≤ κ*q*M := by
  let F := fun y => (ρ y*V y)*(1+κ*u y)
  let G := fun y => (ρ y*V y)*(1+κ*v y)
  let H := (κ*M) • (ρ*V)
  have hFG := hρ.mul hV
  have hF : Continuous F := hFG.mul (continuous_const.add (hu.const_mul κ))
  have hG : Continuous G := hFG.mul (continuous_const.add (hv.const_mul κ))
  have hH : Continuous H := hFG.const_smul (κ*M)
  have hUp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : F y ≤ (G+H) y := by
    have he := (abs_le.mp (hDiff y hy)).2
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hκ)
      (mul_nonneg (hρPos y hy) (hVPos y hy))
    change (ρ y*V y)*(1+κ*u y) ≤ (ρ y*V y)*(1+κ*v y)+(κ*M)*(ρ y*V y)
    linarith only [h]
  have hDown (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : G y ≤ (F+H) y := by
    have he := (abs_le.mp (hDiff y hy)).1
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hκ)
      (mul_nonneg (hρPos y hy) (hVPos y hy))
    change (ρ y*V y)*(1+κ*v y) ≤ (ρ y*V y)*(1+κ*u y)+(κ*M)*(ρ y*V y)
    linarith only [h]
  intro x hx
  have h1 := round_heat_primitive_mono hn hl.le hF (hG.add hH) hUp hx
  have h2 := round_heat_primitive_mono hn hl.le hG (hF.add hH) hDown hx
  rw [round_heat_primitive_add hn hl.le hG hH hx] at h1
  rw [round_heat_primitive_add hn hl.le hF hH hx] at h2
  have h3 := mul_le_mul_of_nonneg_left (hPot x hx) (mul_nonneg hκ hM)
  have h4 : Endpoint.roundHeatPrimitive n l H x = (κ*M)*Endpoint.roundHeatPrimitive n l (ρ*V) x :=
    round_heat_primitive_smul (ρ*V) x (κ*M)
  rw [h4] at h1 h2
  rw [hU x hx,hW x hx]
  change |s⁻¹*Endpoint.roundHeatPrimitive n l F x-s⁻¹*Endpoint.roundHeatPrimitive n l G x| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_eq_div,(div_le_iff₀ hs),abs_le]
  constructor <;> linarith only [h1,h2,h3]

/-- The successive smooth approximants approach each other uniformly,
with an explicit geometric bound valid at the fixed input. -/
theorem smooth_perturbation_picard_difference (hn : 0 < n)
    {ρ V : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V)
    {s l κ q : ℝ} (hs : 0 < s) (hl : 0 < l) (hκ : 0 ≤ κ) (hq : 0 ≤ q)
    (hρPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hVPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hPot : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (U : ℕ → Amb n → ℝ) (hU₀ : U 0 = 0) (hU : ∀ i, Continuous (U i))
    (hBound : ∀ i x, ‖x‖ = Real.sqrt n → 0 ≤ U i x ∧ U i x ≤ 2*q)
    (hRep : ∀ i x, ‖x‖ = Real.sqrt n → U (i+1) x = s⁻¹*Endpoint.roundHeatPrimitive n l
      (fun y => (ρ y*V y)*(1+κ*U i y)) x) :
    ∀ i x, ‖x‖ = Real.sqrt n → |U (i+1) x-U i x| ≤ 2*q*(κ*q)^i := by
  intro i
  induction i with
  | zero =>
    intro x hx
    obtain ⟨h1,h2⟩ := hBound 1 x hx
    rw [hU₀,Pi.zero_apply,sub_zero,abs_of_nonneg h1,pow_zero,mul_one]
    exact h2
  | succ i hi =>
    intro x hx
    have hM : 0 ≤ (2*q)*(κ*q)^i := by positivity
    have h := smooth_perturbation_picard_contract hn hρ hV (hU (i+1)) (hU i) hs hl hκ hM
      hρPos hVPos hPot (hRep (i+1)) (hRep i) hi x hx
    exact h.trans_eq (by rw [pow_succ]; ring)

/-- Green's identity converts a sup-norm difference and a uniform
Laplacian bound into a squared volume gradient difference. -/
theorem round_gradient_sq_of_bounded_laplacian (hn : 0 < n)
    {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) {s M L : ℝ} (hs : 0 < s)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hU : ∀ x, ‖x‖ = Real.sqrt n → |u x| ≤ M)
    (hLap : ∀ x, ‖x‖ = Real.sqrt n → |s*lapS u x| ≤ L) :
    s*(∫ x,‖gradS u x‖^2 ∂round n) ≤ M*L := by
  have hG := round_green hn hu hu
  simp only [real_inner_self_eq_norm_sq] at hG
  rw [hG,← integral_neg,← integral_const_mul]
  have hP : Continuous (fun x => s*(-(u x*lapS u x))) :=
    ((hu.continuous.mul (Geometry.contDiff_lapS hu).continuous).neg).const_mul s
  have hR := integral_mono_ae ((Smoothing.round_param n).integrable hP) (integrable_const (M*L))
    ((round_support n).mono fun x hx => by
      change s*(-(u x*lapS u x)) ≤ M*L
      calc
        _ = -(u x*(s*lapS u x)) := by ring
        _ ≤ |u x*(s*lapS u x)| := neg_le_abs _
        _ = |u x| * |s*lapS u x| := abs_mul _ _
        _ ≤ M*L := mul_le_mul (hU x hx) (hLap x hx) (abs_nonneg _) hM)
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hR

end YauGap.Recovery
