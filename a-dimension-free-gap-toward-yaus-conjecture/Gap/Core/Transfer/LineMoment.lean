module
public import Gap.Core.Transfer.LineAngle

/-! # Single-line error at the unrestricted end of a localized heat charge -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {l Q d : ℝ} {x a : Amb n}

structure LocalDensity (ρ w : Amb n → ℝ) (l Q d : ℝ) (x : Amb n) : Prop where
  cont : Continuous w
  nonneg : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ w y
  cap : 0 ≤ Q
  factor : 0 ≤ d
  half : ∀ y, ‖y‖ = Real.sqrt (n:ℝ) → heatApply (kernel n) (l/2) (ρ*w) y ≤ Q
  full : heatApply (kernel n) l (ρ*w) x ≤ d^2*Q

def lineCost (n : ℕ) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :=
  ∫ y, kernel n l x y * w y * projectedLineGap n A (sphereBivector n x a) y ∂weighted ρ

def directionCost (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :=
  ⟪tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x a,a⟫_ℝ

theorem direction_repr (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : Continuous w) (x a : Amb n) :
    directionCost hn l ρ A w x a =
      ∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) *
       ⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ ∂tensorHeatLaw n hn l.toNNReal := by
  have hT : Continuous (stressSource ρ A w) := (h.1.continuous.mul hw).smul h.2.1.continuous
  rw [directionCost,real_inner_comm,tensorRotationHeat_pair hn _ hT]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change ⟪(g : End n) a,(ρ*w) ((g : End n) x) • A ((g : End n) x) ((g : End n) a)⟫_ℝ = _
  rw [real_inner_smul_right,real_inner_comm]

theorem line_repr (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Continuous w) (hx : ‖x‖ = Real.sqrt n) (a : Amb n) :
    lineCost n l ρ A w x a =
      ∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) *
       projectedLineGap n A (sphereBivector n x a) ((g : End n) x) ∂tensorHeatLaw n hn l.toNNReal := by
  let D := projectedLineGap n A (sphereBivector n x a)
  have he := round_pair_kernel_row hn h hl (hw.mul (continuous_projectedLineGap h.2.1.continuous
    (sphereBivector n x a))) hx
  unfold lineCost
  simp only [mul_assoc]
  simpa only [Pi.mul_apply,mul_assoc] using! he

theorem line_bound (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hx : ‖x‖ = Real.sqrt n) (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0)
    (hc : LocalDensity ρ w l Q d x) :
    lineCost n l ρ A w x a ≤ 2*directionCost hn l ρ A w x a + 1536*l*Q*d := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let m (g : TensorRotationGroup n) := (ρ*w) ((g : End n) x)
  let D (g : TensorRotationGroup n) := ⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ
  let I (g : TensorRotationGroup n) := projectedLineGap n A (sphereBivector n x a) ((g : End n) x)
  have hD : Continuous D := ((h.2.1.continuous.comp (cont_action x)).clm_apply
    (cont_action a)).inner (cont_action a)
  have hI : Continuous I := (continuous_projectedLineGap h.2.1.continuous _).comp (cont_action x)
  have hf : Continuous (ρ*w) := h.1.continuous.mul hc.cont
  have hf₀ : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ (ρ*w) y :=
    fun y hy => mul_nonneg (h.2.2.2 y hy).1.le (hc.nonneg y hy)
  have hi (q : TensorRotationGroup n → ℝ) (hq : Continuous q) : Integrable (fun g => m g*q g) μ :=
    ((hf.comp (cont_action x)).mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (b : Amb n) (hb : ‖b‖ = 1) :
      (∫ g, m g * moveSq b g ∂μ) ≤ 96*l*Q*d :=
    weighted_second hn hl hf hf₀ hc.cap hc.factor hc.half hx hb hc.full
  rw [line_repr hn hl h hc.cont hx,direction_repr hn l h hc.cont]
  let X := fun g => m g*moveSq (unitPoint x) g
  let Y := fun g => m g*moveSq a g
  have hiX : Integrable X μ := hi _ (cont_move _)
  have hiY : Integrable Y μ := hi _ (cont_move _)
  have h₀ : (∫ g, m g*I g ∂μ) ≤
      (∫ g, 2*(m g*D g)+8*(X g+Y g) ∂μ) := by
    apply integral_mono (hi _ hI) (((hi _ hD).const_mul 2).add ((hiX.add hiY).const_mul 8))
    intro g
    have hmg : 0 ≤ m g := hf₀ _ (by rw [Unitary.norm_map,hx])
    apply (mul_le_mul_of_nonneg_left (line_change hn h hx ha hxa g) hmg).trans
    change m g*(2*D g+8*(moveSq (unitPoint x) g+moveSq a g)) ≤ 2*(m g*D g)+8*(X g+Y g)
    unfold X Y
    exact le_of_eq (by ring)
  apply h₀.trans
  have hiZ : Integrable (fun g => 8*(X g+Y g)) μ := (hiX.add hiY).const_mul 8
  rw [integral_add ((hi _ hD).const_mul 2) hiZ,
    integral_const_mul,integral_const_mul,integral_add hiX hiY]
  refine add_le_add le_rfl ?_
  unfold X Y
  linarith only [hm (unitPoint x) (unitPoint_norm hn hx),hm a ha]

end YauGap.Transfer
