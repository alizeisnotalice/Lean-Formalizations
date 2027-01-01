module
public import Gap.Core.Comparison.BorelDirection

/-! # Displacement comparison on a prescribed line for measurable terminal charges -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l Q d : ℝ} {x a : Amb n}

theorem borel_line (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hw : Charge w) (hx : ‖x‖ = Real.sqrt n) (a : Amb n) :
    lineCost n l ρ A w x a =
      ∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) *
       projectedLineGap n A (sphereBivector n x a) ((g : End n) x) ∂tensorHeatLaw n hn l.toNNReal := by
  let D := projectedLineGap n A (sphereBivector n x a)
  have hf : Measurable (fun y => (ρ*w) y * D y) :=
    (h.1.continuous.measurable.mul hw.meas).mul
      (continuous_projectedLineGap h.2.1.continuous _).measurable
  have he := borel_orbit hn hl hf hx
  rw [heatApply,ite_eq_right hl.ne'] at he
  rw [lineCost,weighted_integral_eq_mul h]
  apply Eq.trans _ he.symm
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [D,Pi.mul_apply]
  ring

structure OrbitCap (f : Amb n → ℝ) (l Q d : ℝ) (x : Amb n) : Prop where
  cap : 0 ≤ Q
  factor : 0 ≤ d
  half : ∀ y, ‖y‖ = Real.sqrt n → heatApply (kernel n) (l/2) f y ≤ Q
  full : heatApply (kernel n) l f x ≤ d^2*Q

theorem borel_line_bound (p : RoundDensityBounds ρ) (hw : Charge w) (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hx : ‖x‖ = Real.sqrt n) (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0)
    (hc : OrbitCap (ρ*w) l Q d x) :
    lineCost n l ρ A w x a ≤ 2*directionCost hn l ρ A w x a + 1536*l*Q*d := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let m (g : TensorRotationGroup n) := (ρ*w) ((g : End n) x)
  let D (g : TensorRotationGroup n) := ⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ
  let I (g : TensorRotationGroup n) := projectedLineGap n A (sphereBivector n x a) ((g : End n) x)
  have hD : Continuous D := ((h.2.1.continuous.comp (cont_action x)).clm_apply
    (cont_action a)).inner (cont_action a)
  have hI : Continuous I := (continuous_projectedLineGap h.2.1.continuous _).comp (cont_action x)
  have hf := (rho_charge p h).mul hw
  obtain ⟨N,hN⟩ := hf.bdd
  have hi (q : TensorRotationGroup n → ℝ) (hq : Continuous q) : Integrable (fun g => m g*q g) μ :=
    row_int hn l hf.meas hN hx hq
  have hm (b : Amb n) (hb : ‖b‖ = 1) :
      (∫ g, m g * moveSq b g ∂μ) ≤ 96*l*Q*d :=
    borel_second hn hl hf.meas hN hf.pos hc.cap hc.factor hc.half hx hb hc.full
  rw [borel_line hn hl h hw hx,borel_direction hn l h hw hx]
  let X := fun g => m g*moveSq (unitPoint x) g
  let Y := fun g => m g*moveSq a g
  have hiX : Integrable X μ := hi _ (cont_move _)
  have hiY : Integrable Y μ := hi _ (cont_move _)
  have h₀ : (∫ g, m g*I g ∂μ) ≤
      (∫ g, 2*(m g*D g)+8*(X g+Y g) ∂μ) := by
    apply integral_mono (hi _ hI) (((hi _ hD).const_mul 2).add ((hiX.add hiY).const_mul 8))
    intro g
    have hmg : 0 ≤ m g := hf.pos _ (by rw [Unitary.norm_map,hx])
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

end YauGap.Comparison
