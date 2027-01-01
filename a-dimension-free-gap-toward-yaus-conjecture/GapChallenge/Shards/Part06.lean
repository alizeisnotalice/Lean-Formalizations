module
public import GapChallenge.Shards.Part05
public import Gap.Endpoint.CommonRestrictedBandHeat


/- Original independently audited shadow block: GapChallenge.Core.Comparison.CommonRow -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {t D C c T r η : ℝ} {F : ℝ → Amb n → ℝ}

structure CommonMask (c C T D : ℝ) (F : ℝ → Amb n → ℝ) : Prop where
  hs : 0 < s
  hc : 0 < c
  hcc : c ≤ C
  hT : 0 < T
  hTU : 2*T ≤ S.U
  small : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1
  meas : Measurable (Function.uncurry F)
  mask : ∀ t ∈ Ioc 0 T, MaskAt (centralBand c C s S.scale t) D (F t)

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.CommonAngle -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r : ℝ} {F : ℝ → Amb n → ℝ}

abbrev kernelAngle (n : ℕ) := ℝ → (Metric.sphere (0:Amb n) 1 → ℝ) →
  (Metric.sphere (0:Amb n) 1 → ℝ) → ℝ

def mixedTime (T r : ℝ) (I : kernelAngle n) (f W : Amb n → ℝ)
    (F : ℝ → Amb n → ℝ) :=
  ∫⁻ t, ENNReal.ofReal (I (r*t) (f ∘ radial n) ((W*F t) ∘ radial n)) ∂logTime T

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.Spatial -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

def spatial (μ : Measure (Amb n)) (T : ℝ) (J : ℝ → Amb n → ℝ) :=
  ∫⁻ t, (∫⁻ x, ENNReal.ofReal (J t x) ∂μ) ∂logTime T

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Core.Comparison.CommonWedge -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r t : ℝ} {F : ℝ → Amb n → ℝ}


def projectedMass (hn : 0 < n) (v : ℝ → Amb n → Amb n) (r : ℝ) (ρ : Amb n → ℝ)
    (A : Amb n → End n) (W : Amb n → ℝ) (F : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  directionCost hn (r*t) ρ A (W*F t) x (v t x)

end YauGap.Comparison

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorDualHeat -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- A bound for the genuine volume dual norm on smooth tensor tests. -/
def TensorDualBound (t : ℝ) (F : Amb n → End n) (N : ℝ) : Prop :=
  ∀ V : Amb n → End n, ContDiff ℝ ∞ V →
    |roundTensorPair n F V| ≤ N*tensorRoundH1 t V

theorem exponentialTensor_neg_cancel (φ : Amb n → ℝ) (F : Amb n → End n) :
    exponentialTensor φ (exponentialTensor (fun x => -φ x) F) = F := by
  funext x
  change Real.exp (φ x) • (Real.exp (-φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem exponentialTensor_cancel_neg (φ : Amb n → ℝ) (F : Amb n → End n) :
    exponentialTensor (fun x => -φ x) (exponentialTensor φ F) = F := by
  funext x
  change Real.exp (-φ x) • (Real.exp (φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem roundTensorPair_exp_move (φ : Amb n → ℝ) (F V : Amb n → End n) :
    roundTensorPair n (exponentialTensor φ F) V =
      roundTensorPair n F (exponentialTensor φ V) := by
  unfold roundTensorPair
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪Geometry.tensorCoordinates (exponentialTensor φ F x),Geometry.tensorCoordinates (V x)⟫_ℝ =
      ⟪Geometry.tensorCoordinates (F x),Geometry.tensorCoordinates (exponentialTensor φ V x)⟫_ℝ
    rw [exponentialTensor_value,exponentialTensor_value,real_inner_smul_left,real_inner_smul_right]

theorem tensorRoundL2_sq (F : Amb n → End n) :
    (tensorRoundL2 F)^2 = roundTensorPair n F F := by
  unfold tensorRoundL2 roundTensorPair
  have h : 0 ≤ ∫ x,hsSq (F x) ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sq_sqrt h]
  simp only [real_inner_self_eq_norm_sq,hsSq]

theorem roundTensorPair_abs_le (F G : Amb n → End n) (hF : Continuous F) (hG : Continuous G) :
    |roundTensorPair n F G| ≤ tensorRoundL2 F*tensorRoundL2 G := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  exact integral_inner_abs_le_norm_factors
    ((Smoothing.round_param n).integrable ((J.continuous.comp hF).norm.pow 2))
    ((Smoothing.round_param n).integrable ((J.continuous.comp hG).norm.pow 2))

theorem tensorHeat_weighted_dual_to_mass (hn : 0 < n)
    {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (hN : 0 ≤ N)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDual : TensorDualBound t (exponentialTensor (fun x => -φ x) F) N) :
    tensorRoundL2 (exponentialTensor (fun x => -φ x) (tensorRotationHeat hn (Real.toNNReal l) F)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N := by
  let Y := exponentialTensor (fun x => -φ x) (tensorRotationHeat hn (Real.toNNReal l) F)
  let X := exponentialTensor (fun x => -φ x) Y
  let W := exponentialTensor φ (tensorRotationHeat hn (Real.toNNReal l) X)
  let K := Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : ContDiff ℝ ∞ Y := exponentialTensor_smooth hφ.neg (tensorRotationHeat_contDiff hn _ hF)
  have hX : ContDiff ℝ ∞ X := exponentialTensor_smooth hφ.neg hY
  have hW : ContDiff ℝ ∞ W := exponentialTensor_smooth hφ (tensorRotationHeat_contDiff hn _ hX)
  have hBound := tensorRoundH1_weighted_heat hn hX hφ hΛ hl ht hφG
  change tensorRoundH1 t W ≤ K * tensorRoundL2 (exponentialTensor φ X) at hBound
  rw [show exponentialTensor φ X = Y from exponentialTensor_neg_cancel φ Y] at hBound
  have hp : (tensorRoundL2 Y)^2 = roundTensorPair n (exponentialTensor (fun x => -φ x) F) W := by
    rw [tensorRoundL2_sq]
    calc
      roundTensorPair n Y Y =
          roundTensorPair n (tensorRotationHeat hn (Real.toNNReal l) F) X := roundTensorPair_exp_move _ _ _
      _ = roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) X) := by
        exact (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hX.continuous).symm
      _ = _ := by
        rw [roundTensorPair_exp_move,show exponentialTensor (fun x => -φ x) W =
          tensorRotationHeat hn (Real.toNNReal l) X from exponentialTensor_cancel_neg φ _]
  have h := (le_abs_self (roundTensorPair n (exponentialTensor (fun x => -φ x) F) W)).trans
    ((hDual W hW).trans (mul_le_mul_of_nonneg_left hBound hN))
  rw [← hp] at h
  change tensorRoundL2 Y ≤ K*N
  by_cases hY₀ : tensorRoundL2 Y = 0
  · rw [hY₀]
    exact mul_nonneg hK hN
  have hPos := lt_of_le_of_ne (tensorRoundL2_nonneg Y) (Ne.symm hY₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = (tensorRoundL2 Y)^2 := (pow_two _).symm
    _ ≤ N*(K*tensorRoundL2 Y) := h
    _ = _ := by ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorWeightedPair -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem tensorHeat_weighted_dual_pair (hn : 0 < n)
    {F G : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N₁ N₂ : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDualF : TensorDualBound t (exponentialTensor (fun x => -φ x) F) N₁)
    (hDualG : TensorDualBound t (exponentialTensor φ G) N₂) :
    |roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G)| ≤
      (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N₁*N₂ := by
  let r := l/2
  let U := tensorRotationHeat hn (Real.toNNReal r) F
  let V := tensorRotationHeat hn (Real.toNNReal r) G
  let X := exponentialTensor (fun x => -φ x) U
  let Y := exponentialTensor φ V
  let K := Real.sqrt (t⁻¹+2/r+2*Λ^2)*Real.exp (2*Λ^2*r)
  have hr : 0 < r := half_pos hl
  have hSmoothX : ContDiff ℝ ∞ X := exponentialTensor_smooth hφ.neg (tensorRotationHeat_contDiff hn _ hF)
  have hSmoothY : ContDiff ℝ ∞ Y := exponentialTensor_smooth hφ (tensorRotationHeat_contDiff hn _ hG)
  have hN₁ : tensorRoundL2 X ≤ K*N₁ :=
    tensorHeat_weighted_dual_to_mass hn hF hφ hΛ hr ht h₁ hφG hDualF
  have hNeg : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (fun y => -φ y) x‖ ≤ Λ := by
    intro x hx
    have hEq : gradS (fun y => -φ y) x = -gradS φ x := by
      have hD : fderiv ℝ (fun y => -φ y) x = -fderiv ℝ φ x := fderiv_neg (f := φ) (x := x)
      unfold gradS gradient
      rw [hD,map_neg,map_neg]
    rw [hEq,norm_neg]
    exact hφG x hx
  have hN₂ : tensorRoundL2 Y ≤ K*N₂ := by
    have he : (fun x : Amb n => -(-φ x)) = φ := funext fun x => neg_neg _
    simpa only [he] using tensorHeat_weighted_dual_to_mass hn hG hφ.neg hΛ hr ht h₂ hNeg
      (by simpa only [he] using hDualG)
  have hId : roundTensorPair n X Y = roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) := by
    change roundTensorPair n (exponentialTensor (fun x => -φ x) U) Y = _
    rw [roundTensorPair_exp_move,show exponentialTensor (fun x => -φ x) Y = V from exponentialTensor_cancel_neg φ V]
    have hSelf := roundTensorPair_heat_selfAdjoint_all hn (Real.toNNReal r) hF.continuous
      (tensorRotationHeat_continuous hn (Real.toNNReal r) hG.continuous)
    change _ = roundTensorPair n _ (tensorRotationHeat hn (Real.toNNReal l) _) 
    rw [← hSelf]
    have hSemi : tensorRotationHeat hn (Real.toNNReal r) V = tensorRotationHeat hn (Real.toNNReal l) G := by
      funext x
      have he := tensorRotationHeat_semigroup hn (Real.toNNReal r) (Real.toNNReal r) hG.continuous x
      rw [← Real.toNNReal_add hr.le hr.le,show r+r = l by unfold r; ring] at he
      exact he.symm
    rw [hSemi]
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hId]
  calc
    _ ≤ tensorRoundL2 X*tensorRoundL2 Y := roundTensorPair_abs_le X Y hSmoothX.continuous hSmoothY.continuous
    _ ≤ (K*N₁)*(K*N₂) := mul_le_mul hN₁ hN₂ (tensorRoundL2_nonneg Y) (mul_nonneg hK h₁)
    _ = _ := by
      have hK' : K^2 = (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l) := by
        unfold K
        rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_natCast_mul]
        have h₀ : (2:ℕ)*(2*Λ^2*r) = 2*Λ^2*l := by push_cast; unfold r; ring
        rw [h₀]
        have h₁' : 2/r = 4/l := by unfold r; ring
        rw [h₁']
      rw [show (K*N₁)*(K*N₂) = K^2*N₁*N₂ by ring,hK']

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorLocalizedPrimitive -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem roundTensorPair_heat_time_continuous (hn : 0 < n)
    {F G : Amb n → End n} (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun r : ℝ => roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal r) G)) := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let T : ℝ → Amb n → ℝ := fun r x => ⟪J (F x),J (tensorRotationHeat hn (Real.toNNReal r) G x)⟫_ℝ
  have hc : Continuous (Function.uncurry T) :=
    (J.continuous.comp (hF.comp continuous_snd)).inner
      (J.continuous.comp (tensorRotationHeat_joint_continuous hn hG))
  exact (Smoothing.round_param n).continuous_integral hc

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorPrimitiveDual -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- The nonlocalized primitive estimate has no singularity at zero time.
The generator part is tested against the heat difference, and the mass
part costs only the length divided by the norm scale. -/
theorem tensorHeatPrimitive_dual_to_H1 (hn : 0 < n)
    {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    {L t N : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hN : 0 ≤ N)
    (hDual : TensorDualBound t F N) :
    tensorRoundH1 t (tensorHeatPrimitive hn L F) ≤ (2+L/t)*N := by
  let X := tensorHeatPrimitive hn L F
  let W l := tensorRotationHeat hn (Real.toNNReal l) X
  let P l := tensorRotationHeat hn (Real.toNNReal l) F
  let D := tensorRoundH1 t X
  have hX : ContDiff ℝ ∞ X := tensorHeatPrimitive_smooth hn hL hF
  have hW (l : ℝ) : ContDiff ℝ ∞ (W l) := tensorRotationHeat_contDiff hn _ hX
  have hD : 0 ≤ D := tensorRoundH1_nonneg _ _
  have hWbound (l : ℝ) (hl : 0 ≤ l) : |roundTensorPair n F (W l)| ≤ N*D :=
    (hDual _ (hW l)).trans (mul_le_mul_of_nonneg_left (tensorRoundH1_heat_contract hn hX ht.le hl) hN)
  have hM : |roundTensorPair n X X| ≤ L*(N*D) := by
    change |roundTensorPair n (fun x => ∫ l in 0..L,P l x) X| ≤ _
    rw [roundTensorPair_time_integral hL (tensorRotationHeat_joint_continuous hn hF.continuous) hX.continuous]
    have he (l : ℝ) : roundTensorPair n (P l) X = roundTensorPair n F (W l) :=
      (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hX.continuous).symm
    simp_rw [he,intervalIntegral.integral_of_le hL]
    have hI := (roundTensorPair_heat_time_continuous hn hF.continuous hX.continuous).intervalIntegrable (μ := volume) 0 L
    calc
      _ ≤ ∫ l in Ioc 0 L, |roundTensorPair n F (W l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 L)) (fun l => roundTensorPair n F (W l))
      _ ≤ ∫ _ : ℝ in Ioc 0 L, N*D :=
        integral_mono_ae hI.1.abs (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => hWbound l hl.1.le)
      _ = _ := by
        rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
          Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL),sub_zero,smul_eq_mul]
  have hK : (∫ x,⟪rotationTensorJet X x,rotationTensorJet X x⟫_ℝ ∂round n) ≤ 2*(N*D) := by
    rw [tensorHeatPrimitive_green hn hL hF hX,
      ← roundTensorPair_heat_selfAdjoint_all hn (Real.toNNReal L) hF.continuous hX.continuous]
    have h₁ := (le_abs_self (roundTensorPair n F X)).trans (hDual X hX)
    have h₂ := (neg_le_abs (roundTensorPair n F (W L))).trans (hWbound L hL)
    change roundTensorPair n F X-roundTensorPair n F (W L) ≤ _
    linarith only [h₁,h₂]
  have he : D^2 = (∫ x,⟪rotationTensorJet X x,rotationTensorJet X x⟫_ℝ ∂round n) +
      t⁻¹*roundTensorPair n X X := by
    unfold D tensorRoundH1 roundTensorPair
    simp only [real_inner_self_eq_norm_sq,hsSq]
    exact Real.sq_sqrt (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg (fun _ => sq_nonneg _))))
  have hB : D^2 ≤ ((2+L/t)*N)*D := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM) (inv_nonneg.mpr ht.le)
    exact (add_le_add hK hh).trans_eq (by simp only [div_eq_mul_inv]; ring)
  change D ≤ (2+L/t)*N
  by_cases hD₀ : D = 0
  · rw [hD₀]
    positivity
  · exact le_of_mul_le_mul_right ((pow_two D).symm.trans_le hB) (lt_of_le_of_ne hD (Ne.symm hD₀))

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorMovingBand -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem exponentialTensor_zero (F : Amb n → End n) : exponentialTensor (fun _ => 0) F = F := by
  funext x
  change Real.exp 0 • F x = F x
  rw [Real.exp_zero,one_smul]

theorem tensorHeat_endpoint_dual_bound (hn : 0 < n)
    {F G : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {L t N₁ N₂ : ℝ} (hL : 0 < L) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hD₁ : TensorDualBound t F N₁) (hD₂ : TensorDualBound t G N₂) :
    L*|roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal L) G)| ≤ (4+L/t)*N₁*N₂ := by
  have hGrad (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : ‖gradS (fun _ : Amb n => (0:ℝ)) x‖ ≤ 0 := by
    unfold gradS gradient
    rw [fderiv_const_apply,map_zero,map_zero,norm_zero]
  have h := tensorHeat_weighted_dual_pair hn hF hG (φ := fun _ => 0) contDiff_const
    (Λ := 0) (show 0 ≤ (0:ℝ) from le_rfl) hL ht h₁ h₂ hGrad
    (by simpa only [neg_zero,exponentialTensor_zero] using hD₁)
    (by simpa only [exponentialTensor_zero] using hD₂)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_mul,Real.exp_zero,mul_one] at h
  refine (mul_le_mul_of_nonneg_left h hL.le).trans_eq ?_
  field_simp [hL.ne',ht.ne']
  ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorLocalizedJetTest -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates

private theorem tensorCoords_continuous (V : Amb n → End n) (hV : Continuous V) :
    Continuous (fun x => tc (V x)) :=
  Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hV

/-- Smooth function representing the localized value and first jet
tested against the corresponding jet of another smooth field. -/
def tensorJetTest (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) (x : Amb n) : End n :=
  -((1/(2*(n : ℝ))) • ∑ p : RotationPlanes n, tensorLieDerivative (coordinateKilling p)
    (fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y) x) +
    (t⁻¹ * (χ x)^2) • U x

theorem tensorJetTest_smooth (t : ℝ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (tensorJetTest t χ U) := by
  unfold tensorJetTest
  exact ((ContDiff.sum fun p _ => tensorLieDerivative_contDiff _
    ((hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU))).const_smul _).neg.add
    ((contDiff_const.mul (hχ.pow 2)).smul hU)

theorem tensorJetTest_pair (hn : 0 < n) (t : ℝ)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → End n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundTensorPair n (tensorJetTest t χ U) V =
      (∫ x,(χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ ∂round n) +
      t⁻¹*(∫ x,(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ ∂round n) := by
  let b := 1/(2*(n : ℝ))
  let P (p : RotationPlanes n) := fun y => (χ y)^2 • tensorLieDerivative (coordinateKilling p) U y
  let R (p : RotationPlanes n) x :=
    ⟪tc (tensorLieDerivative (coordinateKilling p) (P p) x),tc (V x)⟫_ℝ
  let S (p : RotationPlanes n) x :=
    (χ x)^2*⟪tc (tensorLieDerivative (coordinateKilling p) U x),
      tc (tensorLieDerivative (coordinateKilling p) V x)⟫_ℝ
  have hR (p : RotationPlanes n) : Integrable (R p) (round n) :=
    (Smoothing.round_param n).integrable
      ((tensorCoords_continuous _ (tensorLieDerivative_contDiff _ ((hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU))).continuous).inner
        (tensorCoords_continuous _ hV.continuous))
  have hS (p : RotationPlanes n) : Integrable (S p) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((tensorCoords_continuous _ (tensorLieDerivative_contDiff (coordinateKilling p) hU).continuous).inner
        (tensorCoords_continuous _ (tensorLieDerivative_contDiff (coordinateKilling p) hV).continuous)))
  have hCalc (p : RotationPlanes n) : (∫ x,R p x ∂round n) = -(∫ x,S p x ∂round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have hp : ContDiff ℝ ∞ (P p) := (hχ.pow 2).smul (tensorLieDerivative_contDiff _ hU)
    have h := round_tensor_lie_green hn (e p.1) (e p.2) hp hV
    change (∫ x,R p x ∂round n) =
      -(∫ x,⟪tc (P p x),tc (tensorLieDerivative (coordinateKilling p) V x)⟫_ℝ ∂round n) at h
    simpa only [P,map_smul,real_inner_smul_left,S,smul_eq_mul] using h
  have hM : Integrable (fun x => (χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul ((tensorCoords_continuous _ hU.continuous).inner (tensorCoords_continuous _ hV.continuous)))
  have hI : Integrable (fun x => -b*(∑ p : RotationPlanes n,R p x)) (round n) :=
    (integrable_finsetSum _ (fun p _ => hR p)).const_mul (-b)
  change (∫ x,⟪tc (-(b • ∑ p : RotationPlanes n,tensorLieDerivative (coordinateKilling p) (P p) x)+
    (t⁻¹*(χ x)^2) • U x),tc (V x)⟫_ℝ ∂round n) = _
  simp only [map_add,map_neg,map_smul,map_sum,inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
  have hEq (x : Amb n) : (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ =
      b*∑ p : RotationPlanes n,S p x := by
    rw [rotationTensorJet_inner]
    unfold S b
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLin (x : Amb n) :
      -(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ =
        -b*(∑ p : RotationPlanes n,R p x)+t⁻¹*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) := by ring
  change (∫ x,-(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ ∂round n) = _
  simp_rw [hLin]
  simp_rw [hEq]
  rw [integral_add hI (hM.const_mul t⁻¹),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun p _ => hR p),integral_finsetSum Finset.univ (fun p _ => hS p)]
  simp only [hCalc,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg]

end YauGap.Selection

end
end
