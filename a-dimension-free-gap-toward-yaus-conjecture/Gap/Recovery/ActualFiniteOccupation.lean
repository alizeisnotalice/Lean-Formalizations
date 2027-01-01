module

public import Gap.Recovery.FiniteOccupation
public import Gap.Geometry.RoundHeatGradient
public import Gap.Endpoint.ActualRoundHeatMaps

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- Pull back a point of the physical sphere by a single orthogonal increment.
Pullbacks compose in the order of the dyadic prefix products. -/
def roundPullback (g : TensorRotationGroup n) (x : RoundSupport n) : RoundSupport n :=
  ⟨(g⁻¹ : TensorRotationGroup n).val x.1, (Unitary.linearIsometryEquiv g⁻¹).norm_map _ |>.trans x.property⟩

theorem roundPullback_mul (g h : TensorRotationGroup n) (x : RoundSupport n) :
    roundPullback (g*h) x = roundPullback h (roundPullback g x) := by
  apply Subtype.ext
  change ((g*h)⁻¹ : TensorRotationGroup n).val x.1 =
    h⁻¹.val (g⁻¹.val x.1)
  rw [mul_inv_rev]
  rfl

theorem roundPullback_measurable (n : ℕ) :
    Measurable (Function.uncurry (roundPullback (n := n))) := by
  have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
  exact ((hc.comp continuous_fst).clm_apply (continuous_subtypeVal.comp continuous_snd)).measurable.subtype_mk

/-- One step of the physical discrete path is exactly spherical heat. -/
theorem roundPullback_lintegral (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {f : Amb n → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) (x : RoundSupport n) :
    (∫⁻ g, ENNReal.ofReal (f (roundPullback g x).1) ∂tensorHeatLaw n hn δ.toNNReal) =
      ENNReal.ofReal (heatApply (Heat.kernel n) δ f x.1) := by
  let μ := tensorHeatLaw n hn δ.toNNReal
  let F := fun g : TensorRotationGroup n => f ((g : End n) x.1)
  have hF : Continuous F := hf.comp (continuous_subtypeVal.clm_apply continuous_const)
  have hm : Measurable (fun g : TensorRotationGroup n => g⁻¹) :=
    (continuous_induced_rng.mpr (show Continuous
      (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) from
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal)).measurable
  have hInv : μ.map Inv.inv = μ := roundRotationHeatLaw_map_inv hn δ
  have hPos : 0 ≤ᵐ[μ] F := ae_of_all _ fun g =>
    hf₀ ((g : End n) x.1) ((Unitary.linearIsometryEquiv g).norm_map _ |>.trans x.property)
  have hi := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change (∫⁻ g, ENNReal.ofReal (F g⁻¹) ∂μ) = _
  rw [← lintegral_map hF.measurable.ennreal_ofReal hm, hInv, ← ofReal_integral_eq_lintegral_ofReal hi hPos]
  exact congrArg ENNReal.ofReal (scalarRotationHeat_eq_heatApply hn hδ hf x.property)

theorem actual_heat_slice_nonneg (hn : 0 < n) {f : Amb n → ℝ}
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) (x : RoundSupport n) :
    0 ≤ heatApply (Heat.kernel n) t f x.1 :=
  round_heatKernel_apply_nonneg (Heat.actual_heat_kernel hn) hf₀ ht x.property

/-- The first moment of the genuine finite occupation is exactly the
left Riemann sum for the round heat primitive. -/
theorem actual_finiteOccupation_mean (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) :
    ∀ m (x : RoundSupport n),
      (∫⁻ p, finiteOccupation roundPullback (fun y : RoundSupport n => ENNReal.ofReal (f y.1))
        (ENNReal.ofReal δ) m p x ∂finiteIncrementLaw (tensorHeatLaw n hn δ.toNNReal) m) =
      ∑ j ∈ Finset.range m, ENNReal.ofReal δ *
        ENNReal.ofReal (heatApply (Heat.kernel n) ((j:ℝ)*δ) f x.1) := by
  let μ := tensorHeatLaw n hn δ.toNNReal
  let F := fun y : RoundSupport n => ENNReal.ofReal (f y.1)
  let P := fun t => heatApply (Heat.kernel n) t f
  have hF : Measurable F := (hf.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal
  intro m
  induction m with
  | zero => intro x; simp [finiteOccupation]
  | succ m ih =>
    intro x
    change (∫⁻ p, finiteOccupation roundPullback F (ENNReal.ofReal δ) (m+1) p x
      ∂finiteIncrementLaw μ (m+1)) = _
    rw [finiteOccupation_mean_step μ (roundPullback_measurable n) hF]
    have hEq :
        (∫⁻ g, ∫⁻ p, finiteOccupation roundPullback F (ENNReal.ofReal δ) m p
          (roundPullback g x) ∂finiteIncrementLaw μ m ∂μ) =
        ∫⁻ g, ∑ j ∈ Finset.range m, ENNReal.ofReal δ *
          ENNReal.ofReal (P ((j:ℝ)*δ) (roundPullback g x).1) ∂μ :=
      lintegral_congr fun g => ih (roundPullback g x)
    rw [hEq]
    rw [lintegral_finsetSum']
    · rw [Finset.sum_range_succ', add_comm]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j hj
        let t : ℝ := (j:ℝ)*δ
        have ht : 0 ≤ t := mul_nonneg (by positivity) hδ.le
        have hs : ContDiff ℝ ∞ (P t) := by
          rcases ht.eq_or_lt with hz | hz
          · change ContDiff ℝ ∞ (heatApply (Heat.kernel n) t f)
            have h0 : heatApply (Heat.kernel n) 0 f = f := funext fun _ => by simp [heatApply]
            rw [← hz,h0]
            exact hf
          exact (Heat.heat_solves hn hf).2.1 t hz
        have hh : Measurable (fun g => ENNReal.ofReal (P t (roundPullback g x).1)) :=
          (hs.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal.comp
            ((roundPullback_measurable n).comp (measurable_id.prodMk measurable_const))
        rw [lintegral_const_mul _ hh, roundPullback_lintegral hn hδ hs.continuous
          (fun y hy => actual_heat_slice_nonneg hn hf₀ ht ⟨y,hy⟩) x]
        have he : heatApply (Heat.kernel n) (δ+t) f x.1 =
            heatApply (Heat.kernel n) δ (P t) x.1 := by
          rcases ht.eq_or_lt with hz | hz
          · simp [P,← hz, heatApply]
          exact round_heatKernel_semigroup_smooth hn (Heat.actual_heat_kernel hn)
            (Heat.joint_laplacian hn) hf hz hδ x.property
        rw [← he]
        have htime : (j.succ : ℝ)*δ = δ+t := by push_cast; dsimp [t]; ring
        rw [htime]
      · simp [F, heatApply]
    · intro j _
      have ht : 0 ≤ (j:ℝ)*δ := mul_nonneg (by positivity) hδ.le
      have hs := continuous_heat_apply_restrict hn ht hf.continuous
      exact (((hs.measurable.ennreal_ofReal).comp
        ((roundPullback_measurable n).comp (measurable_id.prodMk measurable_const))).const_mul _).aemeasurable

end YauGap.Recovery
