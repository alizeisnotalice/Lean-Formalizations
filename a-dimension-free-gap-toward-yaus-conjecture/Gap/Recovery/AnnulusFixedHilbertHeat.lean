module

public import Gap.Recovery.HeatObservationComposition
public import Gap.Recovery.HilbertDisplacementEnergy
public import Gap.Recovery.AnnulusResidualHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem fixedSpaceHeat_smooth (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fixedSpaceHeat n t F) :=
  (Smoothing.round_param n).smooth_integral ((kernel_smooth hn ht).smul (hF.comp contDiff_snd))

theorem fixedSpaceHeat_linear_probe (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : Continuous F) (A : V →L[ℝ] ℝ) :
    A ∘ fixedSpaceHeat n t F = heatApply (Heat.kernel n) t (A ∘ F) := by
  funext x
  unfold fixedSpaceHeat
  have hi : Integrable (fun y => kernel n t x y • F y) (round n) :=
    round_integrable_of_continuous ((kernel_slice hn ht x).continuous.smul hF)
  rw [Function.comp_apply,← A.integral_comp_comm hi,heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change A (kernel n t x y • F y) = kernel n t x y * A (F y)
    rw [map_smul,smul_eq_mul]

theorem fixedSpaceGradientEnergy_coordinates {F : Amb n → V} (hF : ContDiff ℝ ∞ F) (x : Amb n) :
    (∑ i,‖gradS (fun y => ⟪(stdOrthonormalBasis ℝ V) i,F y⟫_ℝ) x‖^2) =
      fixedSpaceGradientEnergy F x := by
  let b := stdOrthonormalBasis ℝ V
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := fun i => innerSL ℝ (b i)
  have hGrad (i) (w : Amb n) :
      ⟪gradS (L i ∘ F) x,w⟫_ℝ = L i (fderiv ℝ F x (proj x w)) := by
    rw [gradS,proj_inner_swap,inner_gradient_left]
    rw [((L i).hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hCoord (i : Fin (Module.finrank ℝ V)) :
      ‖gradS (L i ∘ F) x‖^2 = ∑ j, ‖L i (fderiv ℝ F x (proj x (e j)))‖^2 := by
    have hS := e.sum_sq_norm_inner_left (gradS (L i ∘ F) x)
    simp_rw [hGrad] at hS
    exact hS.symm
  change (∑ i,‖gradS (L i ∘ F) x‖^2) = _
  simp_rw [hCoord]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact b.sum_sq_norm_inner_right _

theorem fixedSpaceHeat_grad_sq_le (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F) :
    (∫ x, fixedSpaceGradientEnergy (fixedSpaceHeat n t F) x ∂round n) ≤
      (2*t)⁻¹*(∫ x,‖F x‖^2 ∂round n) := by
  let b := stdOrthonormalBasis ℝ V
  let f := fun i => innerSL ℝ (b i) ∘ F
  let g := fun i => innerSL ℝ (b i) ∘ fixedSpaceHeat n t F
  have hf (i) : ContDiff ℝ ∞ (f i) := (innerSL ℝ (b i)).contDiff.comp hF
  have hg (i) : ContDiff ℝ ∞ (g i) := (innerSL ℝ (b i)).contDiff.comp (fixedSpaceHeat_smooth hn ht hF)
  have hei (i) : g i = heatApply (Heat.kernel n) t (f i) :=
    fixedSpaceHeat_linear_probe hn ht hF.continuous _
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Module.finrank ℝ V))))
    (fun i _ => by
      have hi := round_heat_gradL2_smoothing hn ht (hf i)
      rwa [← hei i] at hi)
  rw [← Finset.mul_sum] at h
  have hI₁ (i) : Integrable (fun x => ‖gradS (g i) x‖^2) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS (hg i)).continuous.norm.pow 2)
  have hI₂ (i) : Integrable (fun x => (f i x)^2) (round n) :=
    round_integrable_of_continuous ((hf i).continuous.pow 2)
  rw [← integral_finsetSum _ (fun i _ => hI₁ i),← integral_finsetSum _ (fun i _ => hI₂ i)] at h
  have hEq₁ (x : Amb n) : (∑ i,‖gradS (g i) x‖^2) =
      fixedSpaceGradientEnergy (fixedSpaceHeat n t F) x :=
    fixedSpaceGradientEnergy_coordinates (fixedSpaceHeat_smooth hn ht hF) x
  have hEq₂ (x : Amb n) : (∑ i,(f i x)^2) = ‖F x‖^2 := by
    simpa only [f,Function.comp_apply,innerSL_apply_apply,Real.norm_eq_abs,sq_abs] using
      b.sum_sq_norm_inner_right (F x)
  simp_rw [hEq₁,hEq₂] at h
  exact h

/-- Fixed-Hilbert trace, with the full projected Hilbert--Schmidt gradient
on the right. The same scalar positive density controls every coordinate. -/
theorem actual_round_weighted_positive_trace_fixedSpace (hn : 0 < n)
    {ρ W : Amb n → ℝ} (hρ : Continuous ρ) (hW : Continuous W)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hW₀ : ∀ᵐ x ∂round n, 0 ≤ W x)
    (hJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*W) x ≤ B) :
    (∫ x, ‖F x‖^2 * W x ∂weighted ρ) ≤
      B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖F x‖^2+fixedSpaceGradientEnergy F x ∂round n) := by
  let b := stdOrthonormalBasis ℝ V
  let f := fun i => innerSL ℝ (b i) ∘ F
  have hf (i) : ContDiff ℝ ∞ (f i) := (innerSL ℝ (b i)).contDiff.comp hF
  let _ : IsFiniteMeasure (weighted ρ) := (isFiniteMeasure_withDensity_ofReal
    (round_integrable_of_continuous hρ).hasFiniteIntegral)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Module.finrank ℝ V)))) (fun i _ =>
    actual_round_weighted_positive_trace hn hρ hW (hf i) hl hB hρ₀ hW₀ hJ)
  rw [← Finset.mul_sum] at h
  have hI₁ (i) : Integrable (fun x => (f i x)^2*W x) (weighted ρ) :=
    (memLp_roundSupport (τ := weighted ρ) ((withDensity_absolutelyContinuous _ _).ae_le (round_support n))
      (((hf i).continuous.pow 2).mul hW)).integrable (by norm_num)
  have hI₂ (i) : Integrable (fun x => l⁻¹*(f i x)^2+‖gradS (f i) x‖^2) (round n) :=
    round_integrable_of_continuous ((((hf i).continuous.pow 2).const_mul l⁻¹).add
      ((contDiff_gradS (hf i)).continuous.norm.pow 2))
  rw [← integral_finsetSum _ (fun i _ => hI₁ i),← integral_finsetSum _ (fun i _ => hI₂ i)] at h
  have he₀ (x : Amb n) : (∑ i,(f i x)^2) = ‖F x‖^2 := by
    simpa only [f,Function.comp_apply,innerSL_apply_apply,Real.norm_eq_abs,sq_abs] using
      b.sum_sq_norm_inner_right (F x)
  have he₁ (x : Amb n) : (∑ i, (f i x)^2*W x) = ‖F x‖^2*W x := by
    rw [← Finset.sum_mul,he₀]
  have he₂ (x : Amb n) : (∑ i,(l⁻¹*(f i x)^2+‖gradS (f i) x‖^2)) =
      l⁻¹*‖F x‖^2+fixedSpaceGradientEnergy F x := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,he₀]
    exact congrArg (l⁻¹*‖F x‖^2+·) (fixedSpaceGradientEnergy_coordinates hF x)
  simp_rw [he₁,he₂] at h
  exact h

end YauGap.Recovery
