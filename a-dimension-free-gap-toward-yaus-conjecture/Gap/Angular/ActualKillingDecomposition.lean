module

public import Gap.Angular.ActualAngleComparison
public import Gap.Angular.KillingDecomposition
public import Gap.Angular.IntegratedNormalScore

open MeasureTheory InnerProductSpace Set NormedSpace
open scoped RealInnerProductSpace ContDiff TensorProduct

@[expose] public section

namespace YauGap.Heat

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ} {t : ℝ} {x : Amb n}

theorem kernel_simultaneous_rotation (t : ℝ) (g : RoundRotationGroup n) (x y : Amb n) :
    kernel n t ((g : End n) x) ((g : End n) y) = kernel n t x y := by
  let I := Unitary.linearIsometryEquiv g
  change kernel n t (I x) (I y) = _
  simp only [kernel,coord_eq,I.inner_map_map]

theorem kernel_partial_Killing (hn : 0 < n) (ht : 0 < t) (x y u v : Amb n) :
    fderiv ℝ (fun a ↦ kernel n t a y) x (planeKilling u v x) =
      -fderiv ℝ (kernel n t x) y (planeKilling u v y) := by
  refine kernel_partials_Killing_antisymmetry (Function.uncurry (kernel n t)) x y u v
    ((kernel_smooth hn ht).differentiable (by simp) _) ?_
  intro s
  exact kernel_simultaneous_rotation t (coordinateRotation u v s) x y

noncomputable def stressedHeat (n : ℕ) (τ : Measure (Amb n)) (F : Amb n → ℝ)
    (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y * F y ∂τ

theorem hasFDerivAt_stressedHeat (hn : 0 < n) {τ : Measure (Amb n)} {A : Amb n → End n}
    (h : IsStress τ A) (ht : 0 < t) {F : Amb n → ℝ} (hF : Continuous F) (x : Amb n) :
    HasFDerivAt (stressedHeat n τ F t)
      (∫ y, F y • fderiv ℝ (fun a ↦ kernel n t a y) x ∂τ) x := by
  have := h.1
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have ha : ∀ᵐ y ∂τ, y ∈ S := h.2.1.mono (fun y hy ↦ by
    simpa [S, Metric.mem_sphere, dist_zero_right] using hy)
  have hc : ContDiffOn ℝ 1 (Function.uncurry (kernel n t)) (univ ×ˢ S) :=
    ((kernel_smooth hn ht).of_le (by simp)).contDiffOn
  have hd := hasFDerivAt_weighted_integral_compact_support τ
    (isCompact_sphere (0 : Amb n) _) ha isOpen_univ hc (h.integrable hF) (mem_univ x)
  convert hd using 1
  funext z
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ mul_comm _ _))

theorem kernel_partial_first_integrable (hn : 0 < n) {τ : Measure (Amb n)} {A : Amb n → End n}
    (h : IsStress τ A) (ht : 0 < t) {F : Amb n → ℝ} (hF : Continuous F) (x : Amb n) :
    Integrable (fun y ↦ F y • fderiv ℝ (fun a ↦ kernel n t a y) x) τ := by
  have := h.1
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have ha : ∀ᵐ y ∂τ, y ∈ S := h.2.1.mono (fun y hy ↦ by
    simpa [S, Metric.mem_sphere, dist_zero_right] using hy)
  have hK : ContDiffOn ℝ 1 (Function.uncurry (kernel n t)) (univ ×ˢ S) :=
    ((kernel_smooth hn ht).of_le (by simp)).contDiffOn
  have hDAll : ContinuousOn (Function.uncurry (fun r y ↦ fderiv ℝ (fun r' ↦ kernel n t r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  exact integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
    ha (hDAll.uncurry_left x (mem_univ x)) (h.integrable hF)

/-- Every true Killing component of the differentiated stressed heat is the
tangential gradient term minus the normal-score term. -/
theorem stressedHeat_Killing (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (ht : 0 < t) {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F)
    (x u v : Amb n) :
    fderiv ℝ (stressedHeat n (weighted ρ) F t) x (planeKilling u v x) =
      (∫ y, kernel n t x y * fderiv ℝ F y (A y (planeKilling u v y)) ∂weighted ρ) -
      ∫ y, F y * fderiv ℝ (kernel n t x) y (complement A y (planeKilling u v y)) ∂weighted ρ := by
  have hs : IsStress (weighted ρ) A := h.2.2.1
  let K := kernel n t x
  let W := planeKilling u v
  have hK := kernel_slice hn ht x
  have hW : Continuous (fun y ↦ W y) := W.continuous
  have hIA : Continuous (fun y ↦ A y (W y)) := h.2.1.continuous.clm_apply hW
  have hIB : Continuous (fun y ↦ complement A y (W y)) := (continuous_complement h.2.1.continuous).clm_apply hW
  have hiF : Integrable (fun y ↦ K y * fderiv ℝ F y (A y (W y))) (weighted ρ) :=
    hs.integrable (hK.continuous.mul ((hF.continuous_fderiv (by simp)).clm_apply hIA))
  have hiK : Integrable (fun y ↦ F y * fderiv ℝ K y (A y (W y))) (weighted ρ) :=
    hs.integrable (hF.continuous.mul ((hK.continuous_fderiv (by simp)).clm_apply hIA))
  have hiN : Integrable (fun y ↦ F y * fderiv ℝ K y (complement A y (W y))) (weighted ρ) :=
    hs.integrable (hF.continuous.mul ((hK.continuous_fderiv (by simp)).clm_apply hIB))
  refine KillingDecomposition_component hs u v hF hK hiF hiK hiN _ ?_
  rw [(hasFDerivAt_stressedHeat hn hs ht hF.continuous x).fderiv]
  let ev := ContinuousLinearMap.apply ℝ ℝ (W x)
  change ev (∫ y, F y • fderiv ℝ (fun a ↦ kernel n t a y) x ∂weighted ρ) = _
  rw [← ev.integral_comp_comm (kernel_partial_first_integrable hn hs ht hF.continuous x), ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ by
    change ev (F y • fderiv ℝ (fun a ↦ kernel n t a y) x) = -(F y * fderiv ℝ K y (W y))
    rw [map_smul]
    change F y * fderiv ℝ (fun a ↦ kernel n t a y) x (W x) = -(F y * fderiv ℝ K y (W y))
    rw [kernel_partial_Killing hn ht x y u v]
    exact mul_neg _ _)

end YauGap.Heat
