module

public import Mathlib
public import R245.ActualPaperAudit

@[expose] public section

/-!
# Spatial derivatives in Euclidean coordinates

At aperture zero the two Gaussian convolutions are differentiated after
translation of the Schwartz input. The majorants are multiples of the
integrable kernel and its first spatial derivatives.
-/

noncomputable section

open MeasureTheory Filter Set _root_.R245
open scoped Topology
namespace PTZ.R245.Spatial

set_option maxHeartbeats 1800000

/-- Euclidean domain of the pulled back convolutions. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coordinates for the product-measure integrals. -/
abbrev toPi (d : ℕ) := (MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm

/-- Differentiate a translated Schwartz function against an integrable real weight. -/
private lemma translated {d : ℕ} (f : SchwartzMap (E d) ℂ)
    {w : HeatSpace d → ℝ} (hw : Integrable w volume) :
    Differentiable ℝ (fun x : E d => ∫ z, w z • f (x + (toPi d).symm z)) := by
  intro x
  let H (u : E d) (z : HeatSpace d) := w z • f (u + (toPi d).symm z)
  let D (u : E d) (z : HeatSpace d) := w z • fderiv ℝ f (u + (toPi d).symm z)
  have hc (u : E d) : Continuous (fun z => u + (toPi d).symm z) :=
    continuous_const.add (PiLp.continuous_toLp 2 _)
  have hm (u : E d) : AEStronglyMeasurable (H u) volume :=
    hw.aestronglyMeasurable.smul (f.continuous.comp (hc u)).aestronglyMeasurable
  have hi : Integrable (H x) volume := by
    apply (hw.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono' (hm x)
    filter_upwards with z
    simp only [H, norm_smul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
  have hdc : Continuous (fderiv ℝ f) :=
    (f.smooth 1).continuous_fderiv (by norm_num)
  have hdm : AEStronglyMeasurable (D x) volume :=
    hw.aestronglyMeasurable.smul (hdc.comp (hc x)).aestronglyMeasurable
  have hder (z : HeatSpace d) (u : E d) : HasFDerivAt (fun a => H a z) (D u z) u := by
    have h := f.differentiableAt.hasFDerivAt.comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).add_const ((toPi d).symm z))
    exact h.const_smul (w z)
  have hbound (z : HeatSpace d) (u : E d) :
      ‖D u z‖ ≤ ‖w z‖ * SchwartzMap.seminorm ℝ 0 1 f := by
    simp only [D, norm_smul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_fderiv_le_seminorm ℝ f _) (norm_nonneg _)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := D)
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall hm) hi hdm
    (Eventually.of_forall fun z u _ => hbound z u)
    (hw.norm.mul_const (SchwartzMap.seminorm ℝ 0 1 f))
    (Eventually.of_forall fun z u _ => hder z u)).differentiableAt

/-- Differentiability of the unaveraged energy and its first coordinate derivative. -/
lemma data_differentiable {d : ℕ} (f : SchwartzMap (E d) ℂ)
    {g : HeatSpace d → ℂ} (he : (fun x => f x) = g ∘ toPi d) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (heatG t g ∘ toPi d) ∧
    ∀ i, Differentiable ℝ (heatG1 t g i ∘ toPi d) := by
  have hk (x z : HeatSpace d) : heatKernel d t x (x+z) = heatKernel d t 0 z := by
    simpa only [zero_add, add_comm z x] using heatKernel_translate t (0 : HeatSpace d) z x
  have he' (x : E d) (z : HeatSpace d) : g (toPi d x + z) = f (x + (toPi d).symm z) := by
    exact (congrFun he (x + (toPi d).symm z)).symm
  have hp : Differentiable ℝ (heatP t g ∘ toPi d) := by
    have heq : heatP t g ∘ toPi d =
        fun x => ∫ z, heatKernel d t 0 z • f (x + (toPi d).symm z) := by
      funext x
      rw [Function.comp_apply, heatP, if_neg ht.ne',
        ← integral_add_left_eq_self (f := fun y => (heatKernel d t (toPi d x) y : ℂ) * g y)
          (μ := volume) (toPi d x)]
      apply integral_congr_ae
      filter_upwards with z
      rw [hk, he', Complex.real_smul]
    rw [heq]
    exact translated f (heatKernel_integrable _ _ ht)
  have hgrad (i : Fin d) : Differentiable ℝ (heatGrad t g i ∘ toPi d) := by
    have hi : Integrable (heatDK t i 0) volume := by
      have hm : Measurable (heatDK t i 0) := by unfold heatDK heatKernel heat1; fun_prop
      apply ((heatKernel_integrable (2*t) 0 (by positivity)).const_mul
        (heatDKEnvelope d t)).mono' hm.aestronglyMeasurable
      filter_upwards with z
      exact heatDK_wider_bound t ht i 0 z
    have heq : heatGrad t g i ∘ toPi d =
        fun x => ∫ z, heatDK t i 0 z • f (x + (toPi d).symm z) := by
      funext x
      change (∫ y, (heatDK t i (toPi d x) y : ℂ) * g y) = _
      rw [← integral_add_left_eq_self (f := fun y => (heatDK t i (toPi d x) y : ℂ) * g y)
        (μ := volume) (toPi d x)]
      apply integral_congr_ae
      filter_upwards with z
      simp only [heatDK, hk, he', Pi.add_apply, Pi.zero_apply, add_sub_cancel_left,
        sub_zero, Complex.real_smul]
    rw [heq]
    exact translated f hi
  exact ⟨hp.norm_sq ℝ, fun i => (hp.inner ℝ (hgrad i)).const_mul 2⟩

/-- The Fréchet differential applied to a basis vector agrees with the line derivative. -/
lemma line {d : ℕ} {g : HeatSpace d → ℝ} (hg : Differentiable ℝ (g ∘ toPi d))
    (x : E d) (i : Fin d) {a : ℝ}
    (h : HasDerivAt (fun s => g (coordLine (toPi d x) i s)) a 0) :
    fderiv ℝ (g ∘ toPi d) x (EuclideanSpace.single i 1) = a := by
  let v : E d := EuclideanSpace.single i 1
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have he (s : ℝ) : toPi d (x + s • v) = coordLine (toPi d x) i s := by
    funext j
    change x j + s * v j = x j + (if j = i then s else 0)
    by_cases hj : j = i <;> simp [v, EuclideanSpace.single, PiLp.single_apply, hj]
  have H := (hg x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  simp only [Function.comp_def, he] at H
  exact H.unique h

end PTZ.R245.Spatial
end
