module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace YauGap.Selection

universe u v

variable {S : Type v} {X Y : Type u} [TopologicalSpace S] [CompactSpace S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option backward.isDefEq.respectTransparency false in
/-- Continuous operator fields act pointwise on continuous functions. -/
def continuousOperatorField :
    C(S, X →L[ℝ] Y) →L[ℝ] C(S, X) →L[ℝ] C(S, Y) :=
  let A : C(S, X →L[ℝ] Y) →ₗ[ℝ] C(S, X) →ₗ[ℝ] C(S, Y) :=
    { toFun := fun T =>
        { toFun := fun f => ⟨fun s => T s (f s), T.continuous.clm_apply f.continuous⟩
          map_add' := fun f g => ContinuousMap.ext fun s => (T s).map_add _ _
          map_smul' := fun c f => ContinuousMap.ext fun s => (T s).map_smul _ _ }
      map_add' := fun T U => LinearMap.ext fun f => ContinuousMap.ext fun s => rfl
      map_smul' := fun c T => LinearMap.ext fun f => ContinuousMap.ext fun s => rfl }
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (E := C(S, X →L[ℝ] Y)) (F := C(S, X)) (G := C(S, Y)) A 1 (fun T f => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    change ‖T s (f s)‖ ≤ ‖T‖ * ‖f‖
    have hT : 0 ≤ ‖T‖ := norm_nonneg T
    exact ((T s).le_opNorm (f s)).trans (mul_le_mul
      (T.norm_coe_le_norm s) (f.norm_coe_le_norm s) (norm_nonneg (f s)) hT))

theorem continuousOperatorField_apply
    (T : C(S, X →L[ℝ] Y)) (f : C(S, X)) (s : S) :
    continuousOperatorField T f s = T s (f s) := rfl

/-- Smooth scalar and vector functions act by superposition on the
supremum-norm space of continuous functions on any compact site. -/
def continuousSuperposition {F : X → Y} (hF : Continuous F) (f : C(S, X)) : C(S, Y) :=
  ⟨F ∘ f, hF.comp f.continuous⟩

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_continuousSuperposition [ProperSpace X] {F : X → Y}
    (hF : ContDiff ℝ 1 F) (f : C(S, X)) :
    HasFDerivAt (continuousSuperposition hF.continuous)
      (continuousOperatorField (continuousSuperposition (hF.continuous_fderiv (by norm_num)) f)) f := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let D := fderiv ℝ F
  let B := closedBall (0 : X) (‖f‖ + 1)
  have hCD : Continuous D := hF.continuous_fderiv (by norm_num)
  have hU : UniformContinuousOn D B := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
    hCD.continuousOn
  obtain ⟨d, hd, hD⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  let e := min 1 (d / 2)
  have he : 0 < e := lt_min zero_lt_one (by linarith)
  filter_upwards [Metric.ball_mem_nhds f he] with g hg
  have hgf : ‖g - f‖ < e := by simpa only [mem_ball, dist_eq_norm] using hg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  simp only [sub_apply, continuousOperatorField_apply]
  change ‖F (g s) - F (f s) - D (f s) (g s - f s)‖ ≤ ε * ‖g - f‖
  let K := closedBall (f s) e
  have hfK : f s ∈ K := mem_closedBall_self he.le
  have hgfPoint : ‖g s - f s‖ ≤ ‖g - f‖ := (g - f).norm_coe_le_norm s
  have hgK : g s ∈ K := by
    rw [show K = closedBall (f s) e from rfl, mem_closedBall, dist_eq_norm]
    exact hgfPoint.trans hgf.le
  have hKB : K ⊆ B := by
    intro z hz
    have hz' : ‖z - f s‖ ≤ e := by simpa only [K, mem_closedBall, dist_eq_norm] using hz
    rw [show B = closedBall (0 : X) (‖f‖+1) from rfl, mem_closedBall, dist_zero_right]
    calc
      ‖z‖ ≤ ‖z-f s‖ + ‖f s‖ := by simpa only [sub_add_cancel] using norm_add_le (z-f s) (f s)
      _ ≤ e + ‖f‖ := add_le_add hz' (f.norm_coe_le_norm s)
      _ ≤ ‖f‖ + 1 := by linarith only [min_le_left 1 (d/2)]
  have hder (z : X) : HasFDerivWithinAt (fun u => F u - D (f s) u)
      (D z - D (f s)) K z :=
    ((hF.differentiable (by norm_num) z).hasFDerivAt.sub (D (f s)).hasFDerivAt).hasFDerivWithinAt
  have hbound (z : X) (hz : z ∈ K) : ‖D z - D (f s)‖ ≤ ε := by
    have hz' : dist z (f s) ≤ e := hz
    have hzd : dist z (f s) < d := hz'.trans_lt ((min_le_right 1 (d/2)).trans_lt (by linarith))
    exact (by simpa only [dist_eq_norm] using hD z (hKB hz) (f s) (hKB hfK) hzd :
      ‖D z - D (f s)‖ < ε).le
  have hM := (convex_closedBall (f s) e).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => hder z) hbound hfK hgK
  have hAlg : F (g s) - D (f s) (g s) - (F (f s) - D (f s) (f s)) =
      F (g s) - F (f s) - D (f s) (g s-f s) := by rw [map_sub]; abel
  rw [hAlg] at hM
  exact hM.trans (mul_le_mul_of_nonneg_left hgfPoint hε.le)

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_continuousSuperposition [ProperSpace X] {F : X → Y} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (continuousSuperposition (S := S) hF.continuous) := by
  have aux (k : ℕ) : ∀ {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {G : X → Z}, (hG : ContDiff ℝ ∞ G) →
        ContDiff ℝ k (continuousSuperposition (S := S) hG.continuous) := by
    intro Z _ _ G hG
    induction k generalizing Z with
    | zero =>
        apply contDiff_zero.mpr
        have hDiff : Differentiable ℝ (continuousSuperposition (S := S) hG.continuous) :=
          fun f => (hasFDerivAt_continuousSuperposition (hG.of_le (by simp)) f).differentiableAt
        exact hDiff.continuous
    | succ k ih =>
        have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
        have hDiff (f : C(S, X)) := hasFDerivAt_continuousSuperposition (hG.of_le (by simp)) f
        rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
        refine ⟨fun f => (hDiff f).differentiableAt, by simp, ?_⟩
        have he : fderiv ℝ (continuousSuperposition (S := S) hG.continuous) =
            continuousOperatorField ∘ continuousSuperposition hD.continuous :=
          funext fun f => (hDiff f).fderiv
        rw [he]
        exact (ContinuousLinearMap.contDiff (𝕜 := ℝ)
          (E := C(S, X →L[ℝ] Z)) (F := C(S, X) →L[ℝ] C(S, Z)) continuousOperatorField).comp
          (ih hD)
  exact contDiff_infty.mpr (fun k => aux k hF)

end YauGap.Selection
