module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A uniform small quadratic remainder for a twice differentiable probe -/

@[expose] public noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace YauGap.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second Taylor jet at a fixed point. -/
def quadraticJet (f : E → ℝ) (a y : E) : ℝ :=
  f a + fderiv ℝ f a (y-a) + (1/2 : ℝ) * fderiv ℝ (fderiv ℝ f) a (y-a) (y-a)

theorem quadraticJet_derivative {f : E → ℝ} {a : E}
    (hf : ContDiff ℝ 2 f) (y : E) :
    HasFDerivAt (quadraticJet f a)
      (fderiv ℝ f a + fderiv ℝ (fderiv ℝ f) a (y-a)) y := by
  let A := fderiv ℝ f a
  let B := fderiv ℝ (fderiv ℝ f) a
  have hBS : ∀ u v, B u v = B v u := fun u v => (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hI : HasFDerivAt (fun z : E => z-a) (ContinuousLinearMap.id ℝ E) y := by
    have hh := (hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const a y)
    change HasFDerivAt (fun z : E => z-a) (ContinuousLinearMap.id ℝ E - 0) y at hh
    rwa [sub_zero] at hh
  have hD := A.hasFDerivAt.comp y hI
  have hE := (B.hasFDerivAt.comp y hI).clm_apply hI
  have hQ := ((hasFDerivAt_const (f a) y).add hD).add (hE.const_smul (1/2 : ℝ))
  change HasFDerivAt (quadraticJet f a) _ y at hQ
  convert hQ using 1
  apply ContinuousLinearMap.ext
  intro u
  change A u + B (y-a) u = 0 + A u + (1/2 : ℝ) * (B (y-a) u + B u (y-a))
  rw [hBS u (y-a)]
  ring

/-- The Taylor remainder divided by squared distance tends to zero. In
particular the estimate is uniform over all directions on a small ball. -/
theorem quadraticJet_remainder {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, ‖y-a‖ < δ → |f y - quadraticJet f a y| ≤ ε * ‖y-a‖ ^ 2 := by
  let R := fun y => f y - quadraticJet f a y
  let A := fderiv ℝ f a
  let B := fderiv ℝ (fderiv ℝ f) a
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have ho := ((hD.differentiable (by norm_num) a).hasFDerivAt).isLittleO.bound hε
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp (show {y : E |
      ‖fderiv ℝ f y - A - B (y-a)‖ ≤ ε * ‖y-a‖} ∈ 𝓝 a from ho)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  let S := closedBall a ‖y-a‖
  have hS : Convex ℝ S := convex_closedBall a _
  have ha : a ∈ S := mem_closedBall_self (norm_nonneg _)
  have hyS : y ∈ S := le_of_eq (dist_eq_norm _ _)
  have hRAt (z : E) : HasFDerivAt R
      (fderiv ℝ f z - (A + B (z-a))) z :=
    ((hf.differentiable (by norm_num) z).hasFDerivAt).sub (quadraticJet_derivative hf z)
  have hBound (z : E) (hz : z ∈ S) : ‖fderiv ℝ R z‖ ≤ ε * ‖y-a‖ := by
    have hz' : ‖z-a‖ ≤ ‖y-a‖ := by simpa only [S,mem_closedBall,dist_eq_norm] using hz
    have hn : z ∈ ball a δ := by rw [mem_ball,dist_eq_norm]; exact hz'.trans_lt hy
    have h := hNear hn
    change ‖fderiv ℝ f z - A - B (z-a)‖ ≤ ε * ‖z-a‖ at h
    rw [(hRAt z).fderiv, ← sub_sub]
    exact h.trans (mul_le_mul_of_nonneg_left hz' hε.le)
  have hL := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hRAt z).differentiableAt) hBound hS ha hyS
  have h0 : R a = 0 := by simp [R,quadraticJet]
  rw [h0,sub_zero,Real.norm_eq_abs, mul_assoc, ← pow_two] at hL
  exact hL

theorem quadraticJet_comp_second_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {a : E} {γ v : ℝ → E} {w : E} (ha : γ 0 = a)
    (hγ : ∀ t, HasDerivAt γ (v t) t) (hv : HasDerivAt v w 0) :
    deriv (deriv (quadraticJet f a ∘ γ)) 0 = deriv (deriv (f ∘ γ)) 0 := by
  let A := fderiv ℝ f a
  let B := fderiv ℝ (fderiv ℝ f) a
  let Q := quadraticJet f a
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDAt : HasFDerivAt (fderiv ℝ f) B (γ 0) := by
    rw [ha]
    exact (hD.differentiable (by norm_num) a).hasFDerivAt
  have hQe : fderiv ℝ Q = fun y => A + B (y-a) :=
    funext fun y => (quadraticJet_derivative hf y).fderiv
  have hQAt : HasFDerivAt (fderiv ℝ Q) B (γ 0) := by
    rw [hQe]
    have hI : HasFDerivAt (fun y : E => y-a) (ContinuousLinearMap.id ℝ E) (γ 0) := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) (γ 0)).sub (hasFDerivAt_const a (γ 0))
      change HasFDerivAt (fun y : E => y-a) (ContinuousLinearMap.id ℝ E - 0) (γ 0) at h
      rwa [sub_zero] at h
    have h := (B.hasFDerivAt.comp (γ 0) hI).const_add A
    rwa [ContinuousLinearMap.comp_id] at h
  have hFirstF : deriv (f ∘ γ) = fun t => fderiv ℝ f (γ t) (v t) := by
    funext t
    exact (((hf.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  have hFirstQ : deriv (Q ∘ γ) = fun t => fderiv ℝ Q (γ t) (v t) := by
    funext t
    exact ((((quadraticJet_derivative hf (γ t)).differentiableAt).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  have hDDf := (hDAt.comp_hasDerivAt 0 (hγ 0)).clm_apply hv
  have hDDq := (hQAt.comp_hasDerivAt 0 (hγ 0)).clm_apply hv
  change HasDerivAt (fun t => fderiv ℝ f (γ t) (v t))
    (B (v 0) (v 0) + fderiv ℝ f (γ 0) w) 0 at hDDf
  change HasDerivAt (fun t => fderiv ℝ Q (γ t) (v t))
    (B (v 0) (v 0) + fderiv ℝ Q (γ 0) w) 0 at hDDq
  rw [show quadraticJet f a = Q from rfl,hFirstQ,hFirstF,hDDf.deriv,hDDq.deriv,hQe,ha]
  dsimp only
  rw [sub_self,map_zero,add_zero]

end YauGap.Geometry
