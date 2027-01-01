module

public import Gap.Moving.ActualScaleJointDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap InnerProductSpace Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry

namespace YauGap.Moving

/-- Spatial gradient of the actual jointly differentiable scale, viewed
as the spatial block of its full first derivative. -/
def movingScaleSpaceJet {n : ℕ} (v : ℝ → Amb n → ℝ) (z : ℝ × Amb n) : Amb n :=
  let D := fderiv ℝ (fun r : ℝ × Amb n => v r.1 r.2) z
  let J := D.comp (inr ℝ ℝ (Amb n))
  proj z.2 ((toDual ℝ (Amb n)).symm J)

def movingScaleTimeJet {n : ℕ} (v : ℝ → Amb n → ℝ) (z : ℝ × Amb n) : ℝ :=
  fderiv ℝ (fun r : ℝ × Amb n => v r.1 r.2) z (1,0)

theorem movingScaleSpaceJet_measurable {n : ℕ} (v : ℝ → Amb n → ℝ) :
    Measurable (movingScaleSpaceJet v) := by
  let B := fun D : (ℝ × Amb n) →L[ℝ] ℝ => (toDual ℝ (Amb n)).symm (D.comp (inr ℝ ℝ (Amb n)))
  have hB : Continuous B := (toDual ℝ (Amb n)).symm.continuous.comp
    (Continuous.clm_comp continuous_id continuous_const)
  have hD : Measurable (fun z : ℝ × Amb n => fderiv ℝ (fun r : ℝ × Amb n => v r.1 r.2) z) :=
    measurable_fderiv ℝ _
  have h := (continuous_proj.comp continuous_snd : Continuous (fun z : ℝ × Amb n => proj z.2)).measurable
  exact (show Continuous (fun z : End n × Amb n => z.1 z.2) from
    continuous_fst.clm_apply continuous_snd).measurable.comp
      (h.prodMk (hB.measurable.comp hD))

theorem movingScaleTimeJet_measurable {n : ℕ} (v : ℝ → Amb n → ℝ) :
    Measurable (movingScaleTimeJet v) := measurable_fderiv_apply_const ℝ _ (1,0)

theorem actual_movingScale_joint_jets {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t < ε^2/32) (x : Amb n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    movingScaleSpaceJet v (t,x) = gradS (v t) x ∧
      movingScaleTimeJet v (t,x) = deriv (fun l => v l x) t := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let F := fun z : ℝ × Amb n => v z.1 z.2
  let D := fderiv ℝ F (t,x)
  have h := actual_moving_scale_strict_joint_derivative hn p pair (b := b) hs hε hM u q hq hu ht htU x
  have hSwap : DifferentiableAt ℝ (Prod.swap : ℝ × Amb n → Amb n × ℝ) (t,x) :=
    differentiableAt_snd.prodMk differentiableAt_fst
  have hDiff : DifferentiableAt ℝ (fun r : Amb n × ℝ => v r.2 r.1) (x,t) := h.hasFDerivAt.differentiableAt
  have hD₀ := hDiff.comp (t,x) hSwap
  change DifferentiableAt ℝ F (t,x) at hD₀
  have hD : HasFDerivAt F D (t,x) := hD₀.hasFDerivAt
  have hRight : HasFDerivAt (fun y : Amb n => (t,y)) (inr ℝ ℝ (Amb n)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hLeft : HasFDerivAt (fun r : ℝ => (r,x)) (inl ℝ ℝ (Amb n)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hS := (hD.comp x hRight).fderiv
  have hT := (hD.comp t hLeft).fderiv
  change fderiv ℝ (v t) x = D.comp (inr ℝ ℝ (Amb n)) at hS
  change fderiv ℝ (fun l => v l x) t = D.comp (inl ℝ ℝ (Amb n)) at hT
  change movingScaleSpaceJet v (t,x) = _ ∧ movingScaleTimeJet v (t,x) = _
  constructor
  · unfold movingScaleSpaceJet gradS gradient
    rw [hS]
  · rw [← fderiv_apply_one_eq_deriv,hT]
    rfl

end YauGap.Moving
