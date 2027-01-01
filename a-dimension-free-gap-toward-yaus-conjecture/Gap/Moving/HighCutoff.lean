module

public import Gap.Moving.ActualLogScale
public import Gap.Moving.ObstacleComparison

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace YauGap.Moving

/-- The high part omitted from the early heat primitive; its support lies
above the precise threshold (v_t/s=t^{-18}). -/
def highMovingCutoff {n : ℕ} (s t : ℝ) (v : Amb n → ℝ) (x : Amb n) : ℝ :=
  Real.smoothTransition (Real.log (v x)-Real.log s+18*Real.log t)

theorem highMovingCutoff_mem_Icc {n : ℕ} (s t : ℝ) (v : Amb n → ℝ) (x : Amb n) :
    highMovingCutoff s t v x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem high_moving_level_nonpos {s t V : ℝ} (hs : 0 < s) (ht : 0 < t) (hV : 0 < V)
    (hLow : V/s ≤ (t^18)⁻¹) : Real.log V-Real.log s+18*Real.log t ≤ 0 := by
  have h := Real.log_le_log (div_pos hV hs) hLow
  rw [Real.log_div hV.ne' hs.ne',Real.log_inv,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

/-- The high cutoff and its gradient vanish at every lower level,
including the amplitude boundary. -/
theorem highMovingCutoff_low {n : ℕ} {s t : ℝ} {v : Amb n → ℝ} {x : Amb n}
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v x) (hvd : DifferentiableAt ℝ v x)
    (hLow : v x/s ≤ (t^18)⁻¹) :
    highMovingCutoff s t v x = 0 ∧ gradS (highMovingCutoff s t v) x = 0 := by
  let g := fun y => Real.log (v y)-Real.log s+18*Real.log t
  have hnon : g x ≤ 0 := high_moving_level_nonpos hs ht hv hLow
  have hg : DifferentiableAt ℝ g x := ((hvd.log hv.ne').sub_const _).add_const _
  have hMin : IsLocalMin Real.smoothTransition (g x) := Filter.Eventually.of_forall (fun r => by
    rw [Real.smoothTransition.zero_of_nonpos hnon]
    exact Real.smoothTransition.nonneg r)
  have hDer := hMin.deriv_eq_zero
  have hOne : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : DifferentiableAt ℝ Real.smoothTransition (g x) := hOne.differentiable one_ne_zero (g x)
  have hDer' := (hS.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt).fderiv
  refine ⟨Real.smoothTransition.zero_of_nonpos hnon,?_⟩
  change gradS (Real.smoothTransition ∘ g) x = 0
  unfold gradS gradient
  rw [hDer',hDer,zero_smul,map_zero,map_zero]

/-- On the true moving level the high cutoff has the same uniform scale
for its spatial derivative as the logarithm of the moving weight. -/
theorem actual_highMovingCutoff_grad {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    ‖gradS (highMovingCutoff s t v) x‖ ≤ (68*(D:ℝ))/Real.sqrt t := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let l := Real.log ∘ v
  let g := fun y => l y-Real.log s+18*Real.log t
  have hL := actual_moving_log_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx
  have hV := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) hx).2.2.1 x
  have hl : DifferentiableAt ℝ l x := hV.log hL.1.ne'
  have hg : HasFDerivAt g (fderiv ℝ l x) x := (hl.hasFDerivAt.sub_const _).add_const _
  have hOne : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : DifferentiableAt ℝ Real.smoothTransition (g x) := hOne.differentiable one_ne_zero (g x)
  have hEq : gradS (highMovingCutoff s t v) x =
      (deriv Real.smoothTransition (g x)) • gradS l x := by
    change gradS (Real.smoothTransition ∘ g) x = _
    unfold gradS gradient
    rw [(hS.hasDerivAt.comp_hasFDerivAt x hg).fderiv,map_smul,map_smul]
  have hB := norm_deriv_le_of_lipschitz (x₀ := g x) hD
  change ‖gradS (highMovingCutoff s t v) x‖ ≤ 68*(D:ℝ)/Real.sqrt t
  rw [hEq,norm_smul]
  exact (mul_le_mul hB hL.2.2.1 (norm_nonneg _) D.coe_nonneg).trans_eq (by ring)

end YauGap.Moving
