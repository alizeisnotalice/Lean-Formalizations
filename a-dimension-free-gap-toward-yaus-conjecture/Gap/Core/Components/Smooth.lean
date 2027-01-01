module
public import Gap.Core.Components.Volume
public import Gap.Core.Components.M16

/-! # Dimension-free first-order bound for a physical scalar heat primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison

theorem M20_smooth (c C : ℝ) (hc : 0 < c) (hC : c ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {ι : Type*} {s T r : ℝ} (S : CommonPhysicalSources hn p h s ι),
    Transport.Range S c C T → T ≤ 1 → r ∈ Ioc 0 1 → 2*(1+r)*T ≤ S.U →
    ∀ g : ℝ → Amb n → ℝ, (∀ t, ContDiff ℝ ∞ (g t)) → Measurable (Function.uncurry g) →
    (∀ t ∈ Ioc 0 T, Source S c C t (g t)) →
    Integrable (fun t => cost S (g t)) (logTime T) →
    let V := Transport.projected s r T ρ g
    ∃ dV, VolumeHOne V dV ∧
      s * (∫ x, V x^2 + ‖dV x‖^2 ∂round n) ≤
        D*r^(49/100:ℝ)*(∫ t,cost S (g t) ∂logTime T) := by
  obtain ⟨E,hE,hV⟩ := physical_volume c C
  have hC' := hc.trans_le hC
  have htc := traceConstant_nonneg hC'.le
  refine ⟨1+E*traceConstant C,by positivity,?_⟩
  intro n hn ρ A p h ι s T r S B hT hr hU g hg hm hS hi V
  let R := traceConstant C*s*r^(49/100:ℝ)
  have hs := B.hs
  have hr' := hr.1
  have hR : 0 ≤ R := by unfold R; positivity
  let N (t : ℝ) := Real.sqrt (R*cost S (g t))
  have hn₂ : (fun t => (N t)^2) = (fun t => R*cost S (g t)) :=
    funext fun t => Real.sq_sqrt (mul_nonneg hR (cost_nonneg S hs.le _))
  have hN : Integrable (fun t => (N t)^2) (logTime T) := hn₂.symm ▸ hi.const_mul R
  obtain ⟨dV,hSob,hEnergy⟩ := (hV n hn S B hT hr hU g hg hm (fun t ht => (hS t ht).supp)
    N hN (fun t ht => ⟨Real.sqrt_nonneg _, M16 B ht hr (hS t ht)⟩)).2
  refine ⟨dV,hSob,?_⟩
  rw [hn₂,integral_const_mul] at hEnergy
  have hc₀ : 0 ≤ ∫ t,cost S (g t) ∂logTime T :=
    integral_nonneg fun t => cost_nonneg S hs.le (g t)
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [← mul_assoc,← sq]
  apply hEnergy.trans
  unfold R
  linarith only [mul_nonneg hs.le (mul_nonneg
    (Real.rpow_nonneg hr'.le (49/100:ℝ)) hc₀)]

end YauGap.Components
