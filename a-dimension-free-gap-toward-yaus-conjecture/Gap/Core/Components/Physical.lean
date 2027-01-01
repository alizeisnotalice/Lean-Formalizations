module
public import Gap.Core.Components.Sobolev
public import Gap.Core.Components.Result
public import Gap.Core.Components.LogTime

/-! # Scalar estimates before and after summation in physical time -/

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
/-- The physical common scale, using the paper's positive time variable throughout. -/
theorem M15_physical (c C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {ι : Type*} {s T r : ℝ} (S : CommonPhysicalSources hn p h s ι),
    Transport.Range S c C T → T ≤ 1 → r ∈ Ioc 0 1 → 2*(1+r)*T ≤ S.U →
    ∀ F : ℝ → Amb n → ℝ, (∀ t, ContDiff ℝ ∞ (F t)) → Measurable (Function.uncurry F) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → F t x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun t => (N t)^2) (logTime T) →
    (∀ t ∈ Ioc 0 T, 0 ≤ N t ∧ DualBound (r*t) (F t) (N t)) →
    let U t := primitive hn (r*t) (F t)
    let Z t := valueJet (U t)
    Integrable (fun t => scalarFirstEnergy (r*t) (U t)) (logTime T) ∧
    (∫ t, scalarFirstEnergy (r*t) (U t) ∂logTime T) ≤ 9*(∫ t,(N t)^2 ∂logTime T) ∧
    ∃ J : JetLp n, J ∈ graph n ∧
      ‖J‖^2 ≤ D^2*(∫ t,(N t)^2 ∂logTime T) ∧
      ∀ W : JetLp n,
        ⟪J,W⟫_ℝ = ∫ t,∫ x,⟪Z t x,W x⟫_ℝ ∂round n ∂logTime T := by
  obtain ⟨D,hD,hD'⟩ := M15_scalar (radius_nonneg c C)
  refine ⟨D,hD,?_⟩
  intro n hn ρ A p h ι s T r S B hT hr hU F hF hm hSupp N hN hDual U Z
  let V := commonMovingHeatLevel S B.hs
  have hM : Measurable (Function.uncurry (fun a => F (Real.exp a))) :=
    hm.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hS (a : ℝ) (ha : Real.exp a ≤ T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n)
      (hh : radius c C < |V.level (Real.exp a) x|) : F (Real.exp a) x = 0 :=
    hSupp _ ⟨Real.exp_pos _,ha⟩ x hx (fun hB => not_lt_of_ge (support_radius B hB) hh)
  rw [time_integrable B.hT, time_integral B.hT, time_integral B.hT]
  obtain ⟨hi,he,J,hJ,hBound,hPair⟩ := hD' n hn V T B.hT hT r hr.1 hr.2 hU
    (fun a => F (Real.exp a)) (fun a => hF _) hM hS (fun a => N (Real.exp a))
    ((time_integrable B.hT _).mp hN) (fun a ha => hDual _ ⟨Real.exp_pos _,ha⟩)
  refine ⟨hi,he,J,hJ,?_,?_⟩
  · have hb := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hb
  · intro W
    rw [time_integral B.hT]
    exact hPair W

end YauGap.Components
