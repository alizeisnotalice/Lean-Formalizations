module
public import Gap.Core.Components.Identification
public import Gap.Core.Components.Scaled

/-! # First-order volume norm of the physical sum under the actual negative norm bound -/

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

/-- Each scalar component has the same constant. The cost here may be
evaluated at any larger norm scale via DualBound.shorten. -/
theorem physical_volume (c C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
      {ι : Type*} {s T r : ℝ} (S : CommonPhysicalSources hn p h s ι),
    Transport.Range S c C T → T ≤ 1 → r ∈ Ioc 0 1 → 2*(1+r)*T ≤ S.U →
    ∀ g : ℝ → Amb n → ℝ, (∀ t, ContDiff ℝ ∞ (g t)) → Measurable (Function.uncurry g) →
    (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g t x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun t => (N t)^2) (logTime T) →
    (∀ t ∈ Ioc 0 T, 0 ≤ N t ∧ DualBound (r*t) (ρ*g t) (N t)) →
    let V := Transport.projected s r T ρ g
    (∀ᵐ x ∂round n, Integrable (fun t => Transport.integrateHeat (r*t) (weighted ρ) (g t) x)
      (logTime T)) ∧ ∃ dV, VolumeHOne V dV ∧
      s^2 * (∫ x, V x^2 + ‖dV x‖^2 ∂round n) ≤ D*(∫ t,(N t)^2 ∂logTime T) := by
  obtain ⟨E,hE,hP⟩ := M15_physical c C
  refine ⟨E^2,by positivity,?_⟩
  intro n hn ρ A p h ι s T r S B hT hr hU g hg hm hs N hN hD V
  let F (t : ℝ) := ρ*g t
  have hF (t : ℝ) : ContDiff ℝ ∞ (F t) := h.1.mul (hg t)
  have hFm : Measurable (Function.uncurry F) :=
    (h.1.continuous.measurable.comp measurable_snd).mul hm
  have hFs (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n)
      (hb : x ∉ centralBand c C s S.scale t) : F t x = 0 := by
    rw [show F t x = ρ x*g t x from rfl,hs t ht x hx hb,mul_zero]
  obtain ⟨hi,_,J,hJ,hb,hp⟩ := hP n hn S B hT hr hU F hF hFm hFs N hN hD
  obtain ⟨hi',hv⟩ := summed_value hn h B.hT hr.1 hm (fun t _ => hF t) J hi hp
  obtain ⟨hSob,hEnergy⟩ := normalized_graph hJ hv s
  refine ⟨hi',_,hSob,?_⟩
  change (∫ x, V x^2 + ‖(s⁻¹ • differential J) x‖^2 ∂round n) = _ at hEnergy
  rw [hEnergy,← mul_assoc,← mul_pow,mul_inv_cancel₀ B.hs.ne',one_pow,one_mul]
  exact hb

end YauGap.Components
