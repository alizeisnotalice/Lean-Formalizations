module
public import Gap.Core.Rough.Moment

/-! # The measured heat sum for arbitrary a.e. sources -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  {Y g : ℝ → Amb n → ℝ}
  (B : Transport.Range S c C T)
open YauGap.Transport

theorem physical_at (h : SmoothPair ρ A) (g : ℝ → Amb n → ℝ) (r a : ℝ) (x : Amb n) :
    integrateHeat (r*Real.exp a) (round n) (slice (input ρ g) a) x =
      integrateHeat (r*Real.exp a) (weighted ρ) (g (Real.exp a)) x := by
  apply integral_congr_ae
  filter_upwards with l
  rw [weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards with y
  simp only [slice,input,smul_eq_mul]
  ring

include B in
theorem BorelBand.physical (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤)
    (H : Window (commonMovingHeatLevel S B.hs) T r) :
    ∀ᵐ x ∂round n,
    Integrable (fun t => integrateHeat (r*t) (weighted ρ) (Y t) x) (logTime T) ∧
    potential T r (input ρ g) x =
      ∫ t, integrateHeat (r*t) (weighted ρ) (Y t) x ∂logTime T := by
  filter_upwards [potential_eq hn H hG.input_meas (hG.square B hi)] with x hx
  have he : (fun a => integrateHeat (r*Real.exp a) (round n) (slice (input ρ g) a) x)
      =ᵐ[ticks T] (fun a => integrateHeat (r*Real.exp a) (weighted ρ) (Y (Real.exp a)) x) :=
    (ae_ticks B.hT hG.rep).mono fun a ha =>
      (physical_at h g r a x).trans (heat_congr ha _ _)
  rw [time_integrable B.hT,time_integral B.hT]
  exact ⟨hx.1.congr he,hx.2.trans (integral_congr_ae he)⟩

include B in
theorem BorelBand.dual (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤)
    (hr : r ∈ Ioc 0 1) :
    ∃ N : ℝ → ℝ, Integrable (fun a => N a^2) (ticks T) ∧
      (∀ᵐ a ∂ticks T, fits r (input ρ g) N a) ∧
      (∫ a,N a^2 ∂ticks T) = traceConstant C*s*r^(49/100:ℝ) * (sourceCost S T Y).toReal := by
  let M := traceConstant C*s*r^(49/100:ℝ)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (traceConstant_nonneg
    (B.hc.le.trans B.hcc)) B.hs.le) (Real.rpow_nonneg hr.1.le _)
  let N (a : ℝ) := Real.sqrt (M*Components.cost S (g (Real.exp a)))
  have he : (fun a => N a^2) = (fun a => M*Components.cost S (g (Real.exp a))) :=
    funext fun _ => Real.sq_sqrt (mul_nonneg hM (cost_nonneg S B.hs.le _))
  obtain ⟨h₁,h₂⟩ := hG.time_cost B hi
  refine ⟨N,?_,?_,?_⟩
  · rw [he]
    exact ((time_integrable B.hT _).mp h₁).const_mul M
  · filter_upwards [ticks_ae T,ae_ticks B.hT (hG.source B hi)] with a ha hs
    exact ⟨Real.sqrt_nonneg _,Components.M16 B ⟨Real.exp_pos _,ha⟩ hr hs⟩
  · rw [he,integral_const_mul,← h₂,time_integral B.hT]
    rfl

end YauGap.Rough
