module
public import Gap.Core.Components.Trace
public import Gap.Core.Components.Density
public import Gap.Geometry.LocalScalarChargeCost

/-! # The localized scalar dual for the physical common weight -/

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
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  (B : Transport.Range S c C T)

include B in
theorem restricted_density (ht : t ∈ Ioc 0 T) (hw : Density S W) :
    ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W (centralBand c C s S.scale t))
        ≤ 24*C*Real.exp 1935000*(s/t)*(t/l)^(51/100 : ℝ) := by
  rw [hw.restrict _ (Transport.band_measurable S B.hs.le c C t)]
  have hC := B.hc.trans_le B.hcc
  intro l hl hl' y hy
  simp_rw [fun x => kernel_symm l x y]
  apply (S.restricted_band_heat B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2
    ⟨hl,hl'⟩ hy).trans
  have hs := B.hs
  have ht₀ := ht.1
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num))))


structure Source (S : CommonPhysicalSources hn p h s ι) (c C t : ℝ) (g : Amb n → ℝ) : Prop where
  meas : Measurable g
  supp : ∀ x, ‖x‖ = Real.sqrt n → x ∉ centralBand c C s S.scale t → g x = 0
  zero : ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g x = 0
  budget : Integrable (fun x => g x^2/S.weight x) (weighted ρ)

include B in
theorem M16 (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) (hg : Source S c C t g) :
    DualBound (r*t) (ρ*g) (Real.sqrt (traceConstant C*s*r^(49/100 : ℝ)*cost S g)) := by
  obtain ⟨W,hw⟩ := density_exists S B.hs.le
  rw [hw.cost_eq]
  have hI := Transport.band_measurable S B.hs.le c C t
  have hC := B.hc.trans_le B.hcc
  exact local_scalar_source_dual hn h hI hw.meas hg.meas hw.pos
    (h.2.2.1.2.1.mono hg.supp)
    (ae_restrict_of_ae ((hg.zero.and hw.eq).mono fun x hx hx₀ => hx.1 (hx.2.symm.trans hx₀)))
    (hg.budget.congr (hw.eq.mono fun x hx => congrArg (fun a => g x^2/a) hx.symm))
    hw.int.integrableOn (D := 24*C*Real.exp 1935000) (by positivity) B.hs ht.1 hr.1 hr.2
    (restricted_density B ht hw)

end YauGap.Components
