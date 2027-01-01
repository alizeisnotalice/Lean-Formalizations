module
public import Gap.Core.Components.Dual
public import Gap.Core.Transport.Local
public import Gap.Selection.CommonMovingHeatLevel

/-! # Scalar trace on the actual common source and its central restriction -/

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

def traceConstant (C : ℝ) :=
  (2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2) * (24*C*Real.exp 1935000)

theorem traceConstant_nonneg (hC : 0 ≤ C) : 0 ≤ traceConstant C := by
  unfold traceConstant
  positivity

include B in
theorem common_trace (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    (hf : ContDiff ℝ ∞ f) :
    (∫ x in centralBand c C s S.scale t, f x^2 ∂S.law) ≤
      traceConstant C*s*r^(49/100:ℝ)*scalarFirstEnergy (r*t) f := by
  letI : IsFiniteMeasure S.law := Transport.law_finite S B.hs.le
  have hC := B.hc.trans_le B.hcc
  apply common_restricted_scalar_trace hn (ae_restrict_of_ae (Transport.law_support S)) hf
    (D := 24*C*Real.exp 1935000) (by positivity) B.hs ht.1 hr.1 hr.2
  intro l hl hl' y hy
  simp_rw [fun x => kernel_symm l x y]
  apply (S.restricted_band_heat B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2
    ⟨hl,hl'⟩ hy).trans
  have hs := B.hs
  have ht₀ := ht.1
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num))))

end YauGap.Components
