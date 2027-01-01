module
public import Gap.Core.Comparison.CommonCap

/-! # Angular error controlled pointwise and after time integration -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r t : ℝ} {F : ℝ → Amb n → ℝ}

theorem err_nonneg (hs : 0 < s) (hC : 0 < C) (hr : r ∈ Ioc 0 1) (hD : 0 ≤ D) :
    0 ≤ errorProfile (restrictedCoeff D C) s r := by
  have := hr.1
  unfold errorProfile restrictedCoeff
  positivity

theorem profile_bounds (hs : 0 < s) (hC : 0 < C) (hr : r ∈ Ioc 0 1) (hD : 0 ≤ D)
    (v : ℝ → Amb n → ℝ) (c t : ℝ) (x : Amb n) :
    profile v s c C r D t x ∈ Icc 0 (3072*restrictedCoeff D C*s) := by
  have hp := err_nonneg hs hC hr hD
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by unfold rate bandHeatExponent; positivity : 0 ≤ rate)
      (sq_nonneg (distBand c C s v t x))))
  refine ⟨mul_nonneg hp (Real.exp_nonneg _),(mul_le_of_le_one_right hp he).trans ?_⟩
  unfold errorProfile restrictedCoeff
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one hr.1.le hr.2 (by unfold gainExponent; norm_num))

theorem profile_measurable (hs : 0 < s) (c C r D : ℝ) :
    Measurable (Function.uncurry (profile S.scale s c C r D)) := by
  have hv := (S.scale_joint_measurable hs.le).log
  have hd : Measurable (Function.uncurry (distBand c C s S.scale)) :=
    measurable_const.max ((measurable_const.sub hv).max (hv.sub measurable_const))
  exact measurable_const.mul (measurable_const.mul (hd.pow_const (2:ℕ))).neg.exp

theorem profile_cost (m : CommonMask S c C T D F) (hr : r ∈ Ioc 0 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, ENNReal.ofReal (profile S.scale s c C r D t x) ∂logTime T) ≤
      ENNReal.ofReal (errorProfile (restrictedCoeff D C) s r*residence c C) := by
  have hD := (m.mask T ⟨m.hT,le_rfl⟩).hd
  have hp := err_nonneg m.hs (m.hc.trans_le m.hcc) hr hD
  simp_rw [profile,ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (common_residence S m.hs m.hc m.hcc m.hT m.hTU hx) _

end YauGap.Comparison
