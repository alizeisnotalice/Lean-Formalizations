module
public import Gap.Core.Comparison.FractionRow

/-! # A bounded common density and masks on its central bands -/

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

theorem exists_common_density (hs : 0 ≤ s) : ∃ W : Amb n → ℝ, Charge W ∧
    W =ᵐ[weighted ρ] S.weight ∧ raw (ρ*W) = S.law := by
  obtain ⟨hW,hwm,hB⟩ := S.weight_bounded hs
  let B := ∑ i ∈ S.indices, S.c i*(S.component i).M^4
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le
    (pow_nonneg (S.component i).M_nonneg _)
  let q := hwm.aemeasurable.mk S.weight
  let W (x : Amb n) := min (max (q x) 0) B
  have hm : Measurable W := (hwm.aemeasurable.measurable_mk.max measurable_const).min measurable_const
  have hp (x : Amb n) : 0 ≤ W x := le_min (le_max_right _ _) hB₀
  have hw : W =ᵐ[weighted ρ] S.weight := by
    filter_upwards [hwm.aemeasurable.ae_eq_mk,hB] with x hx hbx
    change min (max (q x) 0) B = S.weight x
    rw [show q x = S.weight x from hx.symm,max_eq_left (hW _),min_eq_left hbx]
  refine ⟨W,⟨hm,⟨B,fun x _ => (abs_of_nonneg (hp x)).le.trans (min_le_right _ _)⟩,
    fun x _ => hp x⟩,hw,?_⟩
  rw [raw_mul (rho_charge p h) hm]
  exact withDensity_congr_ae (μ := weighted ρ) (hw.mono fun x hx => congrArg ENNReal.ofReal hx)

theorem raw_support (f : Amb n → ℝ) :
    ∀ᵐ x ∂raw f, ‖x‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le (round_support n)

theorem Charge.finite (hw : Charge w) : IsFiniteMeasure (raw w) := by
  obtain ⟨M,hM⟩ := hw.bdd
  let : IsFiniteMeasure (ENNReal.ofReal M • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  apply isFiniteMeasure_of_le (ENNReal.ofReal M • round n)
  rw [← withDensity_const]
  exact withDensity_mono ((round_support n).mono fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM _ hx)))

end YauGap.Comparison
