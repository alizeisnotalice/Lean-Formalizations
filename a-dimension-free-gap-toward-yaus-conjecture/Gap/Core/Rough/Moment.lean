module
public import Gap.Core.Rough.Source

/-! # Finiteness of the volume input at each fixed smooth pair -/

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

/-- Only for qualitative finiteness at a fixed input. -/
theorem slice_square {g : Amb n → ℝ} (hs : 0 < s) (hg : Source S c C t g)
    {M : ℝ} (hM : ∀ᵐ x ∂weighted ρ, S.weight x ≤ M) :
    Integrable (fun x => (ρ x*g x)^2) (round n) ∧
    (∫ x, (ρ x*g x)^2 ∂round n) ≤ p.upper*M*Components.cost S g := by
  have hm : Measurable (fun x => ρ x*g x^2) :=
    h.1.continuous.measurable.mul (hg.meas.pow_const 2)
  have hb : ∀ᵐ x ∂weighted ρ, ‖ρ x*g x^2‖ ≤ (p.upper*M)*(g x^2/S.weight x) := by
    filter_upwards [hM,hg.zero,h.2.2.1.2.1] with x hx hz hxr
    have hp := p.lower_pos.trans_le (p.lower_le x hxr)
    rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
    rcases ((S.weight_bounded hs.le).1 x).eq_or_lt with hw|hw
    · simp [hz hw.symm]
    have hq := mul_le_mul (p.le_upper x hxr) hx hw.le (hp.trans_le (p.le_upper _ hxr)).le
    apply le_trans _ (mul_le_mul_of_nonneg_right hq (div_nonneg (sq_nonneg (g x)) hw.le))
    exact le_of_eq (by field_simp)
  have hi : Integrable (fun x => ρ x*g x^2) (weighted ρ) :=
    (hg.budget.const_mul (p.upper*M)).mono' hm.aestronglyMeasurable hb
  constructor
  · unfold weighted at hi
    rw [integrable_withDensity_iff_integrable_smul' h.1.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
    apply hi.congr
    filter_upwards [round_support n] with x hx
    rw [ENNReal.toReal_ofReal (p.lower_pos.le.trans (p.lower_le x hx)),smul_eq_mul]
    ring
  · have hv := integral_mono_ae hi (hg.budget.const_mul (p.upper*M))
      (hb.mono fun x hx => (le_abs_self _).trans hx)
    rw [weighted_integral_eq_mul h,integral_const_mul] at hv
    apply le_trans _ hv
    exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => by ring))

include B in
theorem BorelBand.square (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤) :
    MemLp (input ρ g) 2 (law T n) := by
  have hb := (S.weight_bounded B.hs.le).2.2
  have hx := (ae_ticks B.hT (hG.source B hi)).mono fun _ ht => slice_square B.hs ht hb
  have hm := hG.input_meas
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hs := (hm.pow_const (2:ℕ)).stronglyMeasurable
  rw [integrable_prod_iff hs.aestronglyMeasurable]
  refine ⟨hx.mono fun _ ha => ha.1,?_⟩
  have hI := (time_integrable B.hT _).mp (hG.time_cost B hi).1
  apply (hI.const_mul (p.upper * ∑ i ∈ S.indices, S.c i*(S.component i).M^4)).mono'
    hs.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hx] with a ha
  simp only [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact ha.2

end YauGap.Rough
