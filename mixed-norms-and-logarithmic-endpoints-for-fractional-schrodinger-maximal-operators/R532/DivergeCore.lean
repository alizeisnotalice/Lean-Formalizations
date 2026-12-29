module

public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The deterministic last step in the real gliding-hump construction.

The analytic packet construction supplies large values on sets occurring
frequently at almost every spatial point.  This file proves that such data,
with positive rational observation times tending to zero, implies the
claimed pointwise divergence.  It deliberately does not assume a particular
Fourier model for the evolution.
-/

open Filter
open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace R532

/-- Pointwise divergence along positive rational times converging to zero. -/
def DivergesAlongPositiveRationalsAtZero {X : Type*}
    (u : ℚ → X → ℝ) (x : X) : Prop :=
  ∀ R ε : ℝ, 0 < ε →
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < ε ∧ R < |u q x|

/-- The set-theoretic form of the limsup condition used by gliding humps. -/
theorem ae_frequently_of_ae_arbitrarily_late
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : ℕ → Set X}
    (hlate : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ n ≥ k, x ∈ E n) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, x ∈ E n := by
  filter_upwards [hlate] with x hx
  exact Filter.frequently_atTop.mpr hx

/--
An abstract real gliding-hump conclusion.  If the favourable spatial sets
occur frequently at almost every point, their amplitudes tend to infinity,
and their positive rational observation times tend to zero, then the values
of the real evolution diverge along positive rational times at almost every
point.

The hypotheses match the output of the packet-and-tail part of the proof in
Section 6 of the source: `E n` is the favourable set of the `n`-th hump and
`A n` is its guaranteed amplitude after the old partial sum and future tail
have been controlled.
-/
theorem ae_diverges_of_frequently_large_humps
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℚ → X → ℝ} {E : ℕ → Set X}
    {time : ℕ → ℚ} {A : ℕ → ℝ}
    (hfrequent : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, x ∈ E n)
    (hlarge : ∀ n x, x ∈ E n → A n ≤ |u (time n) x|)
    (hamplitude : Tendsto A atTop atTop)
    (htime : Tendsto (fun n => (time n : ℝ)) atTop (𝓝 0))
    (hpositive : ∀ n, 0 < time n) :
    ∀ᵐ x ∂μ, DivergesAlongPositiveRationalsAtZero u x := by
  filter_upwards [hfrequent] with x hx
  intro R ε hε
  have hamp : ∀ᶠ n in atTop, R < A n :=
    hamplitude.eventually_gt_atTop R
  have hsmall : ∀ᶠ n in atTop, (time n : ℝ) < ε :=
    htime.eventually (eventually_lt_nhds hε)
  rcases (hx.and_eventually (hamp.and hsmall)).exists with
    ⟨n, hnE, hnAmp, hnSmall⟩
  exact ⟨time n, hpositive n, hnSmall,
    lt_of_lt_of_le hnAmp (hlarge n x hnE)⟩

/-- A version in which the amplitude is explicitly the natural scale. -/
theorem ae_diverges_of_frequently_large_humps_nat
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℚ → X → ℝ} {E : ℕ → Set X}
    {time : ℕ → ℚ}
    (hfrequent : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, x ∈ E n)
    (hlarge : ∀ n x, x ∈ E n → (n : ℝ) ≤ |u (time n) x|)
    (htime : Tendsto (fun n => (time n : ℝ)) atTop (𝓝 0))
    (hpositive : ∀ n, 0 < time n) :
    ∀ᵐ x ∂μ, DivergesAlongPositiveRationalsAtZero u x := by
  apply ae_diverges_of_frequently_large_humps hfrequent hlarge
  · exact tendsto_natCast_atTop_atTop
  · exact htime
  · exact hpositive

/--
The gliding-hump conclusion in the customary limsup-set formulation.
The first hypothesis is the conclusion delivered after the tail exceptional
sets have been removed by Borel--Cantelli in the analytic argument.
-/
theorem ae_diverges_of_arbitrarily_late_large_humps
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℚ → X → ℝ} {E : ℕ → Set X}
    {time : ℕ → ℚ} {A : ℕ → ℝ}
    (hlate : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ n ≥ k, x ∈ E n)
    (hlarge : ∀ n x, x ∈ E n → A n ≤ |u (time n) x|)
    (hamplitude : Tendsto A atTop atTop)
    (htime : Tendsto (fun n => (time n : ℝ)) atTop (𝓝 0))
    (hpositive : ∀ n, 0 < time n) :
    ∀ᵐ x ∂μ, DivergesAlongPositiveRationalsAtZero u x := by
  exact ae_diverges_of_frequently_large_humps
    (ae_frequently_of_ae_arbitrarily_late hlate) hlarge hamplitude htime hpositive

/-- A uniformly positive eventual proportion in each bounded interval, up to
an error tending to zero, gives a full-measure limsup. -/
theorem ae_frequently_of_interval_proportion
    {E : ℕ → Set ℝ} (hE : ∀ n, MeasurableSet (E n))
    {c : ℝ≥0∞} (hc : 0 < c) (hc₁ : c ≤ 1)
    {err : ℕ → ℝ≥0∞} (herr : Tendsto err atTop (𝓝 0))
    (hprop : ∀ a b : ℝ, ∀ᶠ n in atTop,
      c * volume (Icc a b) ≤ volume (E n ∩ Icc a b) + err n) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∃ᶠ n in atTop, x ∈ E n := by
  let U : ℕ → Set ℝ := fun k => ⋃ n, ⋃ (_ : k ≤ n), E n
  let F : Set ℝ := ⋂ k, U k
  have hU : ∀ k, MeasurableSet (U k) := fun k =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hE n
  have hF : MeasurableSet F := MeasurableSet.iInter hU
  have hUmono : Antitone U := by
    intro k l hkl x hx
    simp only [U, mem_iUnion] at hx ⊢
    obtain ⟨n, hln, hn⟩ := hx
    exact ⟨n, hkl.trans hln, hn⟩
  have hFI : ∀ a b : ℝ, c * volume (Icc a b) ≤ volume (F ∩ Icc a b) := by
    intro a b
    let I := Icc a b
    have hset : F ∩ I = ⋂ k, (U k ∩ I) := by
      ext x
      simp only [F, mem_inter_iff, mem_iInter]
      exact ⟨fun h k => ⟨h.1 k, h.2⟩, fun h => ⟨fun k => (h k).1, (h 0).2⟩⟩
    rw [hset, (show Antitone (fun k => U k ∩ I) from
      fun k l hkl => inter_subset_inter_left _ (hUmono hkl)).measure_iInter]
    · refine le_iInf fun k => ?_
      have hlim : Tendsto (fun n => volume (U k ∩ I) + err n) atTop
          (𝓝 (volume (U k ∩ I))) := by
        simpa using tendsto_const_nhds.add herr
      apply ge_of_tendsto hlim
      filter_upwards [hprop a b, eventually_ge_atTop k] with n hn hkn
      have hsub : E n ⊆ U k := by
        intro x hx
        simp only [U, mem_iUnion]
        exact ⟨n, hkn, hx⟩
      exact hn.trans (add_le_add_left (measure_mono (inter_subset_inter_left _ hsub)) _)
    · exact fun k => ((hU k).inter measurableSet_Icc).nullMeasurableSet
    · exact ⟨0, ne_top_of_le_ne_top (by simp [I, Real.volume_Icc])
        (measure_mono inter_subset_right)⟩
  have hnot : (volume : Measure ℝ) Fᶜ = 0 := by
    by_contra hpos
    obtain ⟨x, -, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
        (volume : Measure ℝ) Fᶜ 1)
    have hlim := hd (fun _ : ℝ => x) (fun r : ℝ => r)
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
      (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_closedBall_self (by simpa using (le_of_lt hr : 0 ≤ r)))
    have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0,
        volume (Fᶜ ∩ closedBall x r) / volume (closedBall x r) ≤ 1 - c := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      let I := closedBall x r
      have hI0 : volume I ≠ 0 := by simp [I, Real.volume_closedBall, hr']
      have hIfinite : volume I ≠ ∞ := measure_closedBall_lt_top.ne
      apply (ENNReal.div_le_iff hI0 hIfinite).2
      have hcI : c * volume I ≤ volume (F ∩ I) := by
        simpa only [I, Real.closedBall_eq_Icc] using hFI (x-r) (x+r)
      have hadd := measure_inter_add_diff (μ := (volume : Measure ℝ)) I hF
      rw [ENNReal.sub_mul (fun _ _ => hIfinite), one_mul]
      apply ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top hc₁) hIfinite)
      calc
        c * volume I + volume (Fᶜ ∩ I) ≤ volume (I ∩ F) + volume (I \ F) := by
          rw [inter_comm I F, Set.diff_eq, inter_comm I Fᶜ]
          exact add_le_add_left hcI _
        _ = volume I := hadd
    have hle : (1 : ℝ≥0∞) ≤ 1 - c := le_of_tendsto hlim hbound
    exact (not_le_of_gt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne')) hle
  have hfull : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ F := by
    apply ae_iff.mpr
    change volume Fᶜ=0
    exact hnot
  filter_upwards [hfull] with x hx
  apply frequently_atTop.mpr
  intro k
  simp only [F, U, mem_iInter, mem_iUnion] at hx
  obtain ⟨n,hn,hEn⟩:=hx k
  exact ⟨n,hn,hEn⟩

/-- The final assembly with finite observation sets, including the
Borel--Cantelli removal of excessive future tails. -/
theorem ae_diverges_of_gliding_hump_stages
    {u : ℚ → ℝ → ℝ} {old new tail : ℕ → ℚ → ℝ → ℝ}
    {E : ℕ → Set ℝ} (hE : ∀ n, MeasurableSet (E n))
    {times : ℕ → Finset ℚ} {radius : ℕ → ℝ}
    (hradius : Tendsto radius atTop (𝓝 0))
    (htime : ∀ n t, t ∈ times n → 0 < t ∧ (t : ℝ) < radius n)
    {c : ℝ≥0∞} (hc : 0 < c) (hc₁ : c ≤ 1)
    {err : ℕ → ℝ≥0∞} (herr : Tendsto err atTop (𝓝 0))
    (hprop : ∀ a b : ℝ, ∀ᶠ n in atTop,
      c * volume (Icc a b) ≤ volume (E n ∩ Icc a b) + err n)
    (hsplit : ∀ n t x, t ∈ times n → u t x = old n t x + new n t x + tail n t x)
    (hlarge : ∀ n x, x ∈ E n → ∃ t ∈ times n,
      |old n t x| + ((n : ℝ) + 1) ≤ |new n t x|)
    (htail : (∑' n, volume {x | ∃ t ∈ times n, 1 < |tail n t x|}) ≠ ∞) :
    ∀ᵐ x ∂(volume : Measure ℝ), DivergesAlongPositiveRationalsAtZero u x := by
  have hgood := ae_frequently_of_interval_proportion hE hc hc₁ herr hprop
  have hbad := ae_eventually_notMem htail
  filter_upwards [hgood, hbad] with x hx hxtail
  intro R ε hε
  have hlargeN : ∀ᶠ n : ℕ in atTop, R < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop R
  have htimeN : ∀ᶠ n in atTop, radius n < ε :=
    hradius.eventually (eventually_lt_nhds hε)
  obtain ⟨n, hnE, hntail, hnR, hnε⟩ :=
    (hx.and_eventually (hxtail.and (hlargeN.and htimeN))).exists
  obtain ⟨t, ht, hnlarge⟩ := hlarge n x hnE
  have hnTail : |tail n t x| ≤ 1 := le_of_not_gt fun h => hntail ⟨t, ht, h⟩
  have triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa using abs_sub_le a 0 b
  have htri : |new n t x| ≤ |u t x| + |old n t x| + |tail n t x| := by
    have heq : new n t x = u t x - old n t x - tail n t x := by
      linarith [hsplit n t x ht]
    rw [heq]
    exact (triangle _ _).trans (add_le_add_left (triangle _ _) _)
  exact ⟨t, (htime n t ht).1, (htime n t ht).2.trans hnε, by linarith⟩

end R532
