module

public import EuclideanBallJN.Separation

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

abbrev State (d : ℕ) := ℝ × Point d

def potential (E : Set (Point d)) (p : State d) := heat p.1 p.2 E

/-- Only the averaging identity at positive times is needed. -/
structure Caloric (U : State d → ℝ) : Prop where
  cont : ∀ p, 0 < p.1 → ContinuousAt U p
  step : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x : Point d,
    Integrable (fun z => kernel s x z * U (t,z)) ∧
      (∫ z, kernel s x z * U (t,z)) = U (s+t,x)

variable {U V : State d → ℝ}

theorem caloric_potential (hE : volume E ≠ ∞) : Caloric (potential E) :=
  ⟨fun _ hp => heat_cont hE hp,
    fun hs ht x => ⟨heat_integrable hs ht x E, heat_semigroup hs ht x E⟩⟩

theorem caloric_const (b : ℝ) : Caloric (fun _ : State d => b) := by
  refine ⟨fun _ _ => continuousAt_const, ?_⟩
  intro s t hs ht x
  exact ⟨(kernel_integrable hs x).mul_const b, by rw [integral_mul_const, kernel_total hs, one_mul]⟩

theorem Caloric.sub (hU : Caloric U) (hV : Caloric V) : Caloric (fun p => U p - V p) := by
  refine ⟨fun p hp => (hU.cont p hp).sub (hV.cont p hp), ?_⟩
  intro s t hs ht x
  obtain ⟨hu,hu'⟩ := hU.step hs ht x
  obtain ⟨hv,hv'⟩ := hV.step hs ht x
  simp only [mul_sub]
  exact ⟨hu.sub hv, by rw [integral_sub hu hv, hu', hv']⟩

theorem Caloric.mul (hU : Caloric U) (c : ℝ) : Caloric (fun p => c * U p) := by
  refine ⟨fun p hp => continuousAt_const.mul (hU.cont p hp), ?_⟩
  intro s t hs ht x
  obtain ⟨hu,hu'⟩ := hU.step hs ht x
  simp only [mul_left_comm _ c]
  exact ⟨hu.const_mul c, by rw [integral_const_mul, hu']⟩

theorem caloric_estimate (hU : Caloric U) (hbound : ∀ p, 0 < p.1 → U p ≤ 1)
    {s b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 ≤ b)
    (h : ∀ y ∈ ball x r, U (t,y) ≤ b) :
    U (s+t,x) ≤ b + heat s x (ball x r)ᶜ := by
  have hi := kernel_integrable hs x
  have hE := measurableSet_ball (x := x) (ε := r) |>.compl
  obtain ⟨hi',he⟩ := hU.step hs ht x
  rw [← he]
  refine (integral_mono hi' ((hi.mul_const b).add (hi.indicator hE)) ?_).trans ?_
  · intro y
    simp only [Pi.add_apply]
    have hy := (kernel_pos hs x y).le
    by_cases h0 : y ∈ ball x r
    · rw [indicator_of_notMem (show y ∉ (ball x r)ᶜ from fun hc => hc h0), add_zero]
      exact mul_le_mul_of_nonneg_left (h y h0) hy
    · rw [indicator_of_mem (show y ∈ (ball x r)ᶜ from h0)]
      exact (mul_le_of_le_one_right hy (hbound (t,y) ht)).trans (le_add_of_nonneg_left
        (mul_nonneg hy hb))
  · simp only [Pi.add_apply]
    rw [integral_add (hi.mul_const b) (hi.indicator hE), integral_mul_const, kernel_total hs,
      one_mul, integral_indicator hE, heat]

theorem no_positive_max (hU : Caloric U) (hbound : ∀ p, 0 < p.1 → U p ≤ 1)
    {m : ℝ} (hm : 0 < m) {p : State d} (hp : 0 < p.1) (heq : U p = m * (1 + p.1))
    (hmax : ∀ᶠ q in 𝓝 p, q.1 ≤ p.1 → U q ≤ m * (1 + q.1)) : False := by
  obtain ⟨ε,hε,hne⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨τ,hτ,hout⟩ := outside_small d hε (half_pos hm)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hτ (lt_min hε hp))
  have ⟨hsτ,hse,hst⟩ : s < τ ∧ s < ε ∧ s < p.1 := by simpa [lt_min_iff] using hs'
  have ht := sub_pos.mpr hst
  have hi : ∀ y ∈ ball p.2 ε, U (p.1-s,y) ≤ m * (1 + (p.1-s)) := by
    intro y hy
    refine hne (y := (p.1-s,y)) ?_ (sub_le_self _ hs.le)
    rw [Prod.dist_eq, Real.dist_eq]
    simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hs]
    exact max_lt hse hy
  have hh := caloric_estimate hU hbound hs ht (by positivity) hi
  rw [add_sub_cancel, Prod.mk.eta, heq] at hh
  nlinarith only [hh, hout s hs hsτ.le p.2, mul_pos hm hs]

/-- A maximum principle on the part of a cylinder where a second heat
potential is at most one half. No sampling or filtration hypotheses. -/
theorem caloric_max (hU : Caloric U) (hV : Caloric V) {τ : ℝ} (hτ : 0 < τ)
    (hbound : ∀ p, 0 < p.1 → U p ≤ 1)
    (hbot : ∀ x, V (τ,x) ≤ 1/2 → U (τ,x) ≤ 0)
    (hside : ∀ t, τ ≤ t → t ≤ T → ∀ x, dist x z = r → U (t,x) ≤ 0)
    (hlevel : ∀ t, τ ≤ t → t ≤ T → ∀ x, dist x z ≤ r → V (t,x) = 1/2 → U (t,x) ≤ 0)
    {p : State d} (hp : τ ≤ p.1) (hpT : p.1 ≤ T) (hpz : dist p.2 z ≤ r)
    (hpV : V p ≤ 1/2) : U p ≤ 0 := by
  let D := Icc τ T ×ˢ closedBall z r
  let L := D ∩ V ⁻¹' Iic (1/2)
  let H := fun q : State d => U q / (1 + q.1)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall z r)
  have hVD : ContinuousOn V D := fun q hq =>
    (hV.cont _ (hτ.trans_le hq.1.1)).continuousWithinAt
  have hL : IsCompact L := hD.of_isClosed_subset
    (hVD.preimage_isClosed_of_isClosed hD.isClosed isClosed_Iic) inter_subset_left
  have hH : ContinuousOn H L := by
    intro q hq
    have hq0 := hτ.trans_le hq.1.1.1
    exact ((hU.cont _ hq0).div (continuousAt_const.add continuousAt_fst)
      (show 1+q.1 ≠ 0 by positivity)).continuousWithinAt
  have hpL : p ∈ L := ⟨⟨⟨hp,hpT⟩,hpz⟩,hpV⟩
  obtain ⟨q,hq,hqmax⟩ := hL.exists_isMaxOn ⟨p,hpL⟩ hH
  obtain ⟨⟨⟨hqτ,hqT⟩,hqx⟩,hqV⟩ := hq
  change dist q.2 z ≤ r at hqx
  change V q ≤ 1/2 at hqV
  have hq0 := hτ.trans_le hqτ
  by_contra! h
  have hp0 := hτ.trans_le hp
  have hm : 0 < H q := lt_of_lt_of_le (show 0 < H p by unfold H; positivity) (hqmax hpL)
  have hu : 0 < U q := (div_pos_iff_of_pos_right (by positivity : 0 < 1+q.1)).mp hm
  have h1 : τ < q.1 := hqτ.lt_of_ne fun he => by
    have h' := hbot q.2
    rw [he, Prod.mk.eta] at h'
    exact hu.not_ge (h' hqV)
  have h2 : dist q.2 z < r := hqx.lt_of_ne fun he => hu.not_ge (hside q.1 hqτ hqT q.2 he)
  have h3 : V q < 1/2 := hqV.lt_of_ne fun he => hu.not_ge (hlevel q.1 hqτ hqT q.2 hqx he)
  apply no_positive_max hU hbound hm hq0 (div_mul_cancel₀ _ (by positivity : 1+q.1 ≠ 0)).symm
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h1),
    (continuousAt_snd.dist continuousAt_const).eventually (gt_mem_nhds h2),
    (hV.cont q hq0).eventually (gt_mem_nhds h3)] with v hvt hvx hvV
  intro hvq
  have hvt' := hvq.trans hqT
  have h0 : 0 < v.1 := hτ.trans hvt
  exact (div_le_iff₀ (by positivity : 0 < 1+v.1)).mp
      (hqmax (show v ∈ L from ⟨⟨⟨hvt.le,hvt'⟩,hvx.le⟩,hvV.le⟩))

end EuclideanBallJN
