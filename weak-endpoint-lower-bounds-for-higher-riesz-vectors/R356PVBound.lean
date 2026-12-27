module

public import Mathlib
public import R356PVLocal

/-! A local Cotlar estimate. The exceptional set may depend on f but not on the
real radius. This is sufficient for the countably many approximation errors. -/

@[expose] public section
noncomputable section
namespace R356.Actual.PV
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff InnerProductSpace
set_option maxHeartbeats 2600000

variable {d k : ℕ} {P : Space d → ℝ} {f : Space d → ℂ}

/-- Uniform modulus bound on the outer kernel. -/
def Regular (k : ℕ) (P : Space d → ℝ) (L : ℝ) : Prop :=
  ∀ a b : Space d, 0 < ‖a‖ → ‖b - a‖ ≤ ‖a‖ / 2 →
    ‖kernelScalar k P b - kernelScalar k P a‖ ≤ L * ‖b - a‖ / ‖a‖ ^ (d + 1)

/-- On the quarter ball, changing the center costs at most a weighted tail.
The two cutoffs are exact even on the boundary of the deleted ball. -/
lemma compare (hd : 0 < d) (hk : 0 < k) (hP : SphereHom k P)
    {L : ℝ} (hL : 0 < L) (hreg : Regular k P L) (hf : MemLp f 2 volume)
    {x y : Space d} {r : ℝ} (hr : 0 < r) (hy : y ∈ closedBall x (r / 4)) :
    ‖physicalScalarTrunc k P f r x -
      physicalScalarTrunc k P (f - (closedBall x r).indicator f) (r / 4) y‖ ≤
        L * (r * tail f x r) := by
  let g := f - (closedBall x r).indicator f
  have hg : MemLp g 2 volume := hf.sub (hf.indicator measurableSet_closedBall.nullMeasurableSet)
  have hxy := mem_closedBall.mp hy
  have hi : Integrable (fun z => cut k P x r z * f z) :=
    (cut_mem hd hk hP x hr).integrable_mul hf
  have hj : Integrable (fun z => cut k P y (r / 4) z * g z) :=
    (cut_mem hd hk hP y (by positivity : 0 < r / 4)).integrable_mul hg
  rw [trunc_eq, trunc_eq, ← integral_sub hi hj]
  unfold tail
  rw [← mul_assoc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((tail_int hd hf x hr).const_mul _)
  filter_upwards with z
  change ‖cut k P x r z * f z - cut k P y (r / 4) z * g z‖ ≤ _
  by_cases hz : r < ‖x - z‖
  · have hzx : z ∉ closedBall x r := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact not_le.mpr hz
    have hzy : r / 4 < ‖y - z‖ := by
      rw [← dist_eq_norm]
      rw [← dist_eq_norm] at hz
      linarith [dist_triangle x y z, dist_comm x y]
    have he : y - z - (x - z) = y - x := by abel
    rw [dist_eq_norm] at hxy
    have hb := hreg (x - z) (y - z) (hr.trans hz) (by rw [he]; linarith)
    rw [he, norm_sub_rev (kernelScalar k P (y - z))] at hb
    simp only [cut, truncKernelScalar,
      indicator_of_mem (show x - z ∈ {u : Space d | r < ‖u‖} from hz),
      indicator_of_mem (show y - z ∈ {u : Space d | r / 4 < ‖u‖} from hzy),
      g, Pi.sub_apply, indicator_of_notMem hzx, sub_zero, ← sub_mul, norm_mul, tailWeight,
      indicator_of_mem (show ‖x - z‖ ∈ Ioi r from hz)]
    calc
      _ ≤ L * r / ‖x - z‖ ^ (d + 1) * ‖f z‖ :=
        mul_le_mul_of_nonneg_right (hb.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hL.le) (by positivity))) (norm_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, mul_assoc]
  · have hzx : z ∈ closedBall x r := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact le_of_not_gt hz
    simp [g, cut, truncKernelScalar, tailWeight, hz, hzx]

/-- Energy of the inner part in terms of the actual input. -/
lemma near_energy (hf : MemLp f 2 volume) (x : Space d) (r : ℝ) :
    ‖(hf.indicator (measurableSet_closedBall (x := x) (ε := r)).nullMeasurableSet).toLp _‖ ^ 2 =
      ∫ z in closedBall x r, ‖f z‖ ^ 2 := by
  have h : MeasurableSet (closedBall x r) := measurableSet_closedBall
  rw [l2_norm_sq_integral, ← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [(hf.indicator h.nullMeasurableSet).coeFn_toLp] with z hz
  rw [hz]
  by_cases h' : z ∈ closedBall x r <;> simp [h']

/-- A convenient upper bound for the normalized local energy. -/
def energy (T : L2Space d →L[ℂ] L2Space d) := 2 * (1 + 4 ^ d * ‖T‖ ^ 2)

lemma energy_pos (T : L2Space d →L[ℂ] L2Space d) : 0 < energy T := by
  unfold energy; positivity

/-- An a.e. lower bound for the difference of two outputs is bounded by the
sum of their local L² energies. The inner part only needs a global bound. -/
lemma lower_energy (T : L2Space d →L[ℂ] L2Space d) (U N : L2Space d)
    (x : Space d) {r q a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hU : (∫ y in closedBall x (r / 4), ‖T U y‖ ^ 2) ≤ (r / 4) ^ d * V d * q ^ 2)
    (hN : ‖N‖ ^ 2 ≤ r ^ d * V d * q ^ 2)
    (h : ∀ᵐ y ∂(volume : Measure (Space d)), y ∈ closedBall x (r / 4) →
      a ≤ ‖T (U - N) y‖) : a ^ 2 ≤ energy T * q ^ 2 := by
  let B := closedBall x (r / 4)
  have hi := l2_norm_sq_integrable (T U)
  have hj := l2_norm_sq_integrable (T N)
  have hj' : (∫ y in B, ‖T N y‖ ^ 2) ≤ ‖T‖ ^ 2 * (r ^ d * V d * q ^ 2) := by
    calc
      _ ≤ ‖T N‖ ^ 2 := by
        rw [l2_norm_sq_integral]
        exact setIntegral_le_integral hj (.of_forall fun _ => sq_nonneg _)
      _ ≤ (‖T‖ * ‖N‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm N) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  have hb : 0 < (r / 4) ^ d * V d := mul_pos (by positivity) (V_pos d)
  apply (mul_le_mul_iff_right₀ hb).mp
  calc
    _ = ∫ _ in B, a ^ 2 := by
      unfold B
      rw [setIntegral_const, smul_eq_mul, vol_eq _ (by positivity)]
    _ ≤ ∫ y in B, 2 * (‖T U y‖ ^ 2 + ‖T N y‖ ^ 2) := by
      apply integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne)
        (((hi.add hj).const_mul _).integrableOn)
      filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_closedBall),
        ae_restrict_of_ae h, ae_restrict_of_ae (Lp.coeFn_sub (T U) (T N))] with y hy h1 h2
      have h3 := h1 hy
      rw [map_sub, h2, Pi.sub_apply] at h3
      have h4 := pow_le_pow_left₀ ha.le (h3.trans (norm_sub_le _ _)) 2
      change a ^ 2 ≤ 2 * (‖T U y‖ ^ 2 + ‖T N y‖ ^ 2)
      nlinarith [sq_nonneg (‖T U y‖ - ‖T N y‖)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi.integrableOn hj.integrableOn]
      refine (mul_le_mul_of_nonneg_left (add_le_add hU hj') (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      unfold energy
      rw [div_pow]
      exact le_of_eq (by field_simp <;> ring)

/-- A finite constant independent of input and center. -/
def cotlar (T : L2Space d →L[ℂ] L2Space d) (L : ℝ) :=
  L * (1 + 2 * (2 ^ d * V d)) + (energy T + 1)

lemma cotlar_pos (T : L2Space d →L[ℂ] L2Space d) {L : ℝ} (hL : 0 < L) :
    0 < cotlar T L := by
  have he := energy_pos T
  have hv := V_pos d
  unfold cotlar
  positivity

lemma quarter :
    Tendsto (fun r : ℝ => r / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const 4
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos (show 0 < r from hr) (by norm_num)

/-- The small-scale bound depends just on the two Lebesgue values at x.
No assertion about simultaneous exceptional sets for uncountably many radii is needed. -/
theorem local_cotlar (hd : 0 < d) (hk : 0 < k) (hP : SphereHarmonic k P)
    (hbd : ∀ z, ‖harmonicMultiplier k P z‖ ≤ 1)
    {L : ℝ} (hL : 0 < L) (hreg : Regular k P L) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∀ q : ℝ, ‖f x‖ < q →
      ‖higherScalarCLM k P hP.1.smooth.continuous hbd (hf.toLp f) x‖ < q →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖physicalScalarTrunc k P f r x‖ ≤
        cotlar (higherScalarCLM k P hP.1.smooth.continuous hbd) L * q := by
  let T := higherScalarCLM k P hP.1.smooth.continuous hbd
  let F := hf.toLp f
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [ae_local (hf.norm.locallyIntegrable (by norm_num)), ae_local hi.locallyIntegrable,
    ae_local (l2_norm_sq_integrable (T F)).locallyIntegrable] with x h1 h2 h3
  intro q hq hq'
  have hq0 := (norm_nonneg _).trans_lt hq
  have hq2 : ‖f x‖ ^ 2 < q ^ 2 := by nlinarith [norm_nonneg (f x)]
  have hq3 : ‖T F x‖ ^ 2 < q ^ 2 := by
    change ‖T F x‖ < q at hq'
    nlinarith [norm_nonneg (T F x)]
  filter_upwards [tail_eventually hd hf x h1 hq, h2 _ hq2,
    quarter.eventually (h3 _ hq3), self_mem_nhdsWithin] with r ht h2' h3' hr
  change 0 < r at hr
  let s := closedBall x r
  have hs : MeasurableSet s := measurableSet_closedBall
  have hn := hf.indicator hs.nullMeasurableSet
  let N := hn.toLp _
  have hN : ‖N‖ ^ 2 ≤ r ^ d * V d * q ^ 2 := (near_energy hf x r).trans_le h2'
  have hg := hf.sub hn
  have hz (z) (hz : z ∈ closedBall x r) : (f - s.indicator f) z = 0 := by
    simp [s, hz]
  have hoff := off_ball hd hk hP hbd hg x hr hz
  by_contra! hbad
  let a := (energy T + 1) * q
  have he := energy_pos T
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ^ 2 ≤ energy T * q ^ 2 := by
    apply lower_energy T F N x (q := q) hr ha h3' hN
    filter_upwards [hoff] with y hy
    intro hy'
    have hcy := R356.Actual.PV.compare hd hk hP.1 hL hreg hf hr hy'
    have hrep : T (F - N) y = physicalScalarTrunc k P (f - s.indicator f) (r / 4) y :=
      hy hy'
    have hdiff := (norm_sub_norm_le (physicalScalarTrunc k P f r x)
      (physicalScalarTrunc k P (f - s.indicator f) (r / 4) y)).trans hcy
    change ‖physicalScalarTrunc k P f r x‖ > cotlar T L * q at hbad
    rw [hrep]
    unfold a
    unfold cotlar at hbad
    linarith [mul_le_mul_of_nonneg_left ht hL.le]
  have hsq : energy T < (energy T + 1) ^ 2 := by nlinarith [sq_nonneg (energy T)]
  unfold a at ha'
  rw [mul_pow] at ha'
  exact (mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hq0)).not_ge ha'

/-- Subtracting inputs commutes with each positive truncation on all of L². -/
lemma trunc_sub (hd : 0 < d) (hk : 0 < k) (hP : SphereHom k P)
    {g : Space d → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : Space d) {r : ℝ} (hr : 0 < r) :
    physicalScalarTrunc k P (f - g) r x =
      physicalScalarTrunc k P f r x - physicalScalarTrunc k P g r x := by
  have hc := cut_mem hd hk hP x hr
  rw [trunc_inner hc (hf.sub hg), trunc_inner hc hf, trunc_inner hc hg,
    MemLp.toLp_sub, inner_sub_right]

/-- The physical truncations converge to the Fourier multiplier almost everywhere
for an arbitrary L² representative, along the entire real right-hand filter. -/
theorem ae_trunc_tendsto (hd : 0 < d) (hk : 0 < k) (hP : SphereHarmonic k P)
    (hbd : ∀ z, ‖harmonicMultiplier k P z‖ ≤ 1) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun r => physicalScalarTrunc k P f r x) (𝓝[>] (0 : ℝ))
        (𝓝 (higherScalarCLM k P hP.1.smooth.continuous hbd (hf.toLp f) x)) := by
  let T := higherScalarCLM k P hP.1.smooth.continuous hbd
  let F := hf.toLp f
  obtain ⟨L, hL, hreg⟩ := regularity hP.1
  let C := cotlar T L
  have hC : 0 < C := cotlar_pos T hL
  obtain ⟨g, hg, hgL, hgS⟩ := approximate hf
  let G (n : ℕ) := (hg n).toLp _
  have hTL : Tendsto (fun n => T (G n)) atTop (𝓝 (T F)) :=
    (T.continuous.tendsto _).comp hgL
  obtain ⟨a, ha, hA⟩ := (tendstoInMeasure_of_tendsto_Lp hgL).exists_seq_tendsto_ae
  have hTa : Tendsto (fun n => T (G (a n))) atTop (𝓝 (T F)) := hTL.comp ha.tendsto_atTop
  obtain ⟨b, hb, hB⟩ := (tendstoInMeasure_of_tendsto_Lp hTa).exists_seq_tendsto_ae
  have hall (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)),
      G n x = g n x ∧
      Tendsto (fun r => physicalScalarTrunc k P (g n) r x) (𝓝[>] (0 : ℝ)) (𝓝 (T (G n) x)) ∧
      ∀ q : ℝ, ‖f x - g n x‖ < q → ‖T F x - T (G n) x‖ < q →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖physicalScalarTrunc k P (f - g n) r x‖ ≤ C * q := by
    obtain ⟨hS, hI, hbound⟩ := hgS n
    have hpv := physicalPV_eq_actualL2 hd hk hP hbd hS hI (hg n) hbound
    have he := local_cotlar hd hk hP hbd hL hreg (hf.sub (hg n))
    filter_upwards [(hg n).coeFn_toLp, hpv, he, Lp.coeFn_sub (T F) (T (G n))]
      with x hx hpx hcx hsub
    refine ⟨hx, ?_, ?_⟩
    · change T (G n) x = _ at hpx
      rw [hpx]
      exact physicalScalarPV_tendsto hd hk hP hS hI x
    · intro q hq hq'
      apply hcx q hq
      change ‖T (F - G n) x‖ < q
      rw [map_sub, hsub, Pi.sub_apply]
      exact hq'
  filter_upwards [hA, hB, hf.coeFn_toLp, ae_all_iff.mpr hall] with x ha' hb' hfx hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let q := ε / (C + 3)
  have hq : 0 < q := by unfold q; positivity
  have heq : (C + 3) * q = ε := by unfold q; field_simp
  have h1 : Tendsto (fun j => G (a (b j)) x) atTop (𝓝 (F x)) := ha'.comp hb.tendsto_atTop
  have h2 : Tendsto (fun j => T (G (a (b j))) x) atTop (𝓝 (T F x)) := hb'
  obtain ⟨j, hj, hj'⟩ := ((Metric.tendsto_nhds.mp h1 q hq).and
    (Metric.tendsto_nhds.mp h2 q hq)).exists
  let n := a (b j)
  have he : ‖f x - g n x‖ < q := by
    change dist (G n x) (F x) < q at hj
    change F x = f x at hfx
    rw [(hx n).1, hfx, dist_comm, dist_eq_norm] at hj
    exact hj
  have he' : ‖T F x - T (G n) x‖ < q := by
    rw [dist_comm, dist_eq_norm] at hj'
    exact hj'
  filter_upwards [(hx n).2.2 q he he', Metric.tendsto_nhds.mp (hx n).2.1 q hq,
    self_mem_nhdsWithin] with r hres hs hr
  change 0 < r at hr
  rw [trunc_sub hd hk hP.1 hf (hg n) x hr, ← dist_eq_norm] at hres
  change dist (physicalScalarTrunc k P f r x) (T F x) < ε
  have hlast : dist (T (G n) x) (T F x) < q := by rw [dist_comm, dist_eq_norm]; exact he'
  exact (dist_triangle _ (physicalScalarTrunc k P (g n) r x) _).trans_lt
    (by linarith [dist_triangle (physicalScalarTrunc k P (g n) r x) (T (G n) x) (T F x)])

end R356.Actual.PV
end
