module
public import R552.ActualArgmaxContinuity
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory

theorem coeffMoment_slope_exists {n : ℕ} (a : CircleCoeff n) {p q : ℝ}
    (hp : 0<p) (hq : 0<q) (hne : q≠p) :
    ∃ t : ℝ,min p q<t ∧ t<max p q ∧
      (coeffMoment q a-coeffMoment p a)/(q-p)=coeffEntropy t a := by
  have hd (r : ℝ) (hr : 0<r) := coeffMoment_hasDerivAt (n:=n) hr a
  by_cases hpq : p<q
  · obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun r => coeffMoment r a) hpq
      (fun r hr => (hd r (hp.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (hp.trans hr.1)).differentiableAt.differentiableWithinAt)
    refine ⟨t,by simpa [min_eq_left hpq.le] using ht.1,by simpa [max_eq_right hpq.le] using ht.2,?_⟩
    rw [(hd t (hp.trans ht.1)).deriv] at he
    exact he.symm
  · have hqp : q<p := lt_of_le_of_ne (not_lt.mp hpq) hne
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun r => coeffMoment r a) hqp
      (fun r hr => (hd r (hq.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (hq.trans hr.1)).differentiableAt.differentiableWithinAt)
    refine ⟨t,by simpa [min_eq_right hqp.le] using ht.1,by simpa [max_eq_left hqp.le] using ht.2,?_⟩
    rw [(hd t (hq.trans ht.1)).deriv] at he
    rw [he]
    field_simp
    ring

theorem normalizedExtremizer_minimum {n : ℕ} (p : StrictExponent) :
    coeffMoment p (normalizedExtremizer n p)=circleMinimum n p := by
  rw [(normalizedExtremizer_spec n p).2.1,pointMinimum,circleMinimum,
    circleEvaluation_eq_pointOne (zero_lt_one.trans p.2)]

theorem actual_circle_minimum_derivative {n : ℕ} {p : ℝ} (hp : 1<p) :
    HasDerivAt (circleMinimum n) (coeffEntropy p (normalizedExtremizer n ⟨p,hp⟩)) p := by
  let P : StrictExponent := ⟨p,hp⟩
  let A := normalizedExtremizer n
  let a := A P
  let D := coeffEntropy p a
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let p0 : PositiveExponent := ⟨p,zero_lt_one.trans hp⟩
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    ((coeffEntropy_joint_continuous (n:=n)).continuousAt (x:=(p0,a))) ε hε
  obtain ⟨τ,hτ,hA⟩ := Metric.continuousAt_iff.mp ((normalizedExtremizer_continuous n).continuousAt (x:=P)) δ hδ
  have hδq : ∀ᶠ q : ℝ in 𝓝[≠] p,dist q p<min δ τ :=
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds p (lt_min hδ hτ)))
  filter_upwards [hδq,nhdsWithin_le_nhds (Ioi_mem_nhds hp),eventually_mem_nhdsWithin] with q hq hqpos hne
  let Q : StrictExponent := ⟨q,hqpos⟩
  let b := A Q
  have hqp : q≠p := hne
  obtain ⟨t₁,ht₁,ht₁',h₁⟩ := coeffMoment_slope_exists a (zero_lt_one.trans hp) (zero_lt_one.trans hqpos) hqp
  obtain ⟨t₂,ht₂,ht₂',h₂⟩ := coeffMoment_slope_exists b (zero_lt_one.trans hp) (zero_lt_one.trans hqpos) hqp
  have hbetween {t : ℝ} (ht : min p q<t) (ht' : t<max p q) :
      0<t ∧ dist t p<δ := by
    have htp : 0<t := (lt_min (zero_lt_one.trans hp) (zero_lt_one.trans hqpos)).trans ht
    rw [Real.dist_eq] at hq ⊢
    have hqd := hq.trans_le (min_le_left δ τ)
    rw [abs_lt] at hqd
    refine ⟨htp,abs_lt.mpr ?_⟩
    rcases le_total p q with h|h
    · rw [min_eq_left h] at ht
      rw [max_eq_right h] at ht'
      constructor <;> linarith
    · rw [min_eq_right h] at ht
      rw [max_eq_left h] at ht'
      constructor <;> linarith
  obtain ⟨htp₁,htd₁⟩ := hbetween ht₁ ht₁'
  obtain ⟨htp₂,htd₂⟩ := hbetween ht₂ ht₂'
  have ha_close : dist a a<δ := by simpa
  have hb_close : dist b a<δ := hA (x:=Q) (hq.trans_le (min_le_right δ τ))
  have hE1 := hclose (x:=(⟨t₁,htp₁⟩,a)) (max_lt htd₁ ha_close)
  have hE2 := hclose (x:=(⟨t₂,htp₂⟩,b)) (max_lt htd₂ hb_close)
  change dist (coeffEntropy t₁ a) D<ε at hE1
  change dist (coeffEntropy t₂ b) D<ε at hE2
  rw [Real.dist_eq,abs_lt] at hE1 hE2
  have hP := normalizedExtremizer_minimum (n:=n) P
  have hQ := normalizedExtremizer_minimum (n:=n) Q
  have hPa := (normalizedExtremizer_spec n P).2.2 b (normalizedExtremizer_spec n Q).1
  have hQb := (normalizedExtremizer_spec n Q).2.2 a (normalizedExtremizer_spec n P).1
  change coeffMoment p a=circleMinimum n p at hP
  change coeffMoment q b=circleMinimum n q at hQ
  change coeffMoment p a≤coeffMoment p b at hPa
  change coeffMoment q b≤coeffMoment q a at hQb
  have hbound1 : coeffMoment q b-coeffMoment p b≤circleMinimum n q-circleMinimum n p := by linarith
  have hbound2 : circleMinimum n q-circleMinimum n p≤coeffMoment q a-coeffMoment p a := by linarith
  rw [Real.dist_eq,abs_lt,slope_def_field]
  change -ε<(circleMinimum n q-circleMinimum n p)/(q-p)-D ∧
      (circleMinimum n q-circleMinimum n p)/(q-p)-D<ε
  rcases lt_or_gt_of_ne hqp with hqp'|hqp'
  · have hsub : q-p<0 := by linarith
    have hle : (circleMinimum n q-circleMinimum n p)/(q-p)≤(coeffMoment q b-coeffMoment p b)/(q-p) := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hbound1 (inv_nonpos.mpr hsub.le)
    have hge : (coeffMoment q a-coeffMoment p a)/(q-p)≤(circleMinimum n q-circleMinimum n p)/(q-p) := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hbound2 (inv_nonpos.mpr hsub.le)
    rw [h₁] at hge; rw [h₂] at hle
    constructor <;> linarith
  · have hsub : 0≤q-p := by linarith
    have hle := div_le_div_of_nonneg_right hbound1 hsub
    have hge := div_le_div_of_nonneg_right hbound2 hsub
    rw [h₂] at hle; rw [h₁] at hge
    constructor <;> linarith

end R552
