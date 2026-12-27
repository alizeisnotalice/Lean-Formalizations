module

public import PaperV2.Conditioned
public import EuclideanBallJN.Chain

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {f : Point d → ℝ} {v : Point d}

private def pt (d : ℕ) (r : ℝ) := 2*(r/128)^2/(d:ℝ)

private theorem local_concentrated (hd : 16 ≤ d) (ho : OscOn (unitBall d) f)
    (hm : Measurable f) (hv : ‖v‖≤1) {r a : ℝ} (hr : 0<r) (hr1 : r≤1)
    (ha : NearMedian (pt d r) (place v r) f a) :
    heat (pt d r) (place v r) {x | 4097 < |f x-a|} ≤ 1/32 := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hB := unit_sub_osc hd ho hr (place_norm hv hr1)
  apply median_concentration hd hB hm (show 0 < pt d r by unfold pt; positivity) _ ha
  change (d:ℝ)*(2*(r/128)^2/(d:ℝ)) ≤ r^2/1024
  rw [mul_div_cancel₀ _ hd0.ne']
  nlinarith [sq_nonneg r]

private theorem tiny_step (hd : 16 ≤ d) {q r : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hq1 : q ≤ 1) (hs : (d:ℝ)*(1-q)^2 ≤ 1/16384) (hv : ‖v‖≤1) :
    ‖place v (r*q)-place v r‖^2 ≤ (pt d r + pt d (r*q))/2 ∧
    1/2 ≤ (2*√(pt d r*pt d (r*q))/(pt d r+pt d (r*q)))^d := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have h1 : 0 ≤ 1-q := by linarith
  have ht : pt d (r*q)=pt d r*q^2 := by unfold pt; ring
  have ht0 : 0<pt d r := by unfold pt; positivity
  constructor
  · rw [place,place,← sub_smul,show 1-r*q-(1-r)=r*(1-q) by ring,norm_smul,Real.norm_of_nonneg (mul_nonneg hr.le h1)]
    refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hr.le h1) (norm_nonneg _))
      (mul_le_of_le_one_right (mul_nonneg hr.le h1) hv) 2).trans ?_
    unfold pt
    field_simp
    nlinarith only [hs,sq_nonneg q]
  · rw [ht,show pt d r*(pt d r*q^2)=(pt d r*q)^2 by ring,sqrt_sq (mul_pos ht0 hq).le]
    have heq : 2*(pt d r*q)/(pt d r+pt d r*q^2)=2*q/(1+q^2) := by field_simp <;> ring
    rw [heq]
    have hpos : 0≤2*q/(1+q^2) := by positivity
    have hh := one_add_mul_le_pow (show -2 ≤ 2*q/(1+q^2)-1 by linarith) d
    rw [add_sub_cancel] at hh
    apply le_trans _ hh
    rw [show 2*q/(1+q^2)-1 = -((1-q)^2)/(1+q^2) by field_simp <;> ring,
      ←mul_div_assoc,mul_neg]
    field_simp
    nlinarith only [hs,sq_nonneg q]

private theorem moving_chain (hd : 16 ≤ d) (ho : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ x, |f x| ≤ M) (hv : ‖v‖≤1) {q a : ℝ} (hq : 0<q) (hq1 : q≤1)
    (hs : (d:ℝ)*(1-q)^2 ≤ 1/16384) (ha : NearMedian (pt d 1) 0 f a) (j : ℕ) :
    ∃ b, NearMedian (pt d (q^j)) (place v (q^j)) f b ∧ |a-b| ≤ 8194*j := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  induction j with
  | zero => exact ⟨a,by simpa [place] using ha,by simp⟩
  | succ j ih =>
    obtain ⟨b,hb1,hb2⟩ := ih
    let r := q^j
    have hr : 0<r := pow_pos hq _
    have hr1 : r≤1 := pow_le_one₀ hq.le hq1
    have hr' : 0<r*q := mul_pos hr hq
    have hr1' : r*q≤1 := (mul_le_of_le_one_right hr.le hq1).trans hr1
    have ht : 0<pt d r := by unfold pt; positivity
    have ht' : 0<pt d (r*q) := by unfold pt; positivity
    obtain ⟨c,hc⟩ := median_exists ht' (place v (r*q)) hm hb
    obtain ⟨hstep,hscale⟩ := tiny_step hd hr hq hq1 hs hv
    have hh := close_medians ht ht' hm hstep hscale (local_concentrated hd ho hm hv hr hr1 hb1)
        (local_concentrated hd ho hm hv hr' hr1' hc)
    rw [pow_succ]
    refine ⟨c,hc,(abs_sub_le a b c).trans ?_⟩
    push_cast
    linarith

private theorem mean_from_median (hd : 16 ≤ d) {z : Point d} {s a : ℝ} (hs : 0<s)
    (hsub : ball z (64*s) ⊆ (unitBall d).region) (ho : OscOn (unitBall d) f)
    (hm : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M)
    (ha : NearMedian (2*s^2/(d:ℝ)) z f a) :
    |(∫ x, f x ∂conditioned z s)-a| ≤ 16384 := by
  let P := conditioned z s
  letI : IsProbabilityMeasure P := conditioned_probability hd hs
  obtain ⟨M,hM⟩ := hb
  have hi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
  have h := exp_firstMoment hi (fun u _ => conditioned_median_tail hd hs hsub ho hm ha u)
  have heq : (∫ x, f x-a ∂P) = (∫ x, f x ∂P)-a := by rw [integral_sub hi (integrable_const _)]; simp
  change |(∫ x, f x ∂P)-a| ≤ 16384
  rw [← heq]
  exact abs_integral_le_integral_abs.trans h

/-- The precise endpoints appearing in Lemma 3.1 of the manuscript. -/
theorem path_conditional_means (hd : 16 ≤ d) (ho : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ x, |f x| ≤ M) {η : ℝ} (hη : 0<η) (hη1 : η≤1/2)
    {z : Point d} (hz : η/2 ≤ 1-‖z‖) :
    |(∫ x, f x ∂conditioned z (η/256)) - (∫ x, f x ∂conditioned (0 : Point d) (1/128))|
      ≤ 1100000*√(d:ℝ)*log (2/η) := by
  let L := log (2/η)
  have hq4 : 4 ≤ 2/η := (le_div_iff₀ hη).mpr (by linarith)
  have hl : 1 ≤ L := by
    have h := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2 ≤ 2/η)
    rw [log_mul (by norm_num) (by norm_num)] at h
    dsimp [L]; linarith [half_le_log_two]
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hdim : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 4 ≤ √(d:ℝ) := (le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hL : 0<L := by linarith
  let N := ⌈128*√(d:ℝ)*L⌉₊
  have hN : 128*√(d:ℝ)*L ≤ (N:ℝ) := Nat.le_ceil _
  have hNp : 0<(N:ℝ) := lt_of_lt_of_le (by positivity) hN
  have hNu : (N:ℝ) ≤ 128*√(d:ℝ)*L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let q := exp (-L/N)
  have hq : 0<q := exp_pos _
  have hq1 : q≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hNp.le)
  have h1 : 1-q ≤ L/N := by
    have H := add_one_le_exp (-L/N)
    rw [neg_div] at H
    change 1-exp (-L/N) ≤ _
    rw [neg_div]
    linarith only [H]
  have h2 : L/N ≤ 1/(128*√(d:ℝ)) := (div_le_div_iff₀ hNp (by positivity)).mpr (by linarith)
  have hsq : (d:ℝ)*(1-q)^2 ≤ 1/16384 := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hq1) (h1.trans h2) 2
    have hv := mul_le_mul_of_nonneg_left hh hd0.le
    apply hv.trans
    rw [div_pow,mul_pow,Real.sq_sqrt hd0.le]
    field_simp
    norm_num
  have hfinal : q^N=η/2 := by
    rw [show q=exp (-L/N) from rfl,← exp_nat_mul, show (N:ℝ)*(-L/N)= -L by field_simp,
      exp_neg,exp_log (div_pos (by norm_num) hη)]
    field_simp
  have hpos : 0<1-η/2 := by linarith
  let v := (1-η/2)⁻¹ • z
  have hv : ‖v‖≤1 := by
    rw [show v=(1-η/2)⁻¹ • z from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos,mul_one]
    linarith
  have hz' : place v (q^N)=z := by rw [hfinal,place,show v=(1-η/2)⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
  obtain ⟨a,ha⟩ := median_exists (show 0<pt d 1 by unfold pt; positivity) (0 : Point d) hm hb
  obtain ⟨b,hb',hab⟩ := moving_chain hd ho hm hb hv hq hq1 hsq ha N
  rw [hz',hfinal] at hb'
  have ht' : pt d (η/2)=2*(η/256)^2/(d:ℝ) := by unfold pt; ring
  rw [ht'] at hb'
  have h0sub : ball (0 : Point d) (64*(1/128)) ⊆ (unitBall d).region :=
    ball_subset_ball (by norm_num [unitBall])
  have hzsub : ball z (64*(η/256)) ⊆ (unitBall d).region := by
    apply Metric.ball_subset_ball'
    simp only [unitBall,dist_zero_right]
    linarith
  have hma := mean_from_median hd (by norm_num : (0:ℝ)<1/128) h0sub ho hm hb ha
  have hmb := mean_from_median hd (by positivity : 0<η/256) hzsub ho hm hb hb'
  have hprod : 4 ≤ √(d:ℝ)*L := by nlinarith [mul_nonneg (sqrt_nonneg (d:ℝ)) (sub_nonneg.mpr hl)]
  have htri := abs_sub_le (∫ x, f x ∂conditioned z (η/256)) b (∫ x, f x ∂conditioned (0 : Point d) (1/128))
  have htri2 := abs_sub_le b a (∫ x, f x ∂conditioned (0 : Point d) (1/128))
  rw [abs_sub_comm b a,abs_sub_comm a (∫ x, f x ∂conditioned (0 : Point d) (1/128))] at htri2
  change _ ≤ 1100000*√(d:ℝ)*L
  linarith only [htri,htri2,hab,hma,hmb,hNu,hprod]

-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
