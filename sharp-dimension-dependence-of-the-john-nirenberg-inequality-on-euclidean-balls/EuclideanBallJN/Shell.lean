module

public import EuclideanBallJN.Profile

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem Ball.prob_mono_on {E F : Set (Point d)}
    (h : ∀ x ∈ B.region, x ∈ E → x ∈ F) : B.prob E ≤ B.prob F := by
  unfold Ball.prob
  exact div_le_div_of_nonneg_right (measureReal_mono
    (fun x hx => ⟨hx.1, h x hx.1 hx.2⟩) ((measure_mono inter_subset_left).trans_lt
      B.vfinite).ne) B.mass_pos.le

theorem Ball.prob_from_unit (B : Ball d) (E : Set (Point d)) :
    (unitBall d).prob (B.affine ⁻¹' E) = B.prob E := by
  rw [B.prob_push, B.push_unit]

theorem Ball.mass_prob (B : Ball d) (E : Set (Point d)) :
    B.radius^d * B.prob E = volume.real (B.region ∩ E) / (unitBall d).mass := by
  rw [Ball.prob, B.mass_eq]
  field_simp [B.pos.ne', (unitBall d).mass_pos.ne']

theorem Ball.prob_insert {E F : Set (Point d)} (B : Ball d)
    (h : ∀ x ∈ (unitBall d).region, x ∈ E → B.affine x ∈ (unitBall d).region ∩ F) :
    B.radius^d * (unitBall d).prob E ≤ (unitBall d).prob F := by
  let U := unitBall d
  have hl : U.prob E ≤ B.prob (U.region ∩ F) := by
    rw [← B.prob_from_unit]
    exact Ball.prob_mono_on h
  refine (mul_le_mul_of_nonneg_left hl (pow_nonneg B.pos.le d)).trans ?_
  rw [B.mass_prob]
  exact div_le_div_of_nonneg_right (measureReal_mono inter_subset_right
    ((measure_mono inter_subset_left).trans_lt U.vfinite).ne) U.mass_pos.le

theorem Ball.prob_cover {E F G : Set (Point d)}
    (h : ∀ x ∈ B.region, x ∈ E → x ∈ F ∨ x ∈ G) :
    B.prob E ≤ B.prob F + B.prob G :=
  (Ball.prob_mono_on (F := F ∪ G) h).trans (B.prob_union F G)

theorem Ball.prob_compl (B : Ball d) (E : Set (Point d)) :
    1 ≤ B.prob E + B.prob Eᶜ := by
  rw [← B.prob_univ]
  exact Ball.prob_cover fun x _ _ => em (x ∈ E)

def shellCap (e : Point d) (t : ℝ) :=
  {x | t ≤ inner ℝ x e ∧ 1 - ‖x‖^2 ≤ 1/(d:ℝ)}

theorem shell_cap_prob [NeZero d] (e : Point d) {t : ℝ} (ht : 0 ≤ t) :
    (unitBall d).prob {x | t ≤ inner ℝ x e} / 3 ≤ (unitBall d).prob (shellCap e t) := by
  let U := unitBall d
  let C := {x | t ≤ inner ℝ x e}
  let R := exp (-1/(2*d:ℝ))
  let B : Ball d := ⟨0, R, exp_pos _⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hr : R ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity))
  have hp : 0 < R := exp_pos _
  have hb : B.prob C ≤ U.prob C := by
    rw [← B.prob_from_unit]
    apply Ball.prob_mono
    intro z hz
    change t ≤ inner ℝ (0 + R • z) e at hz
    rw [zero_add, real_inner_smul_left] at hz
    have h0 := nonneg_of_mul_nonneg_right (ht.trans hz) hp
    exact hz.trans (mul_le_of_le_one_left h0 hr)
  have hsmall : U.prob (B.region ∩ C) ≤ (2/3:ℝ) * U.prob C := by
    calc
      _ ≤ B.radius^d * B.prob C := by
        rw [B.mass_prob]
        exact div_le_div_of_nonneg_right (measureReal_mono inter_subset_right
          ((measure_mono inter_subset_left).trans_lt B.vfinite).ne) U.mass_pos.le
      _ ≤ _ := by
        have hn : 0 ≤ U.prob C := div_nonneg measureReal_nonneg U.mass_pos.le
        refine (mul_le_mul_of_nonneg_left hb (pow_nonneg B.pos.le d)).trans
          (mul_le_mul_of_nonneg_right ?_ hn)
        change exp _ ^ d ≤ _
        rw [← exp_nat_mul, show (d:ℝ) * (-1 / (2*d:ℝ)) = -(1/2) by field_simp, exp_neg]
        exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr
          (by linarith [add_one_le_exp (1/2)])
  have hc : U.prob C ≤ U.prob (shellCap e t) + U.prob (B.region ∩ C) := by
    apply Ball.prob_cover
    intro z _ hz
    by_cases h : 1 - ‖z‖^2 ≤ 1/(d:ℝ)
    · exact Or.inl ⟨hz, h⟩
    · refine Or.inr ⟨?_, hz⟩
      change dist z 0 < R
      rw [dist_zero_right]
      apply lt_of_pow_lt_pow_left₀ 2 hp.le
      unfold R
      rw [sq (exp _), ← exp_add, show -1 / (2*d:ℝ) + -1 / (2*d:ℝ) = -(1/d) by ring]
      linarith [add_one_le_exp (-(1/(d:ℝ)))]
  change U.prob C / 3 ≤ U.prob (shellCap e t)
  linarith

theorem cap_lower {e : Point d} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1/8) (hc : (unitBall d).prob {z | t ≤ |inner ℝ z e|} ≤ 1/2) :
    exp ((d:ℝ) * (-32 * t^2)) * (1/2) ≤ (unitBall d).prob {z | 3*t ≤ inner ℝ z e} := by
  let U := unitBall d
  let R := exp (-32 * t^2)
  let B : Ball d := ⟨(4*t) • e, R, exp_pos _⟩
  have hp : 0 < R := exp_pos _
  have hr : R ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  let E := {z | t ≤ |inner ℝ z e|}
  have hm : 1/2 ≤ U.prob Eᶜ := by
    have hh := U.prob_compl E
    change U.prob E ≤ 1/2 at hc
    linarith
  rw [exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le d)).trans (B.prob_insert ?_)
  intro z hz hz'
  have hi : |inner ℝ z e| < t := lt_of_not_ge hz'
  have hA := abs_lt.mp hi
  have h1 : R * inner ℝ z e ≤ t :=
    (mul_le_mul_of_nonneg_left hA.2.le hp.le).trans (mul_le_of_le_one_left ht.le hr)
  have h2 : -t ≤ R * inner ℝ z e :=
    (le_mul_of_le_one_left (neg_nonpos.mpr ht.le) hr).trans
      (mul_le_mul_of_nonneg_left hA.1.le hp.le)
  constructor
  · have hR : R^2 ≤ 1 - 32*t^2 := by
      unfold R
      rw [sq (exp _), ← exp_add, show -32*t^2 + -32*t^2 = -(64*t^2) by ring, exp_neg]
      have h0 : 0 < 1+64*t^2 := by positivity
      rw [← one_div]
      refine (one_div_le_one_div_of_le h0 (by linarith [add_one_le_exp (64*t^2)])).trans ?_
      rw [div_le_iff₀ h0]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 64*t^2 by nlinarith)]
    rw [mem_unit]
    change ‖(4*t) • e + R • z‖ < 1
    have h3 : ‖(4*t) • e + R • z‖^2 < 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4*t),
        Real.norm_of_nonneg hp.le, he, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm z e]
      have hz2 : (R * ‖z‖)^2 < R^2 := by
        have hv := mul_lt_of_lt_one_right hp (mem_unit.mp hz)
        nlinarith [mul_nonneg hp.le (norm_nonneg z)]
      nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
    nlinarith
  · change 3*t ≤ inner ℝ ((4*t) • e + R • z) e
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    linarith

end EuclideanBallJN
