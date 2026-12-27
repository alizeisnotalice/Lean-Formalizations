module

public import EuclideanBallJN.LocalLower
public import EuclideanBallJN.GlobalLower
public import EuclideanBallJN.Truncate

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {n t δ η : ℝ}
private theorem narrow_cap_lower {e : Point d} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1/8) (hc : (unitBall d).prob {z | t/4 ≤ |inner ℝ z e|} ≤ 1/2) :
    exp ((d:ℝ) * (-8 * t^2)) * (1/2) ≤ (unitBall d).prob {z | 3*t ≤ inner ℝ z e} := by
  let U := unitBall d
  let R := exp (-8 * t^2)
  let B : Ball d := ⟨(13*t/4) • e, R, exp_pos _⟩
  have hp : 0 < R := exp_pos _
  have hr : R ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  let E := {z | t/4 ≤ |inner ℝ z e|}
  have hm : 1/2 ≤ U.prob Eᶜ := by
    have hh := U.prob_compl E
    change U.prob E ≤ 1/2 at hc
    linarith
  rw [exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le d)).trans (B.prob_insert ?_)
  intro z hz hz'
  have hi : |inner ℝ z e| < t/4 := lt_of_not_ge hz'
  have hA := abs_lt.mp hi
  have h1 : R * inner ℝ z e ≤ t/4 :=
    (mul_le_mul_of_nonneg_left hA.2.le hp.le).trans (mul_le_of_le_one_left (by positivity) hr)
  have h2 : -(t/4) ≤ R * inner ℝ z e :=
    (le_mul_of_le_one_left (show -(t/4) ≤ 0 by linarith) hr).trans
      (mul_le_mul_of_nonneg_left hA.1.le hp.le)
  constructor
  · have hR : R^2 ≤ 1 - (25/2)*t^2 := by
      unfold R
      rw [sq (exp _), ← exp_add, show -8*t^2 + -8*t^2 = -(16*t^2) by ring, exp_neg]
      have h0 : 0 < 1+16*t^2 := by positivity
      rw [← one_div]
      refine (one_div_le_one_div_of_le h0 (by linarith [add_one_le_exp (16*t^2)])).trans ?_
      rw [div_le_iff₀ h0]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 7/2 - 200*t^2 by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1/8+t by linarith)])]
    rw [mem_unit]
    change ‖(13*t/4) • e + R • z‖ < 1
    have h3 : ‖(13*t/4) • e + R • z‖^2 < 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 13*t/4),
        Real.norm_of_nonneg hp.le, he, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm z e]
      have hz2 : (R * ‖z‖)^2 < R^2 := by
        have hv := mul_lt_of_lt_one_right hp (mem_unit.mp hz)
        nlinarith [mul_nonneg hp.le (norm_nonneg z)]
      nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
    nlinarith
  · change 3*t ≤ inner ℝ ((13*t/4) • e + R • z) e
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    linarith


theorem plateau_local (hd : 1048576 ≤ d) :
    ∃ F : Point d → ℝ, Continuous F ∧
    (∀ x, 0 ≤ F x ∧ F x ≤ √(d:ℝ)*log d/2) ∧
    (∀ B : Ball d, B.region ⊆ (unitBall d).region → osc .two B F ≤ 32) ∧
    |mean (unitBall d) F| ≤ 32 ∧
    1/(6*(d:ℝ)^64) ≤ (unitBall d).prob {x | F x = √(d:ℝ)*log d/2} := by
  obtain ⟨n,t,h⟩ := parent_params hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Point d) zero_le_one
  let F := parentExample e n t
  let U := unitBall d
  have hf (B : Ball d) : MemLp F 2 (volume.restrict B.region) := B.memLp_of_continuous (parent_cont h e)
  have hH : n*log n = √(d:ℝ)*log d/2 := by rw [h.log_eq, ← h.root, sqrt_sq h.pos.le]; ring
  refine ⟨F, parent_cont h e, fun x => hH ▸ parent_range h e x, ?_, ?_, ?_⟩
  · intro B hB
    have h1 := (osc_two_sq_le (hf B) (parentConstant B e n t)).trans (parent_comparison h he.le hB)
    nlinarith only [h1]
  · have h1 := parent_comparison (B := U) h he.le (Subset.refl _)
    have h0 : parentConstant U e n t = 0 := by norm_num [parentConstant,U,unitBall]
    simp only [h0,sub_zero] at h1
    have h2 := (mean_sq_le (hf U)).trans h1
    exact abs_le.mpr ⟨by nlinarith only [h2], by nlinarith only [h2]⟩
  · have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hg : log 4 ≤ log (d:ℝ)/4 := by
      have heq : (4:ℝ)*log 4 = log ((4:ℝ)^4) := by rw [log_pow]; norm_num
      have h256 : (4:ℝ)^4 ≤ d := by norm_num; exact_mod_cast (show 256 ≤ d by omega)
      linarith [log_le_log (by norm_num : 0 < (4:ℝ)^4) h256]
    have hc := cap_abs (t := t/4) he.le (show 0 ≤ t/4 by linarith [h.tpos])
    have heq : (d:ℝ)*(-((t/4)^2)/2) = -(log d/4) := by linarith [h.square]
    rw [heq] at hc
    have hcap : U.prob {x | t/4 ≤ |inner ℝ x e|} ≤ 1/2 := by
      refine hc.trans ?_
      have hh := exp_le_exp.mpr (neg_le_neg hg)
      rw [exp_neg (log 4), exp_log (by norm_num)] at hh
      linarith
    have hm := narrow_cap_lower he h.tpos h.lt hcap
    have hs := shell_cap_prob e (show 0 ≤ 3*t by linarith [h.tpos])
    have heq' : (d:ℝ)*(-8*t^2) = -log ((d:ℝ)^64) := by rw [log_pow]; norm_num; linarith [h.square]
    rw [heq',exp_neg,exp_log (by positivity)] at hm
    refine le_trans ?_ ((unitBall d).prob_mono (E:=shellCap e (3*t)) (fun x hx => (parent_top h e x hx).trans hH))
    change 1 / (6*(d:ℝ)^64) ≤ (unitBall d).prob (shellCap e (3*t))
    have hr : 1/(6*(d:ℝ)^64) = ((d:ℝ)^64)⁻¹/6 := by ring
    rw [hr]
    linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
