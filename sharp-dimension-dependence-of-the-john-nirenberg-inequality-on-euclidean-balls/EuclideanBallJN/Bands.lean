module

public import EuclideanBallJN.GlobalData

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n δ η : ℝ} {e : Point d}

theorem broad_band (h : WholeParam d n δ η) (he : ‖e‖ = 1) :
    1/2 ≤ (unitBall d).prob (band n 4 η 0 e) := by
  let U := unitBall d
  let C := {z | 4/n ≤ |inner ℝ z e|}
  let R := {z : Point d | η/n ≤ 1 - ‖z‖^2}
  have hn := h.pos
  have hc : U.prob C ≤ 2/9 := by
    refine (cap_abs he.le (show 0 ≤ 4/n by positivity)).trans ?_
    rw [show (d:ℝ) * (-((4/n)^2)/2) = -8 by rw [← h.root]; field_simp; ring,
      exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 8]
  have hr : U.prob R ≤ 1/5 := by
    refine (radial_tail d (η/n)).trans ?_
    rw [show (d:ℝ) * (-(η/n)/2) = -4 by
      rw [← h.root, show n^2 * (-(η/n)/2) = -(n*η)/2 by field_simp, h.shell]; norm_num,
      exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 4]
  have hb : U.prob (band n 4 η 0 e)ᶜ ≤ U.prob C + U.prob R := by
    apply Ball.prob_cover
    intro z hz hz'
    by_contra! hk
    have h1 : |inner ℝ z e| < 4/n := lt_of_not_ge hk.1
    have h2 : 1-‖z‖^2 < η/n := lt_of_not_ge hk.2
    apply hz'
    constructor
    · rw [coord, sub_zero, abs_mul, abs_of_pos hn, mul_comm]
      exact ((lt_div_iff₀ hn).mp h1).le
    · have hu : ‖z‖^2 - 1 ≤ 0 := by nlinarith [mem_unit.mp hz, norm_nonneg z]
      rw [radial, abs_mul, abs_of_pos hn, abs_of_nonpos hu, neg_sub, mul_comm]
      exact ((lt_div_iff₀ hn).mp h2).le
  change 1/2 ≤ U.prob (band n 4 η 0 e)
  linarith [U.prob_compl (band n 4 η 0 e)]

theorem Ball.prob_iUnion {ι : Type} [Fintype ι] (B : Ball d) (S : ι → Set (Point d)) :
    B.prob (⋃ i, S i) ≤ ∑ i, B.prob (S i) := by
  simp only [← Ball.law_real]
  exact measureReal_iUnion_fintype_le S

theorem pick_band (h : WholeParam d n δ η) (he : ‖e‖ = 1) :
    ∃ c, exp (-(3 * log (log d))) ≤ (unitBall d).prob (band n δ η c e) := by
  let U := unitBall d
  let k := ⌊8/δ⌋₊ + 1
  let S (i : Fin k) := band n δ η (-4 + (i.val:ℝ) * δ) e
  have hδ := h.width
  have hc : band n 4 η 0 e ⊆ ⋃ i, S i := by
    intro x hx
    have hx' := hx.1
    rw [sub_zero, abs_le] at hx'
    let y := (coord n e x + 4) / δ
    have hy : 0 ≤ y := div_nonneg (by linarith) hδ.le
    have hy' : y ≤ 8/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    let i : Fin k := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hy')⟩
    refine mem_iUnion.mpr ⟨i, ?_, hx.2⟩
    have h0 : (i.val:ℝ) * δ ≤ coord n e x + 4 := (le_div_iff₀ hδ).mp (Nat.floor_le hy)
    have h1 : coord n e x + 4 < ((i.val:ℝ)+1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hl := h.big
  have hl0 : 0 < log d := by linarith
  have hk : (k:ℝ) ≤ 8 * (log d)^2 + 1 := by
    have h1 : 8/δ = 8*(log d)^2 := (div_eq_iff hδ.ne').mpr (by linarith [h.prod])
    unfold k
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left ((Nat.floor_le (by positivity : 0 ≤ 8/δ)).trans_eq h1) _
  have hk' : (k:ℝ) * exp (-(3 * log (log d))) < 1/2 := by
    rw [exp_neg, show 3 * log (log d) = log ((log d)^3) by rw [log_pow]; norm_num,
      exp_log (by positivity), ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith only [hk, mul_le_mul_of_nonneg_right hl (sq_nonneg (log d)),
      show 1 ≤ (log d)^2 by nlinarith]
  by_contra! ht
  have hs := (broad_band h he).trans ((U.prob_mono hc).trans (U.prob_iUnion S))
  have hsum : (∑ i, U.prob (S i)) ≤ ∑ _i : Fin k, exp (-(3 * log (log d))) :=
    Finset.sum_le_sum fun i _ => (ht _).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (not_lt.mpr (hs.trans hsum)) hk'

end EuclideanBallJN
