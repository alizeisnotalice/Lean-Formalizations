module

public import EuclideanBallJN.GlobalLower
public import EuclideanBallJN.Truncate

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {n δ η : ℝ} {e : Point d}
private theorem select_exact_band (h : WholeParam d n δ η) (he : ‖e‖ = 1) :
    ∃ c, (1/(20*(log d)^2)) ≤ (unitBall d).prob (band n δ η c e) := by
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
  have hk' : (k:ℝ) * (1/(20*(log d)^2)) < 1/2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [show 1 < (log d)^2 by nlinarith]
  by_contra! ht
  have hs := (broad_band h he).trans ((U.prob_mono hc).trans (U.prob_iUnion S))
  have hsum : (∑ i, U.prob (S i)) ≤ ∑ _i : Fin k, (1/(20*(log d)^2)) :=
    Finset.sum_le_sum fun i _ => (ht _).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (not_lt.mpr (hs.trans hsum)) hk'


theorem plateau_global :
    ∀ᶠ d : ℕ in atTop, ∃ F : Point d → ℝ, Continuous F ∧
    (∀ x, 0 ≤ F x ∧ F x ≤ log d + log 8) ∧
    (∀ B : Ball d, osc .two B F ≤ 256) ∧
    |mean (unitBall d) F| ≤ 24 ∧
    1/(20*(log d)^2) ≤ (unitBall d).prob {x | F x = log d/2-2*log (log d)} := by
  filter_upwards [eventual_whole_params] with d hh
  obtain ⟨n,δ,η,h⟩ := hh
  have : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Point d) zero_le_one
  obtain ⟨c,hc⟩ := select_exact_band h he
  let G := wholeExample e n δ η c
  let F := fun x => G x + log 8
  let U := unitBall d
  have hcont : Continuous G := whole_cont h e c
  have hf (B : Ball d) : MemLp G 2 (volume.restrict B.region) := B.memLp_of_continuous hcont
  have h1 (B : Ball d) : Integrable G (volume.restrict B.region) := (hf B).integrable (by norm_num)
  have hl8 : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hl8' : log 8 ≤ 8 := log_le_self (by norm_num)
  have hl : 0 < log (d:ℝ) := by linarith [h.big]
  have hn : log n = log (d:ℝ)/2 := by have hh := congrArg log h.root; rw [log_pow] at hh; norm_num at hh; linarith
  have hδ : δ = 1/(log d)^2 := (eq_div_iff (by positivity)).mpr h.prod
  have hη : η = 8/n := (eq_div_iff h.pos.ne').mpr (by linarith [h.shell])
  have hH : log δ - log η + log 8 = log (d:ℝ)/2-2*log (log d) := by
    rw [hδ,hη,log_div one_ne_zero (by positivity),log_div (by norm_num) h.pos.ne',log_one,log_pow]; norm_num; linarith
  refine ⟨F,hcont.add continuous_const,?_,?_,?_,?_⟩
  · intro x
    exact ⟨add_nonneg (whole_range h e x c).1 hl8,add_le_add (whole_range h e x c).2 (le_refl _)⟩
  · intro B
    have hequiv : osc .two B F = osc .two B G := by
      simp only [osc,F,mean_add_const (h1 B),add_sub_add_right_eq_sub]
    rw [hequiv]
    exact whole_osc h he c B
  · have hh := (mean_sq_le (hf U)).trans (whole_large h he c (by norm_num [U,unitBall]))
    have hG : |mean U G| ≤ 16 := abs_le.mpr ⟨by nlinarith only [hh],by nlinarith only [hh]⟩
    change |mean U (fun x => G x + log 8)| ≤ 24
    rw [mean_add_const (h1 U)]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hl8]; linarith)
  · exact hc.trans (U.prob_mono (fun x hx => by change G x + log 8 = _; rw [show G x = log δ - log η from whole_top h e c x hx]; exact hH))

-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
