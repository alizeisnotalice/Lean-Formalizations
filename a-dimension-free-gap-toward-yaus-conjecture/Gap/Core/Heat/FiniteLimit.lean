module
public import Gap.Core.Heat.Series
public import Gap.Core.Heat.Positive
public import Gap.Core.Heat.DensityEvolution
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The positive heat kernel as a limit of normalized polynomial evolutions -/

@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace YauGap.Heat
variable {n : ℕ} {t r R : ℝ}

def finiteProfile (n N : ℕ) (t r : ℝ) := evolve n N (powerJet n 0 r) t

def profile (n : ℕ) := series n 0 0

theorem finiteProfile_eq (n N : ℕ) (t r : ℝ) :
    finiteProfile n N t r = ∑ l ∈ range (N+1), coef n N l * term n 0 0 l t r := by
  simp only [finiteProfile,evolve,term,pow_zero,one_mul,zonal]

theorem finiteProfile_continuous (n N : ℕ) (t : ℝ) : Continuous (finiteProfile n N t) := by
  simp only [show finiteProfile n N t = fun r => ∑ l ∈ range (N+1), coef n N l * term n 0 0 l t r
    from funext fun r => finiteProfile_eq n N t r]
  exact continuous_finsetSum _ fun l _ => continuous_const.mul
    ((term_continuous n 0 0 l).comp (continuous_const.prodMk continuous_id))

theorem finiteProfile_term_bound (hn : 0 < n) (N l : ℕ) (t : ℝ) (hr : |r| ≤ R) :
    ‖coef n N l * term n 0 0 l t r‖ ≤ majorant n 1 R t l := by
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (coef_nonneg _ _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (coef_le_one n N l)).trans
    (term_bound hn 0 0 l le_rfl hr)

theorem finiteProfile_bound (hn : 0 < n) (N : ℕ) (ht : 0 < t) (hr : |r| ≤ R) :
    ‖finiteProfile n N t r‖ ≤ ∑' l, majorant n 1 R t l := by
  rw [finiteProfile_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun l _ => finiteProfile_term_bound hn N l t hr)).trans ?_)
  refine (majorant_summable hn 1 R ht).sum_le_tsum _ (fun l _ => ?_)
  exact (norm_nonneg _).trans (finiteProfile_term_bound hn N l t hr)

theorem finiteProfile_limit (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    Tendsto (fun N => finiteProfile n N t r) atTop (𝓝 (profile n t r)) := by
  have hl : Tendsto (fun N => ∑' l, coef n N l * term n 0 0 l t r) atTop
      (𝓝 (∑' l, term n 0 0 l t r)) := by
    refine tendsto_tsum_of_dominated_convergence (majorant_summable hn 1 |r| ht) ?_
      (.of_forall fun N l => finiteProfile_term_bound hn N l t le_rfl)
    intro l
    simpa only [one_mul] using (coef_limit n l).mul_const (term n 0 0 l t r)
  refine hl.congr' (.of_forall fun N => ?_)
  simp only [finiteProfile_eq]
  apply tsum_eq_sum
  intro l hl
  rw [coef_vanish n (by simp only [mem_range] at hl; omega),zero_mul]

theorem profile_pos (hn : 0 < n) (ht : 0 < t) (hr : 0 ≤ r) :
    0 < profile n t r := by
  have h0 : 0 < powerJet n 0 r 0 := by simp
  obtain ⟨b,hb,he⟩ := eventually_uniform_positive hn
    (fun j => by rw [powerJet_zero]; exact power_nonneg _ _ hr) h0 ht
  exact hb.trans_le (ge_of_tendsto (finiteProfile_limit hn ht r) he)

end YauGap.Heat
