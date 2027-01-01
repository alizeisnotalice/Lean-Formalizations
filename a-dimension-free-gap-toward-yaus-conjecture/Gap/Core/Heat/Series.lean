module
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Gap.Core.Heat.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The Jacobi heat profile and all of its differentiated series -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace YauGap.Heat
variable {n : ℕ} {t : ℝ}

def series (n a b : ℕ) (t r : ℝ) := ∑' l, term n a b l t r

theorem series_deriv_t (hn : 0 < n) (a b : ℕ) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun v => series n a b v r) (series n (a+1) b t r) t := by
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun l v => term n a b l v r) (g' := fun l v => term n (a+1) b l v r)
    (majorant_summable hn (b+1+2*(a+1)) |r| (half_pos ht)) isOpen_Ioi isPreconnected_Ioi
    (fun l v _ => term_deriv_t n a b l v r)
    (fun l _ hv => term_bound hn _ _ l (mem_Ioi.mp hv).le le_rfl)
    (mem_Ioi.mpr (half_lt_self ht)) (summable_term hn a b ht r) (mem_Ioi.mpr (half_lt_self ht))

theorem series_deriv_r (hn : 0 < n) (a b : ℕ) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (series n a b t) (series n a (b+1) t r) r := by
  let R := |r|+1
  have hr : r ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun l => term n a b l t) (g' := fun l => term n a (b+1) l t)
    (majorant_summable hn (b+1+1+2*a) R ht) isOpen_Ioo isPreconnected_Ioo
    (fun l v _ => term_deriv_r n a b l t v)
    (fun l _ hv => term_bound hn _ _ l le_rfl (abs_lt.mpr hv).le)
    hr (summable_term hn a b ht r) hr

theorem series_continuousAt (hn : 0 < n) (a b : ℕ) (ht : 0 < t) (r : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => series n a b q.1 q.2) (t,r) := by
  let R := |r|+1
  let S := Ioi (t/2) ×ˢ Ioo (-R) R
  have hs : S ∈ 𝓝 (t,r) := (isOpen_Ioi.prod isOpen_Ioo).mem_nhds
    ⟨half_lt_self ht,abs_lt.mp (by unfold R; linarith)⟩
  exact (continuousOn_tsum (s := S) (fun l => (term_continuous n a b l).continuousOn)
    (majorant_summable hn (b+1+2*a) R (half_pos ht))
    (fun l q hq => term_bound hn _ _ l (mem_Ioi.mp hq.1).le (abs_lt.mpr hq.2).le)).continuousAt hs

theorem series_smooth (hn : 0 < n) (a b : ℕ) (ht : 0 < t) :
    ContDiff ℝ ∞ (series n a b t) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing b with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r =>
      (series_deriv_r hn a b ht r).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun r => (series_deriv_r hn a b ht r).differentiableAt,by simp,?_⟩
    rw [show deriv (series n a b t) = series n a (b+1) t from
      funext fun r => (series_deriv_r hn a b ht r).deriv]
    exact ih _

theorem series_equation (hn : 0 < n) (ht : 0 < t) (r : ℝ) :
    diffusion n r * series n 0 2 t r + drift n r * series n 0 1 t r = series n 1 0 t r := by
  unfold series
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_term hn 0 2 ht r).mul_left _).tsum_add ((summable_term hn 0 1 ht r).mul_left _)]
  exact tsum_congr (fun l => term_equation hn l t r)

end YauGap.Heat
