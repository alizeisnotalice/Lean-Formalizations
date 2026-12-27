module

public import EuclideanBallJN.Shell

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n w : ℝ} {e : Point d} {E : Set (Point d)}

/-- A bound on the length of the intersection with every line parallel to e. -/
def Thin (e : Point d) (w : ℝ) (E : Set (Point d)) : Prop :=
  ∀ x ∈ (unitBall d).region ∩ E, ∀ a : ℝ, w ≤ a →
    x + a • e ∉ (unitBall d).region ∩ E

theorem Thin.neg (h : Thin e w E) : Thin (-e) w E := by
  intro x hx a ha hy
  apply h _ hy a ha
  simpa [smul_neg] using hx

theorem shift_disjoint {k : ℕ} (hw : 0 < w) (h : Thin e w E)
    (i j : Fin k) (hij : i < j) (x : Point d)
    (hi : x + ((i.val:ℝ)*w) • e ∈ (unitBall d).region ∩ E)
    (hj : x + ((j.val:ℝ)*w) • e ∈ (unitBall d).region ∩ E) : False := by
  have ha : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  apply h _ hi ((j.val:ℝ)*w - (i.val:ℝ)*w) (by nlinarith)
  rwa [add_assoc, ← add_smul, add_sub_cancel]

theorem half_pack (hn : 0 < n) (hn2 : n^2 = d) (he : ‖e‖ = 1)
    (hw : 0 < w) (hE : MeasurableSet E) (h : Thin e w E) :
    (unitBall d).prob (E ∩ {x | 0 ≤ inner ℝ x e}) ≤ 2 * (n*w) := by
  let U := unitBall d
  let B : Ball d := ⟨0, exp (1/(2*d:ℝ)), exp_pos _⟩
  let F := E ∩ {x | 0 ≤ inner ℝ x e}
  let k := ⌊1 / (n*w)⌋₊ + 1
  let a (i : Fin k) : ℝ := (i.val:ℝ)*w
  let S (i : Fin k) := (fun x => x + a i • e) ⁻¹' (U.region ∩ F)
  have hd : 0 < (d:ℝ) := by rw [← hn2]; positivity
  have ha (i : Fin k) : 0 ≤ a i ∧ a i ≤ 1/n := by
    have hv : (i.val:ℝ) ≤ 1 / (n*w) := le_trans
      (Nat.cast_le.mpr (show i.val ≤ ⌊1 / (n*w)⌋₊ by exact Nat.le_of_lt_succ i.isLt))
      (Nat.floor_le (by positivity))
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hw.le, (mul_le_mul_of_nonneg_right hv hw.le).trans
      (le_of_eq (by field_simp))⟩
  have hB (i : Fin k) : S i ⊆ B.region := by
    intro x hx
    let y := x + a i • e
    have hy : y ∈ U.region ∩ F := hx
    have hy1 : ‖y‖ < 1 := mem_unit.mp hy.1
    have hy2 : 0 ≤ inner ℝ y e := hy.2.2
    change dist x 0 < exp (1/(2*d:ℝ))
    rw [dist_zero_right, show x = y - a i • e by simp [y]]
    apply lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (ha i).1, he, mul_one,
      real_inner_smul_right, sq (exp _), ← exp_add,
      show 1/(2*d:ℝ) + 1/(2*d:ℝ) = 1/d by ring]
    have hsq := pow_le_pow_left₀ (ha i).1 (ha i).2 2
    rw [div_pow, one_pow, hn2] at hsq
    nlinarith only [hsq, mul_nonneg (ha i).1 hy2, add_one_le_exp (1/(d:ℝ)),
      show ‖y‖^2 < 1 by nlinarith [norm_nonneg y]]
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi : x + a i • e ∈ U.region ∩ F := hx
    have hj : x + a j • e ∈ U.region ∩ F := hy
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact shift_disjoint hw h i j hij x ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
    · exact shift_disjoint hw h j i hij x ⟨hj.1, hj.2.1⟩ ⟨hi.1, hi.2.1⟩
  have hm (i : Fin k) : MeasurableSet (S i) :=
    (U.meas.inter (hE.inter (measurableSet_le measurable_const
      (by fun_prop : Measurable fun z => inner ℝ z e)))).preimage (by fun_prop)
  have hV (i : Fin k) : volume.real (S i) = volume.real (U.region ∩ F) :=
    congrArg ENNReal.toReal (measure_preimage_add_right volume (a i • e) (U.region ∩ F))
  have hsum : volume.real (⋃ i, S i) ≤ B.mass :=
    measureReal_mono (iUnion_subset hB) B.vfinite.ne
  rw [measureReal_iUnion_fintype hdis hm
    (fun i => ((measure_mono (hB i)).trans_lt B.vfinite).ne), B.mass_eq] at hsum
  simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hrad : B.radius^d ≤ 2 := by
    change exp _ ^ d ≤ _
    rw [← exp_nat_mul, show (d:ℝ)*(1/(2*d:ℝ)) = 1/2 by field_simp]
    exact (exp_le_exp.mpr half_le_log_two).trans_eq (exp_log (by norm_num))
  have hk : 1/(n*w) ≤ (k:ℝ) := by
    simpa [k] using (Nat.lt_floor_add_one (1/(n*w))).le
  have hfin : (1/(n*w)) * U.prob F ≤ 2 := by
    rw [Ball.prob, ← mul_div_assoc, div_le_iff₀ U.mass_pos]
    exact (mul_le_mul_of_nonneg_right hk measureReal_nonneg).trans
      (hsum.trans (mul_le_mul_of_nonneg_right hrad U.mass_pos.le))
  rw [one_div, inv_mul_eq_div] at hfin
  exact (div_le_iff₀ (by positivity)).mp hfin

theorem slab_prob (hn : 0 < n) (hn2 : n^2 = d) (he : ‖e‖ = 1)
    (hw : 0 < w) (hE : MeasurableSet E) (h : Thin e w E) :
    (unitBall d).prob E ≤ 4 * (n*w) := by
  have h1 := half_pack hn hn2 he hw hE h
  have h2 := half_pack hn hn2 (by rw [norm_neg, he]) hw hE h.neg
  refine le_trans (Ball.prob_cover ?_) (le_trans (add_le_add h1 h2) (by linarith))
  intro x _ hx
  rcases le_total 0 (inner ℝ x e) with h'|h'
  · exact Or.inl ⟨hx, h'⟩
  · exact Or.inr ⟨hx, show 0 ≤ inner ℝ x (-e) by rw [inner_neg_right]; linarith⟩

end EuclideanBallJN
