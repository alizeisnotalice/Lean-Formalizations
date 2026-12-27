module

public import Mathlib
public import R274.ActualEquations

@[expose] public section

/-!
# Sharp Exponential Concentration on the Boolean Cube

Peng, Tang and Zheng, Hexagon 2612.07288v2. This preprint has an unnumbered
main result. Its tags (PS) and (1)–(9) are retained in the declarations below.
All logarithms are natural. Cube polynomials may have complex coefficients.
-/

noncomputable section

open Filter
open scoped Topology

namespace PTZ.R274
/-- Vertices of the n-dimensional Boolean cube, with false encoding zero. -/
abbrev Cube (n : ℕ) := Fin n → Bool
/-- The Walsh character indexed by S. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, if x i = true then (-1 : ℂ) else 1
/-- Exact membership in the complex span of Walsh characters of cardinality at most d. -/
def DegreeLE {n : ℕ} (d : ℕ) (f : Cube n → ℂ) : Prop :=
  ∃ a : Finset (Fin n) → ℂ, ∀ x : Cube n,
    f x = ∑ S : Finset (Fin n), if S.card ≤ d then a S * walsh S x else 0
/-- Maximum modulus on the entire finite cube. -/
def peak {n : ℕ} (f : Cube n → ℂ) : ℝ := ⨆ x : Cube n, ‖f x‖
/-- Counting-measure L¹ norm, without normalization. -/
def mass {n : ℕ} (f : Cube n → ℂ) : ℝ := ∑ x : Cube n, ‖f x‖
/-- The set of attainable L∞ to probability-L¹ ratios for nonzero polynomials. -/
def ratios (n d : ℕ) : Set ℝ :=
  {z | ∃ f : Cube n → ℂ, f ≠ 0 ∧ DegreeLE d f ∧ z = peak f / (mass f / 2 ^ n)}
/-- The optimal normalized norm ratio N_{n,d}. -/
def optimum (n d : ℕ) : ℝ := sSup (ratios n d)
/-- The cumulative binomial coefficient D_{n,j} including both endpoints. -/
def D (n j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (Nat.choose n i : ℝ)
/-- Binary entropy in natural units, with endpoint terms zero by the convention for log 0. -/
def entropy (t : ℝ) : ℝ := -t * Real.log t - (1 - t) * Real.log (1 - t)
/-- The weight w_k on Hamming spheres. -/
def w (n k : ℕ) : ℝ := Nat.choose n k
/-- The additional-coordinate weight W_k used for transport. -/
def W (n k : ℕ) : ℝ := Nat.choose (n + 1) k
/-- The signed univariate L¹ objective with counting weights. -/
def cost (n : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)|
/-- Root lists in increasing order, using indices 0 through d−1 for r₁ through r_d. -/
def GridRoots {d : ℕ} (n : ℕ) (r : Fin d → ℕ) : Prop :=
  StrictMono r ∧ ∀ i, 1 ≤ r i ∧ r i ≤ n
/-- Polynomial in (2), normalized at zero, including the empty product. -/
def rootPolynomial {d : ℕ} (r : Fin d → ℕ) : Polynomial ℝ :=
  ∏ i : Fin d, (1 - Polynomial.C ((r i : ℝ)⁻¹) * Polynomial.X)
/-- Value of the full product polynomial at an integer grid point. -/
def value {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  (rootPolynomial r).eval (k : ℝ)
/-- First alternating subproduct P₁, using odd one-based root labels. -/
def oddProduct {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  ∏ i : Fin d, if i.val % 2 = 0 then 1 - (k : ℝ) / r i else 1
/-- Second alternating subproduct P₂, using even one-based root labels. -/
def evenProduct {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  ∏ i : Fin d, if i.val % 2 = 1 then 1 - (k : ℝ) / r i else 1
/-- An even-subproduct root interior to a step-two sequence in one consecutive block. -/
def Interior {d : ℕ} (n : ℕ) (r : Fin d → ℕ) (k : ℕ) : Prop :=
  3 ≤ k ∧ k + 2 ≤ n ∧
  (∀ j : ℕ, k - 2 ≤ j → j ≤ k + 2 → value r j = 0) ∧
  evenProduct r (k - 2) = 0 ∧ evenProduct r k = 0 ∧ evenProduct r (k + 2) = 0
/-- Largest odd integer at most a when a is positive, with zero at a = 0. -/
def lastOdd (a : ℕ) : ℕ := a - (a + 1) % 2
/-- The weighted alternating square W_k P₁(k)². -/
def weighted {d : ℕ} (n : ℕ) (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  W n k * oddProduct r k ^ 2
/-- The truncated Walsh kernel of order m used to attain the lower estimate. -/
def truncated (n m : ℕ) (x : Cube n) : ℂ :=
  ∑ S : Finset (Fin n), if S.card ≤ m then walsh S x else 0

open _root_.R274
open Finset Topology
set_option maxHeartbeats 2000000
private lemma walsh_eq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x = walshCharC S x := by
  unfold walsh walshCharC walshChar
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp
private lemma degree_iff {n d : ℕ} (f : Cube n → ℂ) :
    DegreeLE d f ↔ HasDegreeLe n d f := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun S => if S.card ≤ d then a S else 0, ?_, ?_⟩
    · intro S hS
      simp [not_le.mpr hS]
    · intro x
      rw [ha x]
      simp only [walsh_eq, ite_mul, zero_mul]
  · rintro ⟨a,ha,hf⟩
    refine ⟨a, fun x => ?_⟩
    rw [hf x]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : S.card ≤ d
    · simp [h, walsh_eq]
    · simp [h, ha S (lt_of_not_ge h)]
private lemma peak_eq {n : ℕ} (f : Cube n → ℂ) : peak f = ‖f‖ := by
  obtain ⟨x,hx⟩ := cubeSupNorm_attained f
  apply le_antisymm
  · exact ciSup_le fun y => norm_le_pi_norm f y
  · rw [hx]
    exact le_ciSup (Set.finite_range (fun y => ‖f y‖)).bddAbove x
private lemma optimum_eq (n d : ℕ) : optimum n d = actualN n d := by
  unfold optimum ratios actualN
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, degree_iff, peak_eq, mass, cubeL1_eq_average,
    div_eq_mul_inv, mul_comm, and_left_comm]
private lemma D_eq (n j : ℕ) : D n j = (_root_.R274.D n j : ℝ) := by
  simp [D, _root_.R274.D]
private lemma entropy_eq {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    entropy x = binEntropy x := by
  unfold entropy binEntropy
  split
  · rename_i h
    rcases h with h | h
    · simp [le_antisymm h hx]
    · simp [le_antisymm hy h]
  · rfl
private lemma root_eq {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) :
    rootPolynomial r = polyOfRoots (rootSet r) := by
  unfold rootPolynomial polyOfRoots rootSet
  rw [Finset.prod_image (fun _ _ _ _ h => hr.injective h)]
private lemma odd_eq {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) (k : ℕ) :
    oddProduct r k = (polyOfRoots (oddRoots r)).eval (k : ℝ) := by
  rw [eval_polyOfRoots, oddRoots, Finset.prod_image (fun _ _ _ _ h => hr.injective h),
    Finset.prod_filter] <;> rfl
private lemma even_eq {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) (k : ℕ) :
    evenProduct r k = (polyOfRoots (evenRoots r)).eval (k : ℝ) := by
  rw [eval_polyOfRoots, evenRoots, Finset.prod_image (fun _ _ _ _ h => hr.injective h),
    Finset.prod_filter] <;> rfl
private lemma root_iff {n d : ℕ} {r : Fin d → ℕ} (hr : GridRoots n r) (k : ℕ) :
    value r k = 0 ↔ k ∈ rootSet r := by
  rw [value, root_eq hr.1]
  have hpos : ∀ j ∈ rootSet r, 0 < j := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact (hr.2 i).1
  constructor
  · intro hz
    by_contra hout
    exact eval_roots_nonzero hpos hout hz
  · intro hk
    rw [eval_polyOfRoots]
    apply Finset.prod_eq_zero hk
    rw [div_self (by exact_mod_cast (hpos k hk).ne' : (k : ℝ) ≠ 0), sub_self]
private lemma even_mem {n d : ℕ} {r : Fin d → ℕ} (hr : GridRoots n r)
    {k : ℕ} (hk : evenProduct r k = 0) : k ∈ evenRoots r := by
  rw [even_eq hr.1] at hk
  by_contra h
  refine eval_roots_nonzero ?_ h hk
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact (hr.2 i).1
private lemma interior_mem {n d : ℕ} {r : Fin d → ℕ} (hr : GridRoots n r)
    {k : ℕ} (hk : Interior n r k) :
    k - 1 ∈ oddRoots r ∧ k + 1 ∈ oddRoots r ∧ k ∉ oddRoots r := by
  obtain ⟨h3,_,h,h2,h0,_⟩ := hk
  have he := even_mem hr h0
  have hprev := even_mem hr h2
  have hh : ∀ j, k - 2 ≤ j → j ≤ k + 2 → j ∈ rootSet r :=
    fun j hj hj' => (root_iff hr j).mp (h j hj hj')
  have hleft := (consecutive_root_parity hr.1 (hh (k - 2) le_rfl (by omega))
    (hh (k - 2 + 1) (by omega) (by omega))).1 hprev
  rw [show k - 2 + 1 = k - 1 by omega] at hleft
  exact ⟨hleft, (consecutive_root_parity hr.1 (hh k (by omega) (by omega))
    (hh (k + 1) (by omega) (by omega))).1 he,
    fun hodd => Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr.1) hodd he⟩
private lemma tendsto_log_add_two_div_atTop :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      0 ≤ Real.log ((n : ℝ) + 2) / (n : ℝ) ∧
      Real.log ((n : ℝ) + 2) / (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    constructor
    · exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hn_pos)
    · -- log(x) = 2 * log(√x) ≤ 2 * √x; for x = n + 2 ≤ 3 * n, √(n+2) ≤ 2 * √n
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
        have hpos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
        have hsq : (Real.sqrt ((n : ℝ) + 2)) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by linarith)
        have h1 : Real.log (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt ((n : ℝ) + 2) - 1 :=
          Real.log_le_sub_one_of_pos hpos
        have h2 : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
          rw [← hsq, Real.log_pow]; norm_num
        linarith
      have hsqrt_le : Real.sqrt ((n : ℝ) + 2) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (n : ℝ) + 2 ≤ 4 * (n : ℝ) := by linarith
        calc Real.sqrt ((n : ℝ) + 2)
            ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hnum : Real.log ((n : ℝ) + 2) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith [hnum, hsq]
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      (fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm)
  have hzero_up : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_up ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).2

private lemma odd_distance_bound {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (h1 : 1 ∈ S) (hle : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y) :
    (((lastOdd M : ℝ)) + 2) / (lastOdd M : ℝ) ≤ ∏ x ∈ S, |1 - 4 / ((x : ℝ) ^ 2)| := by
  let p := S.card
  let e := S.orderIsoOfFin rfl
  have hp : 1 ≤ p := Finset.one_le_card.mpr ⟨1, h1⟩
  have hprod : ∏ x ∈ S, |1 - 4 / ((x : ℝ) ^ 2)| =
      ∏ j : Fin p, |1 - 4 / (((e j).val : ℝ) ^ 2)| := by
    rw [← Finset.prod_attach S (fun x => |1 - 4 / ((x : ℝ) ^ 2)|)]
    exact (Equiv.prod_comp e.toEquiv (fun x : S => |1 - 4 / ((x.val : ℝ) ^ 2)|)).symm
  have he0 : (e ⟨0, hp⟩).val = 1 := by
    have hge := (hle (e ⟨0, hp⟩).val (e ⟨0, hp⟩).property).1
    have hle1 : (e ⟨0, hp⟩).val ≤ 1 := by
      let idx := e.symm ⟨1, h1⟩
      have h0 : (⟨0, hp⟩ : Fin p) ≤ idx := Nat.zero_le idx.val
      have := e.monotone h0
      rw [show e idx = ⟨1, h1⟩ from e.apply_symm_apply _] at this
      exact this
    omega
  have hge_odd : ∀ j : Fin p, 2 * j.val + 1 ≤ (e j).val := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp [he0]
    | succ j ih =>
      have hprev := ih (by omega)
      have hlt : (e ⟨j, by omega⟩).val < (e ⟨j + 1, hj⟩).val :=
        e.strictMono (by simp [Fin.lt_def])
      have hgap := hsep _ (e ⟨j, by omega⟩).property _ (e ⟨j + 1, hj⟩).property hlt
      simp only [Fin.val_mk] at hprev ⊢; omega
  let m := (M - 1) / 2
  have hp_le : p ≤ m + 1 := by
    have hlast := hge_odd ⟨p - 1, Nat.sub_lt hp one_pos⟩
    have hlast_le := (hle _ (e ⟨p - 1, Nat.sub_lt hp one_pos⟩).property).2
    simp at hlast
    omega
  have hstep1 : ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤
      ∏ j : Fin p, |1 - 4 / (((e j).val : ℝ) ^ 2)| := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) p]
    apply Finset.prod_le_prod₀
    · intro j _; exact abs_nonneg _
    · intro j _
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, hp⟩ := Fin.ext hj0
        subst hjeq
        simp [he0]
      · have hodd_ge3 : (3 : ℝ) ≤ (2 * j.val + 1 : ℝ) := by
          have : 3 ≤ 2 * j.val + 1 := by omega
          exact_mod_cast this
        have he_ge : (2 * j.val + 1 : ℝ) ≤ ((e j).val : ℝ) := by
          exact_mod_cast hge_odd j
        have hpos1 : (0 : ℝ) < 1 - 4 / ((2 * j.val + 1 : ℝ) ^ 2) := by
          have hsq : (9 : ℝ) ≤ (2 * j.val + 1 : ℝ) ^ 2 := by nlinarith
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        have hdiv_le : 4 / (((e j).val : ℝ) ^ 2) ≤ 4 / ((2 * j.val + 1 : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
        have hpos2 : (0 : ℝ) < 1 - 4 / (((e j).val : ℝ) ^ 2) := by linarith
        rw [abs_of_pos hpos1, abs_of_pos hpos2]
        linarith
  have hstep2 : ∏ j ∈ Finset.range (m + 1), |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤
      ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| := by
    have hsub : Finset.range p ⊆ Finset.range (m + 1) := Finset.range_mono hp_le
    rw [← Finset.prod_sdiff hsub]
    have hextra : ∏ j ∈ Finset.range (m + 1) \ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro j _; exact abs_nonneg _
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        have hj_ge1 : 1 ≤ j := by omega
        have hodd_ge3 : (3 : ℝ) ≤ (2 * j + 1 : ℝ) := by
          have : 3 ≤ 2 * j + 1 := by omega
          exact_mod_cast this
        have hpos1 : (0 : ℝ) < 1 - 4 / ((2 * j + 1 : ℝ) ^ 2) := by
          have hsq : (9 : ℝ) ≤ (2 * j + 1 : ℝ) ^ 2 := by nlinarith
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        rw [abs_of_pos hpos1]
        have : (0 : ℝ) ≤ 4 / ((2 * j + 1 : ℝ) ^ 2) := by positivity
        linarith
    have hnn : 0 ≤ ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| :=
      Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    calc (∏ j ∈ Finset.range (m + 1) \ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) *
          (∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|)
        ≤ 1 * (∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) :=
          mul_le_mul_of_nonneg_right hextra hnn
      _ = _ := one_mul _
  have hm' : lastOdd M = 2 * m + 1 := by unfold lastOdd; dsimp [m]; omega
  rw [hprod, hm']
  push_cast
  rw [show (2 * (m : ℝ) + 1) + 2 = 2 * (m : ℝ) + 3 by ring, ← prod_odd_factor m]
  exact le_trans hstep2 hstep1
private lemma odd_distance_ratio {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hkm1 : k - 1 ∈ oddRoots r) (hkp1 : k + 1 ∈ oddRoots r)
    (hk_not : k ∉ oddRoots r) :
    (((lastOdd (k - 1) : ℝ) + 2) / (lastOdd (k - 1) : ℝ)) *
      (((lastOdd (n - k) : ℝ) + 2) / (lastOdd (n - k) : ℝ)) *
      ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      |(polyOfRoots (oddRoots r)).eval ((k - 2 : ℕ) : ℝ) *
       (polyOfRoots (oddRoots r)).eval ((k + 2 : ℕ) : ℝ)| := by
  let P1 := polyOfRoots (oddRoots r)
  have hP1k_ne : P1.eval (k : ℝ) ≠ 0 := by
    rw [eval_polyOfRoots, Finset.prod_ne_zero_iff]
    intro a ha heq
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have : (k : ℝ) / (a : ℝ) = 1 := by linarith
    have : (k : ℝ) = (a : ℝ) := (div_eq_one_iff_eq (ne_of_gt ha_pos)).mp this
    have : k = a := by exact_mod_cast this
    subst this
    exact hk_not ha
  have hP1k_sq_pos : 0 < (P1.eval (k : ℝ)) ^ 2 := sq_pos_of_ne_zero hP1k_ne
  rw [← le_div_iff₀ hP1k_sq_pos]
  have hratio : |P1.eval ((k - 2 : ℕ) : ℝ) * P1.eval ((k + 2 : ℕ) : ℝ)| / (P1.eval (k : ℝ)) ^ 2 =
      ∏ a ∈ oddRoots r, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| := by
    simp only [P1, eval_polyOfRoots, abs_mul, Finset.abs_prod, sq, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have hka_ne : (k : ℝ) - (a : ℝ) ≠ 0 := by
      intro heq
      have : k = a := by exact_mod_cast (sub_eq_zero.mp heq)
      subst this; exact hk_not ha
    have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk2]; norm_num
    have hkp2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hkm2, hkp2]
    have h1 : 1 - ((k : ℝ) - 2) / (a : ℝ) = ((a : ℝ) - ((k : ℝ) - 2)) / (a : ℝ) := by field_simp
    have h2 : 1 - ((k : ℝ) + 2) / (a : ℝ) = ((a : ℝ) - ((k : ℝ) + 2)) / (a : ℝ) := by field_simp
    have h3 : 1 - (k : ℝ) / (a : ℝ) = ((a : ℝ) - (k : ℝ)) / (a : ℝ) := by field_simp
    rw [h1, h2, h3, abs_div, abs_div, abs_of_pos ha_pos]
    have hden : (a : ℝ) - (k : ℝ) ≠ 0 := by intro heq; exact hka_ne (by linarith)
    have hsq : |((a : ℝ) - ((k : ℝ) - 2)) * ((a : ℝ) - ((k : ℝ) + 2))| /
        (((a : ℝ) - (k : ℝ)) * ((a : ℝ) - (k : ℝ))) =
        |1 - 4 / (((k : ℝ) - (a : ℝ)) * ((k : ℝ) - (a : ℝ)))| := by
      have hpos_den : 0 < ((a : ℝ) - (k : ℝ)) * ((a : ℝ) - (k : ℝ)) := mul_self_pos.mpr hden
      rw [← abs_of_pos hpos_den, ← abs_div]
      congr 1
      field_simp
      ring
    rw [← hsq, abs_mul]
    field_simp
  rw [hratio]
  let sL := (oddRoots r).filter (fun a => a < k)
  let sR := (oddRoots r).filter (fun a => k < a)
  have hpart : oddRoots r = sL ∪ sR := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, sL, sR]
    constructor
    · intro ha
      have hne : a ≠ k := fun h => hk_not (h ▸ ha)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_filter, sL, sR] at ha1 ha2
    omega
  rw [hpart, Finset.prod_union hdisj]
  let SL := sL.image (fun a => k - a)
  have hL_eq : ∏ a ∈ sL, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| =
      ∏ x ∈ SL, |1 - 4 / ((x : ℝ) ^ 2)| := by
    symm
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro a ha
      have hlt : a < k := (Finset.mem_filter.mp ha).2
      rw [Nat.cast_sub (le_of_lt hlt)]
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change k - a = k - b at heq
      omega
  have hL_bound : ((lastOdd (k - 1) : ℝ) + 2) / (lastOdd (k - 1) : ℝ) ≤
      ∏ x ∈ SL, |1 - 4 / ((x : ℝ) ^ 2)| := by
    apply odd_distance_bound (by omega)
    · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr ⟨hkm1, by omega⟩, by omega⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_lt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).1
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_lt⟩
      rcases Finset.mem_filter.mp hb with ⟨hbR, hb_lt⟩
      have hba : b < a := by omega
      have hgap := oddRoots_sep hr_mono hbR haR hba
      omega
  let SR := sR.image (fun a => a - k)
  have hR_eq : ∏ a ∈ sR, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| =
      ∏ x ∈ SR, |1 - 4 / ((x : ℝ) ^ 2)| := by
    symm
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro a ha
      have hlt : k < a := (Finset.mem_filter.mp ha).2
      rw [Nat.cast_sub (le_of_lt hlt)]
      have : ((a : ℝ) - (k : ℝ)) ^ 2 = ((k : ℝ) - (a : ℝ)) ^ 2 := by ring
      rw [this]
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - k = b - k at heq
      omega
  have hR_bound : ((lastOdd (n - k) : ℝ) + 2) / (lastOdd (n - k) : ℝ) ≤
      ∏ x ∈ SR, |1 - 4 / ((x : ℝ) ^ 2)| := by
    apply odd_distance_bound (by omega)
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_filter.mpr ⟨hkp1, by omega⟩, by omega⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_gt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).2
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_gt⟩
      rcases Finset.mem_filter.mp hb with ⟨hbR, hb_gt⟩
      have hab : a < b := by omega
      have hgap := oddRoots_sep hr_mono haR hbR hab
      omega
  rw [hL_eq, hR_eq]
  exact mul_le_mul hL_bound hR_bound (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

/-- (PS), with a single error sequence o(n) for each fixed δ, uniform in the degree
and all complex inputs, and the unnormalized sum on the right. -/
theorem polyanskiy_samorodnitsky (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ error : ℕ → ℝ, Tendsto (fun n : ℕ => error n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ (n d : ℕ), (d : ℝ) ≤ δ * n → ∀ f : Cube n → ℂ, DegreeLE d f →
        peak f ≤ Real.exp (-(n : ℝ) * (Real.log 2 - entropy (δ / 2)) + error n) * mass f := by
  refine ⟨fun n => 20 * Real.log ((n : ℝ) + 2), ?_, ?_⟩
  · simpa only [mul_div_assoc, mul_zero] using
      (tendsto_log_add_two_div_atTop.const_mul (20 : ℝ))
  · intro n d hd f hf
    rw [peak_eq, entropy_eq (by linarith [hδ.1]) (by linarith [hδ.2])]
    by_cases hn : 1 ≤ n
    · exact actual_PS_fixed_delta hn hδ hd f ((degree_iff f).mp hf)
    · have hn0 : n = 0 := by omega
      subst n
      obtain ⟨x,hx⟩ := cubeSupNorm_attained f
      rw [hx]
      have he : (1 : ℝ) ≤ Real.exp (-(↑(0 : ℕ) : ℝ) * (Real.log 2 - binEntropy (δ / 2))
          + 20 * Real.log ((↑(0 : ℕ) : ℝ) + 2)) := by
        apply Real.one_le_exp
        norm_num <;> positivity
      exact (Finset.single_le_sum (f := fun y => ‖f y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ x)).trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) he)
/-- (1), with floor and ceiling encoded by natural division for 0 ≤ d ≤ n. -/
theorem finite_estimate (n d : ℕ) (hd : d ≤ n) :
    D n (d / 2) ≤ optimum n d ∧
    optimum n d ≤ ((n : ℝ) + 2) ^ 17 * D n ((d + 1) / 2) := by
  rw [D_eq, D_eq, optimum_eq]
  exact actual_equation_1 hd
/-- Uniform O(log(n+2)) error in the exponent, for positive n and all 0 ≤ d ≤ n. -/
theorem uniform_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ), 1 ≤ n → d ≤ n →
      |Real.log (optimum n d) - (n : ℝ) * entropy ((d : ℝ) / (2 * (n : ℝ)))| ≤
        C * Real.log ((n : ℝ) + 2) := by
  refine ⟨20, by norm_num, ?_⟩
  intro n d hn hd
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (d : ℝ) ≤ n := by exact_mod_cast hd
  rw [optimum_eq, entropy_eq (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))]
  exact actual_entropy_log_bound hn hd
/-- The limit following (1) for every degree sequence whose relative degree tends to δ. -/
theorem entropy_limit (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ n → d n ≤ n)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => Real.log (optimum n (d n)) / (n : ℝ)) atTop (𝓝 (entropy (δ / 2))) := by
  rw [entropy_eq (by linarith [hδ.1]) (by linarith [hδ.2])]
  simp only [optimum_eq]
  let e : ℕ → ℕ := fun n => min (d n) n
  have he : ∀ᶠ n in atTop, e n = d n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact min_eq_left (hd n hn)
  have helim : Tendsto (fun n : ℕ => (e n : ℝ) / (n : ℝ)) atTop (𝓝 δ) := by
    apply hlim.congr'
    filter_upwards [he] with n hn
    rw [hn]
  apply (actual_PS_limit (d := e) (fun n => min_le_right _ _) hδ helim).congr'
  filter_upwards [he] with n hn
  rw [hn]
/-- Section 2 reduces the optimum to a normalized real minimizer.
Formula (2) expresses the chosen minimizer by its d distinct grid roots. -/
theorem grid_minimizer (n d : ℕ) (hd : d ≤ n) :
    ∃ r : Fin d → ℕ, GridRoots n r ∧
      (rootPolynomial r).natDegree = d ∧ value r 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → (value r k = 0 ↔ ∃ i, r i = k)) ∧
      (∀ P : Polynomial ℝ, P.natDegree ≤ d → P.eval 0 = 1 →
        cost n (rootPolynomial r) ≤ cost n P) ∧
      optimum n d = 2 ^ n / cost n (rootPolynomial r) := by
  obtain ⟨r,hmono,hmem,hmin⟩ := exists_minimizer_with_d_roots hd
  have hr : GridRoots n r := ⟨hmono,hmem⟩
  let P := rootPolynomial r
  have h0 : P.eval 0 = 1 := by rw [show P = _ from root_eq hmono, eval_polyOfRoots_zero]
  have hdeg : P.natDegree = d := by
    have hcard : (rootSet r).card = d := by
      rw [rootSet, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    apply le_antisymm
    · rw [show P = _ from root_eq hmono]
      exact (natDegree_polyOfRoots_le _).trans hcard.le
    · by_contra! ht
      have hc : P.natDegree < ((rootSet r).image (fun j : ℕ => (j : ℝ))).card := by
        rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℝ)),hcard]
        exact ht
      have hz : P = 0 := by
        apply eq_zero_of_eval_eq_zero_on_finset le_rfl hc
        intro x hx
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
        exact (root_iff hr k).mpr hk
      simp [hz] at h0
  have hmin' : ∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → cost n P ≤ cost n Q := by
    rw [show P = _ from root_eq hmono]
    exact hmin
  let g : Cube n → ℂ := fun x => Complex.ofReal (P.eval (hammingWeight x : ℝ))
  have hg : DegreeLE d g := by
    apply (degree_iff g).mpr
    rw [← hdeg]
    obtain ⟨a,ha,hf⟩ := hasRealDegreeLe_eval_hammingWeight n P
    refine ⟨fun S => (a S : ℂ), fun S hS => by simp [ha S hS], ?_⟩
    intro x
    have h := congrArg (fun t : ℝ => (t : ℂ)) (hf x)
    simpa only [g, Complex.ofReal_sum, Complex.ofReal_mul, walshCharC] using h
  have hg0 : g (zeroVec n) = 1 := by simp [g, hammingWeight_zeroVec, h0]
  have hm : mass g = cost n P := by
    simpa only [mass, g, Complex.norm_real, Real.norm_eq_abs, cost, w, _root_.R274.w] using
      sum_cube_of_hammingWeight (n := n) (fun k => |P.eval (k : ℝ)|)
  have hp : 0 < cost n P := by
    rw [← hm]
    exact (norm_pos_iff.mpr (show g (zeroVec n) ≠ 0 by rw [hg0]; norm_num)).trans_le
      (Finset.single_le_sum (fun x _ => norm_nonneg (g x)) (Finset.mem_univ (zeroVec n)))
  have hle : ∀ z ∈ ratios n d, z ≤ (2 : ℝ) ^ n / cost n P := by
    rintro z ⟨f,hf0,hf,rfl⟩
    obtain ⟨x,hx⟩ := cubeSupNorm_attained f
    have hx0 : f x ≠ 0 := by
      intro h
      exact hf0 (norm_eq_zero.mp (by rw [hx,h,norm_zero]))
    obtain ⟨Q,hQ,hQ0,hb⟩ := symmetrize_complex ((degree_iff f).mp hf) hx0
    have hb' : cost n P * ‖f x‖ ≤ mass f :=
      (le_div_iff₀ (norm_pos_iff.mpr hx0)).mp ((hmin' Q hQ hQ0).trans hb)
    have hm' : 0 < mass f := (mul_pos hp (norm_pos_iff.mpr hx0)).trans_le hb'
    rw [peak_eq,hx,div_le_div_iff₀ (by positivity) hp, mul_div_cancel₀ _ (by positivity : (2 : ℝ)^n ≠ 0),
      mul_comm]
    exact hb'
  have hpeak : 1 ≤ peak g := by
    rw [peak_eq]
    simpa [hg0] using norm_le_pi_norm g (zeroVec n)
  have hne : g ≠ 0 := by intro h; simp [h] at hg0
  have hgmem : peak g / (mass g / 2 ^ n) ∈ ratios n d := ⟨g,hne,hg,rfl⟩
  have heq : peak g / (mass g / 2 ^ n) = 2 ^ n / cost n P := by
    refine le_antisymm (hle _ hgmem) ?_
    rw [hm, div_le_div_iff₀ hp (by positivity), mul_div_cancel₀ _ (by positivity : (2 : ℝ)^n ≠ 0)]
    exact le_mul_of_one_le_left hp.le hpeak
  rw [heq] at hgmem
  have hopt : optimum n d = 2 ^ n / cost n P :=
    (show IsGreatest (ratios n d) (2 ^ n / cost n P) from
      ⟨hgmem, fun _ h => hle _ h⟩).csSup_eq
  refine ⟨r, hr, hdeg, ?_, ?_, hmin', hopt⟩
  · simpa only [value, Nat.cast_zero] using (show (rootPolynomial r).eval 0 = 1 from h0)
  · intro k _ _
    rw [root_iff hr, rootSet]
    simp
/-- The alternating factorization, including d = 0. -/
theorem split_product {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) (k : ℕ) :
    value r k = oddProduct r k * evenProduct r k := by
  rw [value, root_eq hr.1, polyOfRoots_split hr.1, Polynomial.eval_mul,
    odd_eq hr.1, even_eq hr.1]
/-- (3), relative subproduct bound at every nonroot of the full polynomial. -/
theorem outside_ratio {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) (hn : 1 ≤ n)
    (k : ℕ) (hk : k ≤ n) (hout : value r k ≠ 0) :
    |oddProduct r k / evenProduct r k| ≤ (n : ℝ) ^ 4 ∧
    oddProduct r k ^ 2 ≤ (n : ℝ) ^ 4 * |value r k| := by
  have ho : k ∉ rootSet r := fun h => hout ((root_iff hr k).mpr h)
  rw [odd_eq hr.1, even_eq hr.1, value, root_eq hr.1]
  exact ⟨actual_equation_3 hn hr.1 hr.2 hk ho, outside_root_sq_bound hn hr.1 hr.2 hk ho⟩
/-- (4), both weight comparisons and the exact extra-coordinate multiplier. -/
theorem weight_comparison (n k : ℕ) (hk : k ≤ n) :
    w n k ≤ W n k ∧
    W n k = ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * w n k ∧
    W n k ≤ ((n : ℝ) + 1) * w n k := by
  obtain ⟨a,b,c⟩ := actual_equation_4 hk
  refine ⟨a, ?_, c⟩
  rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one] at b
  exact b
/-- (5), both lower bounds from the available odd distances to either side. -/
theorem distance_ratio {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : Interior n r k) :
    let L : ℝ := lastOdd (k - 1)
    let R : ℝ := lastOdd (n - k)
    let h := (n : ℝ) + 1 - k
    let m := (L + 2) / L * ((R + 2) / R)
    m ≤ |oddProduct r (k - 2) * oddProduct r (k + 2)| / oddProduct r k ^ 2 ∧
    ((k : ℝ) + 1) / ((k : ℝ) - 1) * ((h + 1) / (h - 1)) ≤ m := by
  obtain ⟨h₁,h₂,h₃⟩ := interior_mem hr hk
  have hk3 := hk.1
  have hkn := hk.2.1
  dsimp only
  constructor
  · simp only [odd_eq hr.1]
    have hp : ∀ j ∈ oddRoots r, 0 < j := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact (hr.2 i).1
    exact (le_div_iff₀ (sq_pos_of_ne_zero (eval_roots_nonzero hp h₃))).mpr
      (odd_distance_ratio hr.1 hr.2 (by omega) hkn h₁ h₂ h₃)
  · have hlast (t : ℕ) (ht : 0 < t) :
        ((t : ℝ) + 2) / (t : ℝ) ≤ ((lastOdd t : ℝ) + 2) / (lastOdd t : ℝ) := by
      have hl : 0 < lastOdd t := by unfold lastOdd; omega
      have hu : (lastOdd t : ℝ) ≤ t := by exact_mod_cast (show lastOdd t ≤ t by unfold lastOdd; omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have ha := hlast (k - 1) (by omega)
    have hb := hlast (n - k) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, show (k : ℝ) - 1 + 2 = k + 1 by ring] at ha
    rw [Nat.cast_sub (by omega : k ≤ n), show (n : ℝ) - k + 2 = n + 1 - k + 1 by ring,
      show (n : ℝ) - k = n + 1 - k - 1 by ring] at hb
    exact mul_le_mul ha hb (div_nonneg (by linarith [show (k : ℝ) + 2 ≤ n by exact_mod_cast hkn])
      (by linarith [show (k : ℝ) + 2 ≤ n by exact_mod_cast hkn])) (by positivity)
/-- (6), strict step-two log convexity with the explicit lower factor. -/
theorem log_convexity {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : Interior n r k) :
    let a := (k : ℝ)
    let h := (n : ℝ) + 1 - k
    let m := a * (a + 1) / ((a - 1) * (a + 2)) * (h * (h + 1) / ((h - 1) * (h + 2)))
    1 < m ∧ m ≤ weighted n r (k - 2) * weighted n r (k + 2) / weighted n r k ^ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := interior_mem hr hk
  have hk3 := hk.1
  have hkn := hk.2.1
  have h := actual_equation_6 hr.1 hr.2 (by omega : 2 ≤ k) hkn h₁ h₂ h₃
  unfold eq6Factor at h
  rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one] at h
  simp only [weighted, odd_eq hr.1]
  exact h
/-- (7), the first P₂ root of a maximal run paired with a−1, or its last
P₂ root paired with b+1 when b<n. Alternation puts each such root within
one step of the corresponding end of the run. -/
theorem nearby_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (a b k q : ℕ) (ha : 1 ≤ a) (hb : b ≤ n) (hak : a ≤ k) (hkb : k ≤ b)
    (hrun : ∀ j : ℕ, a ≤ j → j ≤ b → value r j = 0)
    (hprev : value r (a - 1) ≠ 0) (hnext : b < n → value r (b + 1) ≠ 0)
    (hroot : evenProduct r k = 0)
    (hpair : (q = a - 1 ∧ (k = a ∨ k = a + 1)) ∨
      (b < n ∧ q = b + 1 ∧ (k = b ∨ k + 1 = b))) :
    weighted n r k ≤ ((n : ℝ) + 2) ^ 10 * weighted n r q := by
  have hk := hkb.trans hb
  have hq : q ≤ n := by omega
  have hout : value r q ≠ 0 := by
    rcases hpair with ⟨rfl, _⟩ | ⟨hbn, rfl, _⟩
    · exact hprev
    · exact hnext hbn
  have ho : q ∉ rootSet r := fun h => hout ((root_iff hr q).mpr h)
  simp only [weighted, odd_eq hr.1]
  exact endpoint_dist_le_two_bound hr.2 hk hq ho (by omega) (by omega)
/-- (8), comparison of the sparse odd-distance product with the full product,
including the empty-product case q = 0. -/
theorem distance_product (n q : ℕ) (hq : q < n) :
    let L := ((n - q : ℕ) : ℝ)
    let A := (Finset.range q).filter (fun j => j % 2 = 1)
    let B := Finset.Icc 1 q
    (∏ j ∈ A, (1 + L / (j : ℝ)) ^ 2) ≤
      ((q : ℝ) + 1) * (∏ j ∈ B, (1 + L / (j : ℝ))) ∧
    ((q : ℝ) + 1) * (∏ j ∈ B, (1 + L / (j : ℝ))) = ((q : ℝ) + 1) * w n q := by
  have hf : (∏ j ∈ Finset.Icc 1 q, (1 + ((n - q : ℕ) : ℝ) / (j : ℝ))) = w n q := by
    have hp := prod_one_add_div_eq_choose (n - q) q
    rw [Nat.add_sub_of_le hq.le] at hp
    refine Eq.trans ?_ hp
    symm
    apply Finset.prod_bij (fun j _ => j + 1)
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at *
      omega
    · intro a _ b _ he
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  dsimp only
  rw [hf]
  refine ⟨?_, rfl⟩
  refine le_trans (le_of_eq ?_) (actual_equation_8 hq.le)
  symm
  apply Finset.prod_bij (fun j _ => 2 * j + 1)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro a _ b _ he
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl
/-- Terminal-block estimate after (8) when there is no nonroot to the right.
Here q is the nonroot immediately before the final run. -/
theorem terminal_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (q k : ℕ) (hq : q < n) (hout : value r q ≠ 0)
    (hrun : ∀ j : ℕ, q < j → j ≤ n → value r j = 0)
    (hk : k = n ∨ k + 1 = n) (hroot : evenProduct r k = 0) :
    weighted n r k ≤ ((n : ℝ) + 2) ^ 3 * weighted n r q := by
  have ho : q ∉ rootSet r := fun h => hout ((root_iff hr q).mpr h)
  have he := even_mem hr hroot
  have hne : k ≠ q := by
    intro h
    subst k
    exact ho (evenRoots_subset_rootSet r he)
  simp only [weighted, odd_eq hr.1]
  exact terminal_block_bound hr.1 hr.2 (a := q + 1) (by omega) (by omega) hk he ho
    (fun j hj hj' => (root_iff hr j).mp (hrun j hj hj'))
/-- The combined transport conclusion for every root of P₂, allowing reuse of q. -/
theorem block_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : k ≤ n) (hroot : evenProduct r k = 0) :
    ∃ q : ℕ, q ≤ n ∧ value r q ≠ 0 ∧
      weighted n r k ≤ ((n : ℝ) + 2) ^ 10 * weighted n r q := by
  obtain ⟨q,hq,ho,hb⟩ := every_even_root_bounded_by_nonroot hr.1 hr.2 (even_mem hr hroot)
  refine ⟨q,hq,fun h => ho ((root_iff hr q).mp h),?_⟩
  simp only [weighted, odd_eq hr.1]
  exact hb
/-- (9), the entire chain of signed-to-square comparisons including the two
intermediate polynomial costs and the final exponent 17. -/
theorem signed_to_square {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) :
    let I := Finset.range (n + 1)
    let J := I.filter (fun k => value r k ≠ 0)
    let a := (n : ℝ) + 2
    let b := (1 + (n : ℝ) * a ^ 10) * ∑ k ∈ J, weighted n r k
    let c := a ^ 12 * a ^ 5 * ∑ k ∈ J, w n k * |value r k|
    (∑ k ∈ I, w n k * oddProduct r k ^ 2) ≤ (∑ k ∈ I, weighted n r k) ∧
    (∑ k ∈ I, weighted n r k) ≤ b ∧ b ≤ c ∧ c = a ^ 17 * cost n (rootPolynomial r) := by
  have hr_mono := hr.1
  have hr_mem := hr.2
  by_cases hn0 : n = 0
  · subst n
    have hd : d = 0 := by
      by_contra h
      have hh := hr_mem ⟨0, Nat.pos_of_ne_zero h⟩
      omega
    subst d
    norm_num [oddProduct,weighted,cost,value,rootPolynomial,w,W]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let P1 := polyOfRoots (oddRoots r)
  let P := polyOfRoots (rootSet r)
  have hstep1 : ∑ k ∈ Finset.range (n + 1), w n k * (P1.eval (k : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_right (w_le_W n k) (sq_nonneg _)
  let sNon := (Finset.range (n + 1)).filter (fun k => k ∉ rootSet r)
  let sRoot := (Finset.range (n + 1)).filter (fun k => k ∈ rootSet r)
  let sOdd := (Finset.range (n + 1)).filter (fun k => k ∈ oddRoots r)
  let sEv := (Finset.range (n + 1)).filter (fun k => k ∈ evenRoots r)
  have hpart1 : ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 =
      (∑ k ∈ sRoot, W n k * (P1.eval (k : ℝ)) ^ 2) +
      (∑ k ∈ sNon, W n k * (P1.eval (k : ℝ)) ^ 2) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ∈ rootSet r) _).symm
  have hsRoot_eq : sRoot = sOdd ∪ sEv := by
    ext k
    simp only [sRoot, sOdd, sEv, Finset.mem_union, Finset.mem_filter]
    rw [← oddRoots_union_evenRoots r, Finset.mem_union]
    tauto
  have hdisj_OE : Disjoint sOdd sEv := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum_odd : ∑ k ∈ sOdd, W n k * (P1.eval (k : ℝ)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hk_odd : k ∈ oddRoots r := (Finset.mem_filter.mp hk).2
    have hP1k : P1.eval (k : ℝ) = 0 := by
      simp only [P1, eval_polyOfRoots]
      apply Finset.prod_eq_zero hk_odd
      rcases Finset.mem_image.mp (oddRoots_subset_rootSet r hk_odd) with ⟨i, _, rfl⟩
      have hpos : (0 : ℝ) < r i := by exact_mod_cast (hr_mem i).1
      rw [div_self (ne_of_gt hpos), sub_self]
    simp [hP1k]
  have hsum_non_nn : 0 ≤ ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
    apply Finset.sum_nonneg; intro q hq
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    exact mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
  have hsum_ev : ∑ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
    have hterm : ∀ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2 ≤
        ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
      intro k hk
      have hk_ev : k ∈ evenRoots r := (Finset.mem_filter.mp hk).2
      obtain ⟨q, hq_le, hq_not, hbound⟩ := every_even_root_bounded_by_nonroot hr_mono hr_mem hk_ev
      have hq_mem : q ∈ sNon :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), hq_not⟩
      have hsingle : W n q * (P1.eval (q : ℝ)) ^ 2 ≤ ∑ q' ∈ sNon, W n q' * (P1.eval (q' : ℝ)) ^ 2 := by
        apply Finset.single_le_sum _ hq_mem
        intro q' hq'
        have hq'_le : q' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq').1)
        exact mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
      exact le_trans hbound (mul_le_mul_of_nonneg_left hsingle (by positivity))
    have hcard_ev : sEv.card ≤ n := by
      have hsub : sEv ⊆ Finset.Icc 1 n := by
        intro k hk
        have hk_ev : k ∈ evenRoots r := (Finset.mem_filter.mp hk).2
        rcases Finset.mem_image.mp (evenRoots_subset_rootSet r hk_ev) with ⟨i, _, rfl⟩
        exact Finset.mem_Icc.mpr (hr_mem i)
      calc sEv.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
        _ = n := by simp
    calc ∑ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2
        ≤ ∑ _k ∈ sEv, (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (sEv.card : ℝ) * (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ev)
          exact mul_nonneg (by positivity) hsum_non_nn
      _ = (n : ℝ) * ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by ring
  have hcoeff : 1 + (n : ℝ) * ((n : ℝ) + 2) ^ 10 ≤ ((n : ℝ) + 2) ^ 12 := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 10 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      exact one_le_pow₀ this
    have h2 : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    calc 1 + (n : ℝ) * ((n : ℝ) + 2) ^ 10
        ≤ ((n : ℝ) + 2) ^ 10 + (n : ℝ) * ((n : ℝ) + 2) ^ 10 := by linarith
      _ = (1 + (n : ℝ)) * ((n : ℝ) + 2) ^ 10 := by ring
      _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 10 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((n : ℝ) + 2) ^ 12 := by ring
  have hnon_le : ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 ≤
      ∑ q ∈ sNon, (((n : ℝ) + 2) ^ 5 * (w n q * |P.eval (q : ℝ)|)) := by
    apply Finset.sum_le_sum; intro q hq
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hq_not : q ∉ rootSet r := (Finset.mem_filter.mp hq).2
    have hW : W n q ≤ ((n : ℝ) + 1) * w n q := W_le_mul_w hq_le
    have hP : (P1.eval (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ 4 * |P.eval (q : ℝ)| :=
      outside_root_sq_bound hn hr_mono hr_mem hq_le hq_not
    have hw_nn : 0 ≤ w n q := Nat.cast_nonneg _
    have hcoeff5 : ((n : ℝ) + 1) * (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 5 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      have h2 : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 4 :=
        pow_le_pow_left₀ hn_nn (by linarith) 4
      calc ((n : ℝ) + 1) * (n : ℝ) ^ 4
          ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 4 :=
            mul_le_mul h1 h2 (pow_nonneg hn_nn 4) (by positivity)
        _ = ((n : ℝ) + 2) ^ 5 := by ring
    calc W n q * (P1.eval (q : ℝ)) ^ 2
        ≤ (((n : ℝ) + 1) * w n q) * ((n : ℝ) ^ 4 * |P.eval (q : ℝ)|) :=
          mul_le_mul hW hP (sq_nonneg _) (mul_nonneg (by positivity) hw_nn)
      _ = (((n : ℝ) + 1) * (n : ℝ) ^ 4) * (w n q * |P.eval (q : ℝ)|) := by ring
      _ ≤ ((n : ℝ) + 2) ^ 5 * (w n q * |P.eval (q : ℝ)|) :=
          mul_le_mul_of_nonneg_right hcoeff5 (mul_nonneg hw_nn (abs_nonneg _))

  have hj : (Finset.range (n + 1)).filter (fun k => value r k ≠ 0) = sNon := by
    ext k
    simp only [sNon,Finset.mem_filter,ne_eq,root_iff hr]
  have heq : ∑ q ∈ sNon, w n q * |P.eval (q : ℝ)| = cost n (rootPolynomial r) := by
    rw [cost, root_eq hr.1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    have hm : k ∈ rootSet r := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hk,h⟩)
    have hz : value r k = 0 := (root_iff hr k).mpr hm
    rw [value, root_eq hr.1] at hz
    rw [hz, abs_zero,mul_zero]
  dsimp only
  rw [hj]
  simp only [weighted, odd_eq hr.1, value, root_eq hr.1]
  refine ⟨hstep1,?_,?_,?_⟩
  · rw [hpart1, hsRoot_eq, Finset.sum_union hdisj_OE, hsum_odd, zero_add, add_mul, one_mul]
    rw [add_comm]
    exact add_le_add le_rfl hsum_ev
  · rw [← Finset.mul_sum] at hnon_le
    rw [mul_assoc (((n : ℝ) + 2) ^ 12)]
    exact mul_le_mul hcoeff hnon_le hsum_non_nn (by positivity)
  · rw [root_eq hr.1] at heq
    rw [heq]
    ring
/-- Section 6. The squared Walsh kernel has degree at most 2m ≤ d.
The kernel attains its modulus bound at the all-zero vertex. -/
theorem kernel_square (n d : ℕ) (hd : d ≤ n) :
    let m := d / 2
    let f := fun x => truncated n m x ^ 2
    DegreeLE (2 * m) f ∧ 2 * m ≤ d ∧ mass f / 2 ^ n = D n m ∧
      (∀ x : Cube n, ‖truncated n m x‖ ≤ D n m) ∧
      ‖truncated n m (fun _ => false)‖ = D n m ∧
      peak f = D n m ^ 2 ∧ ‖f (fun _ => false)‖ = peak f := by
  let m := d / 2
  let A := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ m)
  let Kr : (Fin n → Bool) → ℝ := fun x => ∑ S ∈ A, walshChar S x
  let Kc : (Fin n → Bool) → ℂ := fun x => (Kr x : ℂ)
  let f : (Fin n → Bool) → ℂ := fun x => Kc x * Kc x
  have hKc_deg : HasDegreeLe n m Kc := by
    refine ⟨fun S => if S.card ≤ m then 1 else 0, ?_, ?_⟩
    · intro S hS; simp [not_le.mpr hS]
    · intro x
      simp only [Kc, Kr, Complex.ofReal_sum, walshCharC, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
  have hf_deg : HasDegreeLe n (2 * m) f := by
    rw [two_mul]
    exact hasDegreeLe_mul hKc_deg hKc_deg
  have hKr0 : Kr (zeroVec n) = (_root_.R274.D n m : ℝ) := by
    simp only [Kr, walshChar_zeroVec, Finset.sum_const, nsmul_eq_mul, mul_one, A, card_powerset_le]
  have hnorm_f : ∀ x, ‖f x‖ = (Kr x) ^ 2 := by
    intro x
    simp only [f, Kc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← sq, sq_abs]
  have hnorm_f0 : ‖f (zeroVec n)‖ = (_root_.R274.D n m : ℝ) ^ 2 := by
    rw [hnorm_f, hKr0]
  have hKr_le : ∀ x, |Kr x| ≤ (_root_.R274.D n m : ℝ) := by
    intro x
    calc |∑ S ∈ A, walshChar S x|
        ≤ ∑ S ∈ A, |walshChar S x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _S ∈ A, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro S _; exact walshChar_abs S x
      _ = (_root_.R274.D n m : ℝ) := by simp [A, card_powerset_le]
  have hmax : ∀ x, ‖f x‖ ≤ ‖f (zeroVec n)‖ := by
    intro x
    rw [hnorm_f, hnorm_f0]
    specialize hKr_le x
    have hsq := mul_le_mul hKr_le hKr_le (abs_nonneg _) (Nat.cast_nonneg _)
    rw [← sq, sq_abs, ← sq] at hsq
    exact hsq
  have hsum_norm : ∑ x : Fin n → Bool, ‖f x‖ = (2 : ℝ) ^ n * (_root_.R274.D n m : ℝ) := by
    simp_rw [hnorm_f]
    have hKr_eq : ∀ x, Kr x = ∑ S : Finset (Fin n), (if S.card ≤ m then (1 : ℝ) else 0) * walshChar S x := by
      intro x
      simp only [Kr, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
    simp_rw [hKr_eq]
    rw [parseval_real]
    congr 1
    have hsq_c : ∀ S : Finset (Fin n), (if S.card ≤ m then (1 : ℝ) else 0) ^ 2 =
        if S.card ≤ m then 1 else 0 := by
      intro S; split_ifs <;> norm_num
    simp_rw [hsq_c]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => S.card ≤ m)]
    simp [A, card_powerset_le]
  have htr : truncated n m = Kc := by
    funext x
    simp only [truncated, walsh_eq, Kc, Kr, A, Complex.ofReal_sum, walshCharC,
      Finset.sum_filter, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hp : peak f = ‖f (zeroVec n)‖ := by
    rw [peak_eq]
    obtain ⟨x,hx⟩ := cubeSupNorm_attained f
    exact le_antisymm (hx.le.trans (hmax x)) (norm_le_pi_norm f _)
  dsimp only
  rw [htr, D_eq]
  simp only [sq]
  refine ⟨(degree_iff f).mpr hf_deg, by omega, ?_, ?_, ?_, ?_, hp.symm⟩
  · change mass f / 2 ^ n = (_root_.R274.D n m : ℝ)
    unfold mass
    rw [hsum_norm, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  · intro x
    simpa only [Kc, Complex.norm_real, Real.norm_eq_abs] using hKr_le x
  · change ‖Kc (zeroVec n)‖ = (_root_.R274.D n m : ℝ)
    rw [show Kc (zeroVec n) = (Kr (zeroVec n) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, hKr0, abs_of_nonneg (Nat.cast_nonneg _)]
  · exact hp.trans (by simpa only [sq] using hnorm_f0)

end PTZ.R274

end

