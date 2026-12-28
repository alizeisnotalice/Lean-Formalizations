module
public import R552.ActualCircleRootStructure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def extremalPolynomial (n : ℕ) (p : StrictExponent) : Polynomial ℂ :=
    coeffPolynomial (normalizedExtremizer n p)

theorem extremalPolynomial_one (n : ℕ) (p : StrictExponent) : (extremalPolynomial n p).eval 1=1 := by
  rw [extremalPolynomial,coeffPolynomial_eval]
  exact (normalizedExtremizer_spec n p).1

theorem extremalPolynomial_ne_zero (n : ℕ) (p : StrictExponent) : extremalPolynomial n p≠0 := by
  intro h
  simpa [h] using extremalPolynomial_one n p

theorem actual_extremal_roots_card (n : ℕ) (p : StrictExponent) :
    (extremalPolynomial n p).roots.card=n := by
  rw [←(IsAlgClosed.splits (extremalPolynomial n p)).natDegree_eq_card_roots]
  exact actual_extremizer_full_degree p

theorem actual_extremal_roots_nodup (n : ℕ) (p : StrictExponent) :
    (extremalPolynomial n p).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [Polynomial.count_roots]
  by_contra! h
  have hroot : (extremalPolynomial n p).IsRoot z := by
    apply (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp
    rw [←Multiset.count_pos,Polynomial.count_roots]
    omega
  apply actual_extremizer_unit_simple_roots p z hroot
  exact (pow_dvd_pow _ (by omega : 2≤rootMultiplicity z (extremalPolynomial n p))).trans
    (pow_rootMultiplicity_dvd (extremalPolynomial n p) z)

theorem actual_extremal_root_property {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hz : z∈(extremalPolynomial n p).roots) : ‖z‖=1 ∧ z≠1 := by
  have h := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hz
  refine ⟨actual_extremizer_unit_roots p z h,?_⟩
  intro he
  change (extremalPolynomial n p).eval z=0 at h
  rw [he,extremalPolynomial_one] at h
  exact one_ne_zero h

theorem actual_extremal_root_product (n : ℕ) (p : StrictExponent) (z : ℂ) :
    (extremalPolynomial n p).eval z=
      ∏ w ∈ (extremalPolynomial n p).roots.toFinset,(z-w)/(1-w) := by
  classical
  let P := extremalPolynomial n p
  let S := P.roots.toFinset
  have hN : P.roots.Nodup := actual_extremal_roots_nodup n p
  have hS (z : ℂ) : P.eval z=P.leadingCoeff*(∏ w∈S,(z-w)) := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hN]
  have h1 := hS (1:ℂ)
  rw [extremalPolynomial_one] at h1
  have hn : (∏ w∈S,(1-w))≠0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun w hw => sub_ne_zero.mpr
      (actual_extremal_root_property (n:=n) p (z:=w) (by simpa [S,P] using hw)).2.symm)
  change P.eval z = ∏ w∈S, (z-w)/(1-w)
  rw [Finset.prod_div_distrib]
  apply (eq_div_iff hn).mpr
  rw [hS]
  calc
    (P.leadingCoeff * (∏ w∈S,(z-w))) * (∏ w∈S,(1-w)) =
        (P.leadingCoeff * (∏ w∈S,(1-w))) * (∏ w∈S,(z-w)) := by ring
    _ = _ := by rw [←h1, one_mul]

end R552
