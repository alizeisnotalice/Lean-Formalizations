module
public import R552.ActualWeightedDiskMinimum
public import R552.ActualDiskRootFree
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- Transfer the actual zero-free minimizer to the exact weighted involution. -/
theorem actual_weightedDisk_rootfree {n : ℕ} {p r : ℝ} (hp : 0<p)
    (hr0 : 0<r) (hr1 : r<1) (A : Polynomial ℂ) (hAd : A.natDegree≤n)
    (hA0 : A.eval 0=1) (hmin : diskWeightedObjective n p r A=diskWeightedMinimum n p r) :
    ∀ z : ℂ,‖z‖≤1→A.eval z≠0 := by
  obtain ⟨P,hPd,hPr,hPA⟩ := mobiusPolynomial_inverse_normalized hr0 hr1 hAd hA0
  let a : CircleCoeff n := fun i => P.coeff i
  have haP : coeffPolynomial a=P := coeffPolynomial_recover P hPd
  have ha : coeffEval a (r:ℂ)=1 := by rw [←coeffPolynomial_eval,haP,hPr]
  have hobj : diskWeightedObjective n p r A=diskWeightedObjective n p r (mobiusPolynomial n r P) := by
    unfold diskWeightedObjective
    apply integral_congr_ae
    filter_upwards with t
    rw [hPA _ (Circle.norm_coe _).le]
  rw [hobj,weightedObjective_mobius hp hr0 hr1 P hPd,←haP,←coeffMoment_eq_boundaryMoment] at hmin
  have hM : coeffMoment p a=pointMinimum n p (r:ℂ) := by
    have h0 : 1-r^2>0 := by nlinarith
    rw [diskWeightedMinimum,mul_inv_rev,←div_eq_mul_inv,div_left_inj₀ h0.ne'] at hmin
    exact hmin
  intro z hz
  rw [←hPA z hz,mobiusPolynomial_eval hPd (diskMobius_den_ne hr0 hr1 hz)]
  refine mul_ne_zero (pow_ne_zero _ (diskMobius_den_ne hr0 hr1 hz)) ?_
  rw [←haP]
  exact actual_disk_minimizer_closed_rootfree hp hr0 hr1 a ha hM _
    (diskMobius_norm_le hr0 hr1 hz)

/-- Exact normalized factorization; zero entries merely pad a smaller true degree. -/
theorem actual_weighted_factorization {n : ℕ} {A : Polynomial ℂ} (hAd : A.natDegree≤n)
    (hA0 : A.eval 0=1) (hfree : ∀ z : ℂ,‖z‖≤1→A.eval z≠0) :
    ∃ α : Multiset ℂ,α.card=n ∧ (∀ t∈α,‖t‖<1) ∧
      ∀ w : ℂ,A.eval w=(α.map fun t => 1-conj t*w).prod := by
  classical
  let R := A.roots
  have hA : A≠0 := by intro h; simp [h] at hA0
  have hR : R.card=A.natDegree := (IsAlgClosed.splits A).natDegree_eq_card_roots.symm
  have hr (z : ℂ) (hz : z∈R) : 1<‖z‖ := by
    apply lt_of_not_ge
    intro hn
    exact hfree z hn ((Polynomial.mem_roots hA).mp hz)
  let α₀ := R.map (fun z => conj z⁻¹)
  let α := α₀+Multiset.replicate (n-R.card) 0
  refine ⟨α,?_,?_,?_⟩
  · simp only [α,α₀,Multiset.card_add,Multiset.card_map,Multiset.card_replicate]
    omega
  · intro t ht
    rw [Multiset.mem_add] at ht
    rcases ht with ht|ht
    · obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
      rw [Complex.norm_conj,norm_inv]
      exact inv_lt_one_of_one_lt₀ (hr z hz)
    · have hz : t=0 := (Multiset.mem_replicate.mp ht).2
      simp [hz]
  · intro w
    have hfac := (IsAlgClosed.splits A).eval_eq_prod_roots w
    have hzero := (IsAlgClosed.splits A).eval_eq_prod_roots 0
    rw [hA0] at hzero
    have hne (z : ℂ) (hz : z∈R) : z≠0 := by
      intro h; have H := hr z hz; rw [h,norm_zero] at H; linarith
    have hprod (z : ℂ) (hz : z∈R) :
        (1-conj (conj z⁻¹)*w)= (w-z)/(0-z) := by
      have hn := hne z hz
      rw [show conj (conj z⁻¹)=z⁻¹ by simp]
      field_simp
      ring
    have hden : (R.map fun z => 0-z).prod≠0 := Multiset.prod_ne_zero
      (fun hzero => by obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hzero; exact sub_ne_zero.mpr (hne z hz).symm he)
    rw [show (α.map fun t => 1-conj t*w).prod=
      (R.map fun z => 1-conj (conj z⁻¹)*w).prod by
        simp [α,α₀,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate]]
    rw [Multiset.map_congr rfl hprod,Multiset.prod_map_div]
    rw [hfac]
    apply (eq_div_iff hden).2
    rw [mul_assoc,mul_comm _ ((R.map fun z => 0-z).prod),←mul_assoc,←hzero]
    rw [one_mul]
end R552
