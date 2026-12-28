module
public import R552.ActualDiskInteriorRoots
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskMobius (r : ℝ) (z : ℂ) : ℂ := ((r:ℂ)-z)/(1-(r:ℂ)*z)

theorem diskMobius_den_ne {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖≤1) :
    1-(r:ℂ)*z≠0 := by
  intro he
  have h : (r:ℂ)*z=1 := sub_eq_zero.mp he |>.symm
  have hn := congrArg norm h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,norm_one] at hn
  have hle := mul_le_mul_of_nonneg_left hz hr0.le
  linarith

theorem diskMobius_norm_le {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖≤1) :
    ‖diskMobius r z‖≤1 := by
  have he : ‖1-(r:ℂ)*z‖^2-‖(r:ℂ)-z‖^2=(1-r^2)*(1-‖z‖^2) := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h0 : 0≤(1-r^2)*(1-‖z‖^2) := mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])
  have hle : ‖(r:ℂ)-z‖≤‖1-(r:ℂ)*z‖ := by
    by_contra! h; nlinarith [mul_self_lt_mul_self (norm_nonneg _) h]
  rw [diskMobius,norm_div,div_le_one (norm_pos_iff.mpr (diskMobius_den_ne hr0 hr1 hz))]
  exact hle

theorem diskMobius_norm_one {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖=1) :
    ‖diskMobius r z‖=1 := by
  have he : ‖1-(r:ℂ)*z‖=‖(r:ℂ)-z‖ := by
    calc
      ‖1-(r:ℂ)*z‖=‖z-(r:ℂ)‖ := by
        simpa [Complex.conj_ofReal] using (reflected_factor_boundary_norm (b:=(r:ℂ)) hz).symm
      _=_ := norm_sub_rev _ _
  rw [diskMobius,norm_div,he,div_self]
  rw [←he]
  exact norm_ne_zero_iff.mpr (diskMobius_den_ne hr0 hr1 hz.le)

theorem diskMobius_den_identity {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖≤1) :
    1-(r:ℂ)*diskMobius r z=(1-(r:ℂ)^2)/(1-(r:ℂ)*z) := by
  unfold diskMobius
  field_simp [diskMobius_den_ne hr0 hr1 hz]
  ring

theorem diskMobius_involution {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖≤1) :
    diskMobius r (diskMobius r z)=z := by
  have hden := diskMobius_den_ne hr0 hr1 hz
  have hden2 := diskMobius_den_ne hr0 hr1 (diskMobius_norm_le hr0 hr1 hz)
  have hr : (1-(r:ℂ)^2)≠0 := by exact_mod_cast (show (1-r^2:ℝ)≠0 by nlinarith)
  rw [diskMobius, diskMobius_den_identity hr0 hr1 hz]
  unfold diskMobius
  field_simp [hden,hr]
  ring

theorem diskMobius_norm_den_eq {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {z : ℂ} (hz : ‖z‖≤1) :
    ‖1-(r:ℂ)*diskMobius r z‖=(1-r^2)/‖1-(r:ℂ)*z‖ := by
  rw [diskMobius_den_identity hr0 hr1 hz,norm_div,
    ←show ((1-r^2:ℝ):ℂ)=1-(r:ℂ)^2 by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by nlinarith)]

def mobiusPolynomial (n : ℕ) (r : ℝ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j : Fin (n+1), C (P.coeff j)*(C (r:ℂ)-X)^(j:ℕ)*(1-C (r:ℂ)*X)^(n-j)

theorem mobiusPolynomial_degree (n : ℕ) (r : ℝ) (P : Polynomial ℂ) :
    (mobiusPolynomial n r P).natDegree≤n := by
  unfold mobiusPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  have hA : (C (r:ℂ)-X : Polynomial ℂ).natDegree≤1 := (natDegree_sub_le _ _).trans
    (by rw [natDegree_C,natDegree_X]; norm_num)
  have hm : (C (r:ℂ)*X : Polynomial ℂ).natDegree≤1 := natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X,zero_add]; exact le_rfl)
  have hB : (1-C (r:ℂ)*X : Polynomial ℂ).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp) hm)
  have hA' : ((C (r:ℂ)-X : Polynomial ℂ)^(j:ℕ)).natDegree≤j := by
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (j:ℕ) hA)
  have hB' : ((1-C (r:ℂ)*X : Polynomial ℂ)^(n-j)).natDegree≤n-j := by
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n-(j:ℕ)) hB)
  have hC : (C (P.coeff j)).natDegree≤0 := by rw [natDegree_C]
  have H := natDegree_mul_le_of_le (natDegree_mul_le_of_le hC hA') hB'
  have hj : (j:ℕ)≤n := by omega
  exact H.trans (by omega)

theorem mobiusPolynomial_eval {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree≤n)
    {r : ℝ} {z : ℂ} (hz : 1-(r:ℂ)*z≠0) :
    (mobiusPolynomial n r P).eval z=(1-(r:ℂ)*z)^n*P.eval (diskMobius r z) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  unfold mobiusPolynomial
  change (evalRingHom z) (∑ j:Fin (n+1),C (P.coeff j)*(C (r:ℂ)-X)^(j:ℕ)*(1-C (r:ℂ)*X)^(n-j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Polynomial.eval z (C (P.coeff j)*(C (r:ℂ)-X)^(j:ℕ)*(1-C (r:ℂ)*X)^(n-j)) = _
  simp only [eval_mul,eval_C,eval_sub,eval_X,eval_pow,eval_one]
  unfold diskMobius
  rw [div_pow]
  have hj : (j:ℕ)+(n-j)=n := by omega
  have hpow : (1-(r:ℂ)*z)^n=(1-(r:ℂ)*z)^(j:ℕ)*(1-(r:ℂ)*z)^(n-j) := by rw [←pow_add,hj]
  rw [hpow]
  field_simp [hz]

theorem mobiusPolynomial_zero {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree≤n) (r : ℝ) :
    (mobiusPolynomial n r P).eval 0=P.eval (r:ℂ) := by
  rw [mobiusPolynomial_eval hP (by simp)]
  simp [diskMobius]

end R552
