module
public import R572.ActualIndependentVariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem lowIndex_card_bound (n k:ℕ) :
    (lowIndex n k).card≤(k+1)*(n+1)^k := by
  have he:lowIndex n k=(Finset.range (k+1)).biUnion (layer n) := by
    ext S
    simp only [lowIndex,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,Finset.mem_range,layer_mem]
    constructor
    · intro h;exact ⟨S.card,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩;omega
  rw [he]
  calc
    _ ≤ ∑ j∈Finset.range (k+1),(layer n j).card := Finset.card_biUnion_le
    _ ≤ ∑ j∈Finset.range (k+1),(n+1)^k := by
      apply Finset.sum_le_sum
      intro j hj
      rw [layer_card]
      exact (Nat.choose_le_pow n j).trans ((Nat.pow_le_pow_left (by omega : n≤n+1) j).trans
        (Nat.pow_le_pow_right (by omega : 0<n+1) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _=_ := by simp

theorem uniform_degree_log_sublinear (η:ℝ) (hη:0<η) :
    ∃ N:ℕ,1≤N ∧ ∀ n≥N,∀ d:ℕ,(d:ℝ)^3≤n→((d:ℝ)+1)^2*Real.log ((n:ℝ)+1)≤η*n := by
  have hsmall:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(η/8)*‖x^(1/3:ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : 0<(1/3:ℝ))).bound (by positivity : 0<η/8)
  obtain ⟨R,hR⟩:=eventually_atTop.mp hsmall
  obtain ⟨N,hN⟩:=exists_nat_gt (max R 1)
  refine ⟨N,by exact_mod_cast (show (1:ℝ)≤N from (le_max_right _ _).trans hN.le),?_⟩
  intro n hn d hd
  have hNn:(N:ℝ)≤n:=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=(le_max_right _ _).trans (hN.le.trans hNn)
  have hx:1≤(n:ℝ)+1:=by linarith
  have hp:0≤(n:ℝ)+1:=by positivity
  let z:=((n:ℝ)+1)^(1/3:ℝ)
  have hz1:1≤z := Real.one_le_rpow hx (by norm_num)
  have hz3:z^3=(n:ℝ)+1 := by
    unfold z
    rw [←Real.rpow_mul_natCast hp]
    norm_num
  have hdz : (d:ℝ)≤z := le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity) (by rw [hz3];linarith)
  have hsq:((d:ℝ)+1)^2≤4*z^2 := by
    have h:=pow_le_pow_left₀ (show 0≤(d:ℝ)+1 by positivity) (show (d:ℝ)+1≤2*z by linarith) 2
    nlinarith
  have hl:=hR ((n:ℝ)+1) (by linarith [le_max_left R (1:ℝ)])
  change ‖Real.log ((n:ℝ)+1)‖≤(η/8)*‖z‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),abs_of_nonneg (by linarith : 0≤z)] at hl
  calc
    _ ≤ (4*z^2)*(η/8*z) := mul_le_mul hsq hl (Real.log_nonneg hx) (by positivity)
    _ = η/2*((n:ℝ)+1) := by rw [←hz3];ring
    _ ≤ η*n := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hn1)]

theorem uniform_lowIndex_exp :
    ∃ N:ℕ,256≤N ∧ ∀ n≥N,∀ d:ℕ,1≤d→(d:ℝ)^3≤n→
      ((lowIndex n (2*d)).card:ℝ)*(9:ℝ)^d ≤ Real.exp ((Real.log 2/2)*(n:ℝ)) := by
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN,hSmall⟩:=uniform_degree_log_sublinear (Real.log 2/10) (by positivity)
  refine ⟨max N 256,le_max_right _ _,?_⟩
  intro n hn d hd hD
  have hn1:256≤n := (le_max_right _ _).trans hn
  have hn1':(256:ℝ)≤n := by exact_mod_cast hn1
  have hd2:2*d≤n := by
    by_contra! he
    have hh:(n:ℝ)<2*(d:ℝ) := by exact_mod_cast he
    have hD2:(2:ℝ)≤d := by
      by_contra! hh'
      have he':d<2 := by exact_mod_cast hh'
      omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hD2) (sq_nonneg (d:ℝ)),mul_nonneg (sub_nonneg.mpr hD2) (show 0≤(d:ℝ) by positivity)]
  have hNn:N≤n:=(le_max_left _ _).trans hn
  have hB:=hSmall n hNn d hD
  have h0:0<(n:ℝ)+1:=by positivity
  have hlog:0≤Real.log ((n:ℝ)+1):=Real.log_nonneg (by linarith)
  have hlog9:Real.log 9≤Real.log ((n:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
  have hcard:=lowIndex_card_bound n (2*d)
  have hc':((lowIndex n (2*d)).card:ℝ)≤((n:ℝ)+1)^(2*d+1) := by
    have h:= Nat.mul_le_mul_right ((n+1)^(2*d)) (by omega : 2*d+1≤n+1)
    have H:=hcard.trans h
    rw [←pow_succ'] at H
    exact_mod_cast H
  have hh:(3*(d:ℝ)+1)*Real.log ((n:ℝ)+1)≤(Real.log 2/2)*(n:ℝ) := by
    have h1:3*(d:ℝ)+1 ≤ 5*((d:ℝ)+1)^2 := by nlinarith [sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right h1 hlog,hB]
  calc
    _ ≤ ((n:ℝ)+1)^(2*d+1)*(9:ℝ)^d := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = Real.exp (((2*d+1:ℕ):ℝ)*Real.log ((n:ℝ)+1)+(d:ℝ)*Real.log 9) := by
      rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log h0,Real.exp_log (by norm_num : (0:ℝ)<9)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h:=mul_le_mul_of_nonneg_left hlog9 (show 0≤(d:ℝ) by positivity)
      push_cast
      linarith

theorem uniform_exponential_radius {lam:ℝ} (hlam:0<lam) {η:ℝ} (hη:0<η) :
    ∃ N:ℕ,256≤N ∧ ∀ n≥N,∀ d:ℕ,1≤d→(d:ℝ)^3≤n→∀ s:ℝ,1/(n:ℝ) ≤ s →
      Real.exp (-lam*n) ≤ (η*(s*Real.sqrt s/(3:ℝ)^d))^2 := by
  obtain ⟨N1,hN1,hL⟩:=uniform_degree_log_sublinear (lam/4) (by positivity)
  let A:ℝ:=24/(lam/2)^4
  obtain ⟨N2,hN2⟩:=exists_nat_gt (max 256 (A/η^2))
  have hN2':256≤N2 := by exact_mod_cast (show (256:ℝ)≤N2 from (le_max_left _ _).trans hN2.le)
  refine ⟨max N1 N2,hN2'.trans (le_max_right _ _),?_⟩
  intro n hn d hd hD s hs
  have hn':256≤n := hN2'.trans ((le_max_right _ _).trans hn)
  have hNp:0<(n:ℝ):=by positivity
  have hnR:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hs0:0 ≤ s := (by positivity : (0:ℝ)≤1/n).trans hs
  have hdL:=hL n ((le_max_left _ _).trans hn) d hD
  have hN2n:(N2:ℝ)≤n:=by exact_mod_cast ((le_max_right N1 N2).trans hn)
  have hlog:0≤Real.log ((n:ℝ)+1):=Real.log_nonneg (by linarith)
  have hlog9:Real.log 9≤Real.log ((n:ℝ)+1):=Real.log_le_log (by norm_num) (by
    have hh:(256:ℝ)≤n:=by exact_mod_cast hn'
    linarith)
  have hDsum:(d:ℝ)*Real.log 9≤lam*n/2 := by
    have h1:=mul_le_mul_of_nonneg_left hlog9 (show 0≤(d:ℝ) by positivity)
    have h2:=mul_le_mul_of_nonneg_right (show (d:ℝ)≤((d:ℝ)+1)^2 by nlinarith [sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]) hlog
    nlinarith only [h1,h2,hdL,mul_nonneg hlam.le hNp.le]
  have hRare:Real.exp (-lam*n)*(9:ℝ)^d≤Real.exp (-(lam/2)*n) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<9),←Real.exp_natCast_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hInv:Real.exp (-(lam/2)*n)≤A/(n:ℝ)^4 := by
    have h:=exp_inverse_fourth (show 0<(lam/2)*(n:ℝ) by positivity)
    rw [←neg_mul,mul_pow] at h
    unfold A
    convert h using 1 <;> ring
  have hA:A/η^2≤(n:ℝ):=(le_max_right _ _).trans (hN2.le.trans hN2n)
  have hA':A≤(n:ℝ)*η^2:=(div_le_iff₀ (by positivity : 0<η^2)).mp hA
  have hFinal: A/(n:ℝ)^4≤η^2*s^3 := by
    calc
      _ ≤ ((n:ℝ)*η^2)/(n:ℝ)^4 := div_le_div_of_nonneg_right hA' (by positivity)
      _ = η^2*(1/(n:ℝ))^3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (sq_nonneg _)
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hs0,←pow_mul,Nat.mul_comm d 2,pow_mul,show (3:ℝ)^2=9 by norm_num,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0<(9:ℝ)^d)).mpr
  exact (hRare.trans (hInv.trans hFinal)).trans_eq (by ring)

end R572
