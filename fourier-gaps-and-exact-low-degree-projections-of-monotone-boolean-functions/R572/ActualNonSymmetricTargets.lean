module
public import R572.ActualEntropyFinal
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem walsh_monomial_pair {n:ℕ} (S T:Finset (Fin n)) :
    moment (walsh S) T=if S⊆T then (2:ℝ)^(n-T.card) else 0 := by
  have he:(2:ℝ)^T.card*cubeMean (fun x=>walsh S x*monomial T x)=∑ U∈T.powerset,cubeMean (fun x=>walsh S x*walsh U x) := by
    rw [←mean_smul]
    have hh:(fun x=>(2:ℝ)^T.card*(walsh S x*monomial T x))=fun x=>∑ U∈T.powerset,walsh S x*walsh U x := by
      funext x
      rw [mul_comm ((2:ℝ)^T.card),mul_assoc,mul_comm (monomial T x),monomial_walsh_expansion,Finset.mul_sum]
    rw [hh,mean_sum]
  change (2:ℝ)^T.card*cubeMean (fun x=>walsh S x*monomial T x)=∑ U∈T.powerset,coeff (walsh S) U at he
  simp_rw [coeff_walsh] at he
  rw [Finset.sum_ite_eq] at he
  change (2:ℝ)^T.card*(moment (walsh S) T/(2:ℝ)^n)=_ at he
  have hCard:T.card≤n:=by simpa using Finset.card_le_univ T
  have hPow:(2:ℝ)^n=(2:ℝ)^(n-T.card)*(2:ℝ)^T.card:=by rw [←pow_add];congr 1;omega
  rw [hPow] at he
  have hh:(2:ℝ)^T.card*(moment (walsh S) T/((2:ℝ)^(n-T.card)*(2:ℝ)^T.card))=moment (walsh S) T/(2:ℝ)^(n-T.card):=by field_simp
  rw [hh] at he
  by_cases h:S⊆T
  · rw [if_pos (Finset.mem_powerset.mpr h)] at he
    rw [if_pos h]
    apply (div_eq_iff (by positivity : (2:ℝ)^(n-T.card)≠0)).mp at he
    simpa using he
  · rw [if_neg (fun H=>h (Finset.mem_powerset.mp H))] at he
    rw [if_neg h]
    apply (div_eq_iff (by positivity : (2:ℝ)^(n-T.card)≠0)).mp at he
    simpa using he

theorem nonsymmetric_integer_target {n d:ℕ} {b s:ℝ} (hL:integerMoments d (affine b s:Cube n→ℝ))
    (S:Finset (Fin n)) (q:ℤ) :
    integerMoments d (fun x=>affine b s x+((q:ℝ)/(2:ℝ)^(n-d))*walsh S x) := by
  intro T hT
  obtain ⟨z,hz⟩:=hL T hT
  rw [moment_add_smul,hz,walsh_monomial_pair]
  by_cases h:S⊆T
  · rw [if_pos h]
    by_cases hdn:d≤n
    · refine ⟨z+q*(2:ℤ)^(d-T.card),?_⟩
      push_cast
      rw [show n-T.card=(n-d)+(d-T.card) by omega,pow_add]
      field_simp
    · refine ⟨z+q*(2:ℤ)^(n-T.card),?_⟩
      push_cast
      rw [show n-d=0 by omega,pow_zero,div_one]
  · simp [h]

theorem nonsymmetric_target_error {n:ℕ} (b s θ:ℝ) (S:Finset (Fin n)) :
    cubeL2 (fun x=>affine b s x+θ*walsh S x-affine b s x)=|θ| := by
  have he:(fun x=>affine b s x+θ*walsh S x-affine b s x)=fun x=>θ*walsh S x:=by funext x;ring
  rw [he,cubeL2]
  simp_rw [mul_pow,walsh_sq,mul_one,mean_const]
  exact Real.sqrt_sq_eq_abs θ

theorem actual_nonsymmetric_realization :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∃N:ℕ,∀n≥N,∀d:ℕ,2≤d→
    ∀ b∈Icc (1/3:ℝ) (2/3),∀ J:ℝ,0<J→feasible C n d J →
    integerMoments d (affine b (J/n):Cube n→ℝ) →
    ∀ S:Finset (Fin n),2≤S.card→S.card≤d→∀ q:ℤ,
      |(q:ℝ)/(2:ℝ)^(n-d)|≤c*(J/n)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)) →
      Real.exp (c*(J/n)*(2:ℝ)^n)≤(realizationCount d (fun x=>affine b (J/n) x+((q:ℝ)/(2:ℝ)^(n-d))*walsh S x):ℝ) := by
  obtain ⟨c,C,hc,hC,N,h⟩:=actual_theorem_realize.1
  refine ⟨c,C,hc,hC,N,?_⟩
  intro n hn d hd b hb J hJ hF hL S h2 hS q hθ
  let θ:ℝ:=(q:ℝ)/(2:ℝ)^(n-d)
  let Q:Cube n→ℝ:=fun x=>affine b (J/n) x+θ*walsh S x
  have hQ:degreeLE d Q:=degree_add (degree_mono (by omega) (affine_degree _ _)) (degree_smul _ (degree_mono hS (degree_walsh _)))
  have hErr:cubeL2 (fun x=>Q x-affine b (J/n) x)≤c*(J/n)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)) := by
    unfold Q
    rw [nonsymmetric_target_error]
    exact hθ
  exact h n hn d hd b hb J hJ hF Q hQ hErr (nonsymmetric_integer_target hL S q)

end R572
