module
public import R572.ActualWalshBasic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem walsh_dual_ortho {n:ℕ} (x y:Cube n) :
    (∑ S:Finset (Fin n),walsh S x*walsh S y)=if x=y then (2:ℝ)^n else 0 := by
  by_cases h:x=y
  · subst y
    simp_rw [show ∀ S:Finset (Fin n),walsh S x*walsh S x=1 from fun S=>by rw [←pow_two,walsh_sq]]
    simp [Fintype.card_finset]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i:Fin n,x i≠y i := by
      by_contra! H
      exact h (funext H)
    let e : Finset (Fin n) ≃ Finset (Fin n) := (symmDiff_left_involutive {i}).toPerm
    have hs : sigma i x*sigma i y= -1 := by
      cases hx:x i <;> cases hy:y i <;> simp_all [sigma,boolVal] <;> norm_num
    have H : ∀ S:Finset (Fin n),walsh (e S) x*walsh (e S) y= -(walsh S x*walsh S y) := by
      intro S
      change walsh (symmDiff S {i}) x*walsh (symmDiff S {i}) y=_
      rw [←walsh_mul,←walsh_mul,walsh_singleton,walsh_singleton]
      calc _=(walsh S x*walsh S y)*(sigma i x*sigma i y) := by ring
        _=_ := by rw [hs]; ring
    have he := Equiv.sum_comp e (fun S:Finset (Fin n)=>walsh S x*walsh S y)
    simp_rw [H,Finset.sum_neg_distrib] at he
    linarith

theorem fourier_inversion {n:ℕ} (f:Cube n→ℝ) (x:Cube n) :
    ∑ S:Finset (Fin n),coeff f S*walsh S x=f x := by
  unfold coeff cubeMean
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
  rw [←Finset.sum_div,Finset.sum_comm]
  have he : (∑ y:Cube n,∑ S:Finset (Fin n),f y*walsh S y*walsh S x)=
      ∑ y:Cube n,f y*(∑ S:Finset (Fin n),walsh S y*walsh S x) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  rw [he]
  simp_rw [walsh_dual_ortho,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp

theorem mean_mul_parseval {n:ℕ} (f g:Cube n→ℝ) :
    cubeMean (fun x=>f x*g x)=∑ S:Finset (Fin n),coeff f S*coeff g S := by
  conv_lhs => arg 1; ext x; rw [←fourier_inversion g x]
  simp_rw [Finset.mul_sum]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro S hS
  unfold coeff
  rw [mul_comm (cubeMean (fun x=>f x*walsh S x)) _,←mean_smul]
  congr 1
  funext x
  ring

theorem parseval {n:ℕ} (f:Cube n→ℝ) :
    cubeMean (fun x=>f x^2)=∑ S:Finset (Fin n),coeff f S^2 := by
  simp_rw [pow_two,mean_mul_parseval]

theorem coeff_project {n:ℕ} (d:ℕ) (f:Cube n→ℝ) (S:Finset (Fin n)) :
    coeff (project d f) S=if S.card≤d then coeff f S else 0 := by
  have h : project d f = fun x=>∑ T:Finset (Fin n),(if T.card≤d then coeff f T else 0)*walsh T x := by
    funext x; unfold project
    simp_rw [ite_mul,zero_mul]
  rw [h,coeff_synthesis]

theorem project_idem {n:ℕ} (d:ℕ) (f:Cube n→ℝ) :
    project d (project d f)=project d f := by
  funext x
  change (∑ S:Finset (Fin n),if S.card≤d then coeff (project d f) S*walsh S x else 0)=
    ∑ S:Finset (Fin n),if S.card≤d then coeff f S*walsh S x else 0
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hs:S.card≤d
  · simp [coeff_project,hs]
  · simp [hs]

theorem degreeLE_iff_coeff {n d:ℕ} (f:Cube n→ℝ) :
    degreeLE d f ↔ ∀ S:Finset (Fin n),d<S.card→coeff f S=0 := by
  constructor
  · intro h S hS
    have H:=coeff_project d f S
    rw [show project d f=f from h,if_neg (by omega : ¬S.card≤d)] at H
    exact H
  · intro h
    unfold degreeLE
    funext x
    unfold project
    rw [←fourier_inversion f x]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hs:S.card≤d
    · simp [hs]
    · simp [hs,h S (by omega)]

theorem degreeLE_synthesis {n d:ℕ} (c:Finset (Fin n)→ℝ) (hc:∀ S,d<S.card→c S=0) :
    degreeLE d (fun x=>∑ S:Finset (Fin n),c S*walsh S x) := by
  apply (degreeLE_iff_coeff _).mpr
  intro S hS
  rw [coeff_synthesis,hc S hS]

theorem project_pairing {n d:ℕ} (f g:Cube n→ℝ) (hg:degreeLE d g) :
    cubeMean (fun x=>project d f x*g x)=cubeMean (fun x=>f x*g x) := by
  rw [mean_mul_parseval,mean_mul_parseval]
  apply Finset.sum_congr rfl
  intro S hS
  rw [coeff_project]
  by_cases h:S.card≤d
  · simp [h]
  · simp [h,(degreeLE_iff_coeff _).mp hg S (by omega)]

theorem project_contraction_sq {n:ℕ} (d:ℕ) (f:Cube n→ℝ) :
    cubeMean (fun x=>project d f x^2)≤cubeMean (fun x=>f x^2) := by
  rw [parseval,parseval]
  apply Finset.sum_le_sum
  intro S hS
  rw [coeff_project]
  split_ifs <;> simp <;> positivity
end R572
