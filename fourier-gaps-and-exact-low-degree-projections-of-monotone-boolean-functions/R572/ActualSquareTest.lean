module
public import R572.ActualHypercontractivity
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def linearWalsh {n:ℕ} (a:Fin n→ℝ) (x:Cube n) : ℝ := ∑ i:Fin n,a i*sigma i x

theorem sigma_complement {n:ℕ} (i:Fin n) (x:Cube n) :
    sigma i (complementCube n x)= -sigma i x := by
  cases h:x i <;> norm_num [sigma,boolVal,complementCube,h]
theorem linearWalsh_complement {n:ℕ} (a:Fin n→ℝ) (x:Cube n) :
    linearWalsh a (complementCube n x)= -linearWalsh a x := by
  unfold linearWalsh
  simp_rw [sigma_complement,mul_neg,Finset.sum_neg_distrib]
theorem mean_complement {n:ℕ} (f:Cube n→ℝ) :
    cubeMean (fun x=>f (complementCube n x))=cubeMean f := by
  unfold cubeMean
  rw [Equiv.sum_comp (complementCube n) f]

theorem degree_complement {n d:ℕ} {f:Cube n→ℝ} (hf:degreeLE d f) :
    degreeLE d (fun x=>f (complementCube n x)) := by
  have H : R274.HasRealDegreeLe n d f := by
    have H' := (degreeLE_iff_R274 _).mp hf
    obtain ⟨c,hc,he⟩ := H'
    refine ⟨fun S=>c S*(-1:ℝ)^S.card,?_,?_⟩
    · intro S hS; simp [hc S hS]
    · intro x
      have hx:=he (complementCube n x)
      change f (complementCube n (complementCube n x))=_ at hx
      rw [complementCube_involution] at hx
      rw [hx]
      apply Finset.sum_congr rfl
      intro S hS
      have hh : R274.walshChar S (complementCube n x)=(-1:ℝ)^S.card*R274.walshChar S x := by
        unfold R274.walshChar
        rw [←Finset.prod_const,←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi; cases hx:x i <;> norm_num [complementCube,hx]
      rw [hh]; ring
  apply (degreeLE_iff_R274 _).mpr
  convert H using 1
  funext x; rw [complementCube_involution]

theorem squareTest_oneSided {n m:ℕ} (g:Cube n→ℝ) (hg:∀ x,g x≤1) (b:ℝ) (a:Fin n→ℝ)
    (hProj:project (2*m) g=fun x=>b+linearWalsh a x) {P:Cube n→ℝ} (hP:degreeLE m P) :
    cubeMean (fun x=>P x^2*linearWalsh a x)≤(1-b)*cubeMean (fun x=>P x^2) := by
  have hPair:=project_pairing g (fun x=>P x^2) (degree_square hP)
  rw [hProj] at hPair
  simp_rw [add_mul] at hPair
  rw [mean_add,mean_smul] at hPair
  have hU : cubeMean (fun x=>g x*P x^2)≤cubeMean (fun x=>P x^2) :=
    mean_mono fun x=>by nlinarith [mul_le_mul_of_nonneg_right (hg x) (sq_nonneg (P x))]
  have he : cubeMean (fun x=>linearWalsh a x*P x^2)=cubeMean (fun x=>P x^2*linearWalsh a x) := by
    congr 1; funext x; ring
  rw [he] at hPair
  linarith [hPair,hU]

theorem squareTest_abs {n m:ℕ} (g:Cube n→ℝ) (hg:∀ x,|g x|≤1) (b:ℝ) (a:Fin n→ℝ)
    (hProj:project (2*m) g=fun x=>b+linearWalsh a x) {P:Cube n→ℝ} (hP:degreeLE m P) :
    |cubeMean (fun x=>P x^2*linearWalsh a x)|≤(1-|b|)*cubeMean (fun x=>P x^2) := by
  let Q:Cube n→ℝ := fun x=>P (complementCube n x)
  have hQ:degreeLE m Q := degree_complement hP
  have hQM : cubeMean (fun x=>Q x^2)=cubeMean (fun x=>P x^2) := mean_complement (fun x=>P x^2)
  have hQL : cubeMean (fun x=>Q x^2*linearWalsh a x)= -cubeMean (fun x=>P x^2*linearWalsh a x) := by
    have he:=mean_complement (fun x=>Q x^2*linearWalsh a x)
    simp_rw [linearWalsh_complement,show ∀ x,Q (complementCube n x)=P x from fun x=>by unfold Q; rw [complementCube_involution],mul_neg] at he
    have hh: cubeMean (fun x=> -(P x^2*linearWalsh a x))= -cubeMean (fun x=>P x^2*linearWalsh a x) := by
      convert mean_smul (-1) (fun x=>P x^2*linearWalsh a x) using 1 <;> simp
    rw [hh] at he; exact he.symm
  have hUpper : ∀ R:Cube n→ℝ,degreeLE m R →
      cubeMean (fun x=>R x^2*linearWalsh a x)≤(1-b)*cubeMean (fun x=>R x^2) :=
    fun R hR=>squareTest_oneSided g (fun x=>(le_abs_self _).trans (hg x)) b a hProj hR
  have hLower : ∀ R:Cube n→ℝ,degreeLE m R →
      -cubeMean (fun x=>R x^2*linearWalsh a x)≤(1+b)*cubeMean (fun x=>R x^2) := by
    intro R hR
    have hPair:=project_pairing g (fun x=>R x^2) (degree_square hR)
    rw [hProj] at hPair
    simp_rw [add_mul] at hPair
    rw [mean_add,mean_smul] at hPair
    have hL : cubeMean (fun x=>(-1:ℝ)*R x^2)≤cubeMean (fun x=>g x*R x^2) :=
      mean_mono fun x=>mul_le_mul_of_nonneg_right ((abs_le.mp (hg x)).1) (sq_nonneg _)
    rw [mean_smul] at hL
    have he : cubeMean (fun x=>linearWalsh a x*R x^2)=cubeMean (fun x=>R x^2*linearWalsh a x) := by
      congr 1; funext x; ring
    rw [he] at hPair
    linarith
  apply abs_le.mpr
  by_cases hb:0≤b
  · rw [abs_of_nonneg hb]
    have h:=hUpper P hP
    have h':=hUpper Q hQ
    rw [hQM,hQL] at h'
    exact ⟨by linarith,h⟩
  · rw [abs_of_nonpos (le_of_not_ge hb)]
    have h:=hLower P hP
    have h':=hLower Q hQ
    rw [hQM,hQL] at h'
    exact ⟨by linarith,by linarith⟩

end R572
