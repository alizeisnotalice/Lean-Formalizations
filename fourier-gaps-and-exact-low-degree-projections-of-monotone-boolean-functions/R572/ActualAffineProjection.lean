module
public import R572.ActualRelabel
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem coeff_const {n:ℕ} (b:ℝ) (S:Finset (Fin n)) :
    coeff (fun _:Cube n=>b) S=if S=∅ then b else 0 := by
  unfold coeff
  rw [mean_smul,walsh_mean]
  split_ifs <;> ring

theorem coeff_linearWalsh {n:ℕ} (a:Fin n→ℝ) (S:Finset (Fin n)) :
    coeff (linearWalsh a) S=∑ i:Fin n,if {i}=S then a i else 0 := by
  unfold linearWalsh
  rw [coeff_linearity_sum]
  simp_rw [←walsh_singleton,coeff_linearity_smul,coeff_walsh,mul_ite,mul_one,mul_zero]

theorem coeff_affineWalsh {n:ℕ} (b:ℝ) (a:Fin n→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>b+linearWalsh a x) S=
      (if S=∅ then b else 0)+(∑ i:Fin n,if {i}=S then a i else 0) := by
  rw [coeff_linearity_add,coeff_const,coeff_linearWalsh]

theorem coeff_affineWalsh_empty {n:ℕ} (b:ℝ) (a:Fin n→ℝ) :
    coeff (fun x=>b+linearWalsh a x) ∅=b := by simp [coeff_affineWalsh]

theorem coeff_affineWalsh_singleton {n:ℕ} (b:ℝ) (a:Fin n→ℝ) (i:Fin n) :
    coeff (fun x=>b+linearWalsh a x) {i}=a i := by simp [coeff_affineWalsh,Finset.sum_ite_eq']

theorem coeff_affineWalsh_high {n:ℕ} (b:ℝ) (a:Fin n→ℝ) {S:Finset (Fin n)} (h:2 ≤ S.card) :
    coeff (fun x=>b+linearWalsh a x) S=0 := by
  rw [coeff_affineWalsh]
  have he:S≠∅ := by intro H; subst S;simp at h
  rw [if_neg he,zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg]
  intro H; rw [←H] at h; simp at h

theorem degree_affineWalsh {n:ℕ} (b:ℝ) (a:Fin n→ℝ) : degreeLE 1 (fun x=>b+linearWalsh a x) := by
  apply (degreeLE_iff_coeff _).mpr
  intro S hS
  exact coeff_affineWalsh_high b a (by omega)

theorem coeff_unique {n:ℕ} {f g:Cube n→ℝ} (h:∀ S,coeff f S=coeff g S) : f=g := by
  funext x
  rw [←fourier_inversion f x,←fourier_inversion g x]
  simp_rw [h]

theorem projection_affine_of_coeffs {n d:ℕ} (f:Cube n→ℝ) (b:ℝ) (a:Fin n→ℝ) (hd:1 ≤ d)
    (hb:coeff f ∅=b) (ha:∀ i,coeff f {i}=a i)
    (hgap:∀ S:Finset (Fin n),2 ≤ S.card→S.card ≤ d→coeff f S=0) :
    project d f=fun x=>b+linearWalsh a x := by
  apply coeff_unique
  intro S
  rw [coeff_project]
  by_cases he:S=∅
  · subst S; simp [hb,coeff_affineWalsh_empty]
  · by_cases hs:S.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      simp [hd,ha,coeff_affineWalsh_singleton]
    · have h2:S.card ≥ 2 := by have :=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he);omega
      rw [coeff_affineWalsh_high _ _ h2]
      by_cases hle:S.card ≤ d <;> simp [hle,hgap S h2]

theorem gap_projection {n d:ℕ} {f:BoolFunction n} (hf:Monotone f) (hd:1 ≤ d) (hgap:gap f d) :
    project d (signReal f)=fun x=>cubeMean (signReal f)+linearWalsh (influence f) x :=
  projection_affine_of_coeffs _ _ _ hd (coeff_empty _) (fun i=>(influence_coeff hf i).symm) hgap

theorem coeff_headPositive {n:ℕ} (f:Cube (n+1)→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>f (Fin.cons true x)) S=coeff f (liftSet S)+coeff f (addHead true S) := by
  have he : (fun x=>f (Fin.cons true x))=fun x=>headEven f x+headOdd f x := funext fun x=>(headEvenOdd_reconstruct f x).1
  rw [he,coeff_linearity_add,headEven_coeff,headOdd_coeff]

theorem liftSet_empty {n:ℕ} : liftSet (∅:Finset (Fin n))=∅ := by simp [liftSet]
theorem liftSet_singleton {n:ℕ} (i:Fin n) : liftSet {i}={i.succ} := by simp [liftSet]
theorem addHead_empty {n:ℕ} : addHead true (∅:Finset (Fin n))={0} := by simp [addHead,liftSet]
theorem liftSet_card {n:ℕ} (S:Finset (Fin n)) : (liftSet S).card=S.card := by simp [liftSet]

theorem affine_headPositive {n d:ℕ} {f:BoolFunction (n+1)} (hf:Monotone f) (hd:2 ≤ d) (hg:gap f d) :
    project (d-1) (fun x=>signReal f (Fin.cons true x))=
      fun x=>cubeMean (signReal f)+influence f 0+linearWalsh (fun i=>influence f i.succ) x := by
  apply projection_affine_of_coeffs _ _ _ (by omega)
  · rw [coeff_headPositive,liftSet_empty,addHead_empty,coeff_empty,←influence_coeff hf]
  · intro i
    rw [coeff_headPositive,liftSet_singleton,←influence_coeff hf]
    have h2 : (addHead true ({i}:Finset (Fin n))).card=2 := by simp [addHead_card]
    rw [hg _ (by omega) (by omega),add_zero]
  · intro S h2 hle
    rw [coeff_headPositive]
    have ha:=liftSet_card S
    have hb: (addHead true S).card=S.card+1 := by simp [addHead_card]
    rw [hg _ (by omega) (by omega),hg _ (by omega) (by omega),add_zero]

theorem mean_headPositive {n:ℕ} {f:BoolFunction (n+1)} (hf:Monotone f) :
    cubeMean (fun x=>signReal f (Fin.cons true x))=cubeMean (signReal f)+influence f 0 := by
  rw [←coeff_empty,coeff_headPositive,liftSet_empty,addHead_empty,coeff_empty,←influence_coeff hf]

theorem prod_one_add_sigma {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    (∏ i∈S,(1+sigma i x))=∑ T∈S.powerset,walsh T x := by
  simp_rw [add_comm (1:ℝ)]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  simp [walsh]

theorem bounded_conditional_sum {n d:ℕ} {f:BoolFunction n} (hf:Monotone f) (hg:gap f d)
    (S:Finset (Fin n)) (hS:S.card ≤ d) :
    cubeMean (signReal f)+(∑ i∈S,influence f i) ≤ 1 := by
  let P:Cube n→ℝ:=fun x=>∏ i∈S,(1+sigma i x)
  have hPn:∀ x, 0 ≤ P x := fun x=>Finset.prod_nonneg fun i _=>by
    have H: |sigma i x|=1:=sigma_abs i x
    linarith [(neg_abs_le (sigma i x))]
  have hP : cubeMean P=1 := by
    unfold P
    simp_rw [prod_one_add_sigma]
    rw [mean_sum]
    simp_rw [walsh_mean]
    rw [Finset.sum_ite_eq']; simp
  have hF : cubeMean (fun x=>signReal f x*P x) ≤ 1 := by
    rw [←hP]
    exact mean_mono fun x=>by
      have h:=le_abs_self (signReal f x)
      rw [signReal_abs] at h
      simpa using mul_le_mul_of_nonneg_right h (hPn x)
  have hE : cubeMean (fun x=>signReal f x*P x)=
      cubeMean (signReal f)+(∑ i∈S,influence f i) := by
    unfold P
    simp_rw [prod_one_add_sigma,Finset.mul_sum]
    rw [mean_sum]
    change (∑ T∈S.powerset,coeff (signReal f) T)=_
    rw [←Finset.sum_erase_add _ _ (Finset.empty_mem_powerset S),coeff_empty]
    rw [add_comm]
    congr 1
    let L:=S.powerset.erase ∅
    have hL : ∀ T∈L, T.card≠1→coeff (signReal f) T=0 := by
      intro T hT h1
      have hp:=Finset.mem_erase.mp hT
      have hTsub:=Finset.mem_powerset.mp hp.2
      have hpos:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp.1)
      exact hg _ (by omega) ((Finset.card_le_card hTsub).trans hS)
    change ∑ T∈L,coeff (signReal f) T=_
    rw [←Finset.sum_filter_of_ne fun T hT hZ=>by by_contra h1;exact hZ (hL T hT h1)]
    symm
    refine Finset.sum_bij (fun i _=>{i}) ?_ ?_ ?_ ?_
    · intro i hi; simp [L,Finset.mem_powerset,hi]
    · intro i hi j hj he; simpa using he
    · intro T hT
      obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
      refine ⟨i,?_,rfl⟩
      have hh:=Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hT).1).2
      exact hh (Finset.mem_singleton_self i)
    · intro i hi; exact influence_coeff hf i
  linarith
end R572
