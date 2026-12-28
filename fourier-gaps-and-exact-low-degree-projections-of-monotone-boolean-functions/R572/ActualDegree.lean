module
public import R572.ActualFourierExpansion
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem complementCube_involution (n:ℕ) (x:Cube n) :
    complementCube n (complementCube n x)=x := by funext i; simp [complementCube]

theorem degreeLE_iff_R274 {n d:ℕ} (f:Cube n→ℝ) :
    degreeLE d f ↔ R274.HasRealDegreeLe n d (fun x=>f (complementCube n x)) := by
  constructor
  · intro h
    refine ⟨coeff f,(degreeLE_iff_coeff _).mp h,?_⟩
    intro x
    change f (complementCube n x)=_
    have H := fourier_inversion f (complementCube n x)
    rw [←H]
    apply Finset.sum_congr rfl
    intro S hS
    rw [walsh_eq_R274,complementCube_involution]
  · rintro ⟨c,hc,hf⟩
    have H : f=fun x=>∑ S:Finset (Fin n),c S*walsh S x := by
      funext x
      have hh:=hf (complementCube n x)
      change f (complementCube n (complementCube n x))=_ at hh
      rw [complementCube_involution] at hh
      simpa only [walsh_eq_R274] using hh
    rw [H]
    exact degreeLE_synthesis c hc

theorem degree_const {n d:ℕ} (a:ℝ) : degreeLE d (fun _:Cube n=>a) :=
  (degreeLE_iff_R274 _).mpr (R274.hasRealDegreeLe_const a)
theorem degree_add {n d:ℕ} {f g:Cube n→ℝ} (hf:degreeLE d f) (hg:degreeLE d g) :
    degreeLE d (fun x=>f x+g x) :=
  (degreeLE_iff_R274 _).mpr (R274.hasRealDegreeLe_add ((degreeLE_iff_R274 _).mp hf) ((degreeLE_iff_R274 _).mp hg))
theorem degree_smul {n d:ℕ} (a:ℝ) {f:Cube n→ℝ} (hf:degreeLE d f) :
    degreeLE d (fun x=>a*f x) :=
  (degreeLE_iff_R274 _).mpr (R274.hasRealDegreeLe_smul a ((degreeLE_iff_R274 _).mp hf))
theorem degree_mono {n d e:ℕ} {f:Cube n→ℝ} (hd:d≤e) (hf:degreeLE d f) :
    degreeLE e f :=
  (degreeLE_iff_R274 _).mpr (R274.hasRealDegreeLe_mono hd ((degreeLE_iff_R274 _).mp hf))
theorem degree_mul {n d e:ℕ} {f g:Cube n→ℝ} (hf:degreeLE d f) (hg:degreeLE e g) :
    degreeLE (d+e) (fun x=>f x*g x) :=
  (degreeLE_iff_R274 _).mpr (R274.hasRealDegreeLe_mul ((degreeLE_iff_R274 _).mp hf) ((degreeLE_iff_R274 _).mp hg))
theorem degree_sum {n d:ℕ} {ι:Type*} (I:Finset ι) (f:ι→Cube n→ℝ) (hf:∀ i∈I,degreeLE d (f i)) :
    degreeLE d (fun x=>∑ i∈I,f i x) := by
  induction I using Finset.induction_on with
  | empty => simpa using degree_const (n:=n) (d:=d) 0
  | @insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact degree_add (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))
theorem degree_walsh {n:ℕ} (S:Finset (Fin n)) : degreeLE S.card (walsh S) := by
  apply (degreeLE_iff_coeff _).mpr
  intro T hT
  rw [coeff_walsh]
  exact if_neg (by intro h; rw [h] at hT; omega)

theorem degree_sigma {n:ℕ} (i:Fin n) : degreeLE 1 (sigma i) := by
  rw [←show walsh {i}=sigma i by funext x; exact walsh_singleton i x]
  exact degree_mono (by simp) (degree_walsh {i})
theorem degree_bit {n:ℕ} (i:Fin n) : degreeLE 1 (fun x:Cube n=>boolVal (x i)) := by
  have h:=degree_smul (1/2) (degree_add (degree_const (n:=n) (d:=1) 1) (degree_sigma i))
  convert h using 1
  funext x; unfold sigma; ring

theorem degree_monomial {n:ℕ} (S:Finset (Fin n)) : degreeLE S.card (monomial S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show monomial (∅:Finset (Fin n))=(fun _=>1) by funext x; simp [monomial]]
    exact degree_const 1
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have h:=degree_mul ih (degree_bit i)
    convert h using 1
    funext x
    simp [monomial,Finset.prod_insert hi,mul_comm]
theorem degree_project {n:ℕ} (d:ℕ) (f:Cube n→ℝ) : degreeLE d (project d f) :=
  project_idem d f
theorem degree_square {n d:ℕ} {f:Cube n→ℝ} (hf:degreeLE d f) :
    degreeLE (2*d) (fun x=>f x^2) := by
  convert degree_mul hf hf using 1 <;> ring

theorem monomial_bool {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    monomial S x=if ∀i∈S,x i=true then 1 else 0 := by
  by_cases h:∀i∈S,x i=true
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi=>by simp [boolVal,h i hi])
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hx⟩:=h
    exact Finset.prod_eq_zero hi (by simp [boolVal,hx])

theorem project_moment {n d:ℕ} (f:Cube n→ℝ) (S:Finset (Fin n)) (hS:S.card≤d) :
    moment (project d f) S=moment f S := by
  have h:=project_pairing f (monomial S) (degree_mono hS (degree_monomial S))
  unfold cubeMean at h
  unfold moment
  exact (div_left_inj' (show (2:ℝ)^n≠0 by positivity)).mp h

theorem boolean_integer_moments {n d:ℕ} (f:BoolFunction n) : integerMoments d (boolReal f) := by
  intro S hS
  refine ⟨((Finset.univ.filter fun x:Cube n=> f x=true ∧ ∀i∈S,x i=true).card:ℤ),?_⟩
  unfold moment
  simp_rw [boolReal,monomial_bool]
  have H (x:Cube n) : boolVal (f x)*(if ∀i∈S,x i=true then (1:ℝ) else 0)=
      if f x=true ∧ ∀i∈S,x i=true then 1 else 0 := by
    by_cases h:∀i∈S,x i=true <;> cases hx:f x <;> simp [h,hx,boolVal]
  simp_rw [H]
  simp
theorem boolean_project_integer_moments {n d:ℕ} (f:BoolFunction n) :
    integerMoments d (project d (boolReal f)) := by
  intro S hS
  rw [project_moment _ _ hS]
  exact boolean_integer_moments (d:=d) f S hS
end R572
