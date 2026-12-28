module
public import R572.ActualHoeffding
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def mask {n:ℕ} (B:Set (Cube n)) (f:Cube n→ℝ) (x:Cube n) : ℝ := if x∈B then f x else 0
def bandProbability {n:ℕ} (B:Set (Cube n)) : ℝ := cubeMean (mask B (fun _=>1))

theorem mask_compl_split {n:ℕ} (B:Set (Cube n)) (f:Cube n→ℝ) :
    cubeMean (mask B f)+cubeMean (mask Bᶜ f)=cubeMean f := by
  rw [←mean_add]
  congr 1
  funext x
  by_cases hx:x∈B <;> simp [mask,hx]

theorem mask_mean_mul {n:ℕ} (B:Set (Cube n)) (f g:Cube n→ℝ) :
    cubeMean (fun x=>mask B f x*g x)=cubeMean (mask B (fun x=>f x*g x)) := by
  congr 1; funext x;by_cases hx:x∈B <;> simp [mask,hx]

theorem bandProbability_nonnegative {n:ℕ} (B:Set (Cube n)) : 0  ≤  bandProbability B :=
  mean_nonnegative fun x=>by unfold mask;split_ifs <;> norm_num

theorem mask_square_le {n d:ℕ} (B:Set (Cube n)) {f:Cube n→ℝ} (hf:degreeLE d f) :
    cubeMean (mask B (fun x=>f x^2))  ≤  Real.sqrt (bandProbability B)*(3:ℝ)^d*cubeMean (fun x=>f x^2) := by
  have h:=cube_mean_cauchy_schwarz (mask B (fun _=>1)) (fun x=>f x^2)
  have h1 : (fun x=>mask B (fun _=>1) x*f x^2)=mask B (fun x=>f x^2) := by
    funext x;by_cases hx:x∈B <;> simp [mask,hx]
  have h2 : (fun x=>(mask B (fun _=>1) x)^2)=mask B (fun _=>1) := by
    funext x;by_cases hx:x∈B <;> simp [mask,hx]
  rw [h1,h2] at h
  simp_rw [←pow_mul] at h
  change _  ≤  Real.sqrt (bandProbability B)*cubeL4Square f at h
  calc _ ≤ _ := h
    _ ≤ Real.sqrt (bandProbability B)*((3:ℝ)^d*cubeMean (fun x=>f x^2)) :=
      mul_le_mul_of_nonneg_left (actual_bonami_beckner_fourth hf) (Real.sqrt_nonneg _)
    _=_ := by ring

theorem band_square_lower {n d:ℕ} (B:Set (Cube n)) (hSmall:Real.sqrt (bandProbability Bᶜ)*(3:ℝ)^d  ≤  1/2)
    {f:Cube n→ℝ} (hf:degreeLE d f) :
    (1/2:ℝ)*cubeMean (fun x=>f x^2)  ≤  cubeMean (mask B (fun x=>f x^2)) := by
  have hM:=mask_square_le Bᶜ hf
  have hS:=mask_compl_split B (fun x=>f x^2)
  have h:=mul_le_mul_of_nonneg_right hSmall (mean_sq_nonnegative f)
  linarith

def lowSpace (n d:ℕ) : Submodule ℝ (Cube n→ℝ) where
  carrier := {f|degreeLE d f}
  zero_mem' := degree_const 0
  add_mem' := fun hf hg=>degree_add hf hg
  smul_mem' := fun r _ hf=>degree_smul r hf

theorem project_add {n d:ℕ} (f g:Cube n→ℝ) :
    project d (f+g)=project d f+project d g := by
  apply coeff_unique
  intro S
  have he : f+g=fun x=>f x+g x := rfl
  have he' : project d f+project d g=fun x=>project d f x+project d g x := rfl
  rw [he,he',coeff_project,coeff_linearity_add,coeff_linearity_add,coeff_project,coeff_project]
  split_ifs <;> ring

theorem project_smul {n d:ℕ} (r:ℝ) (f:Cube n→ℝ) :
    project d (r•f)=r•project d f := by
  apply coeff_unique
  intro S
  change coeff (project d (fun x=>r*f x)) S=coeff (fun x=>r*project d f x) S
  rw [coeff_project,coeff_linearity_smul,coeff_linearity_smul,coeff_project]
  split_ifs <;> ring

def bandGram {n:ℕ} (d:ℕ) (B:Set (Cube n)) : lowSpace n d →ₗ[ℝ] lowSpace n d where
  toFun P := ⟨project d (mask B P.val),degree_project _ _⟩
  map_add' P Q := by
    apply Subtype.ext
    change project d (mask B (P.val+Q.val))=project d (mask B P.val)+project d (mask B Q.val)
    rw [←project_add]
    congr 1; funext x;by_cases hx:x∈B <;> simp [mask,hx]
  map_smul' r P := by
    apply Subtype.ext
    change project d (mask B (r•P.val))=r•project d (mask B P.val)
    rw [←project_smul]
    congr 1;funext x;by_cases hx:x∈B <;> simp [mask,hx]

theorem gram_pairing {n d:ℕ} (B:Set (Cube n)) (P:lowSpace n d) :
    cubeMean (fun x=>(bandGram d B P).val x*P.val x)=cubeMean (mask B (fun x=>P.val x^2)) := by
  change cubeMean (fun x=>project d (mask B P.val) x*P.val x)=_
  rw [project_pairing _ _ P.property,mask_mean_mul]
  simp_rw [pow_two]

theorem bandGram_injective {n d:ℕ} (B:Set (Cube n))
    (hSmall:Real.sqrt (bandProbability Bᶜ)*(3:ℝ)^d  ≤  1/2) :
    Function.Injective (bandGram d B) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [eq_bot_iff]
  intro P hP
  rw [LinearMap.mem_ker] at hP
  have h:=gram_pairing B P
  rw [hP] at h
  change cubeMean (fun x=>0*P.val x)=_ at h
  simp [mean_zero] at h
  have hb:=band_square_lower B hSmall P.property
  have hzero : cubeMean (fun x=>P.val x^2)=0 := by
    linarith [mean_sq_nonnegative P.val]
  apply Subtype.ext
  exact funext ((mean_sq_eq_zero P.val).mp hzero)

theorem bandGram_solve {n d:ℕ} (B:Set (Cube n))
    (hSmall:Real.sqrt (bandProbability Bᶜ)*(3:ℝ)^d  ≤  1/2)
    (F:Cube n→ℝ) :
    ∃! P:Cube n→ℝ, degreeLE d P ∧ project d (mask B P)=project d F := by
  have hInj:=bandGram_injective (d:=d) B hSmall
  have hSurj:=LinearMap.injective_iff_surjective.mp hInj
  obtain ⟨P,hP⟩:=hSurj ⟨project d F,degree_project d F⟩
  refine ⟨P.val,⟨P.property,congrArg Subtype.val hP⟩,?_⟩
  intro Q hQ
  have he : bandGram d B ⟨Q,hQ.1⟩=bandGram d B P := by
    rw [hP]
    exact Subtype.ext hQ.2
  exact congrArg Subtype.val (hInj he)

theorem bandGram_norm {n d:ℕ} (B:Set (Cube n))
    (hSmall:Real.sqrt (bandProbability Bᶜ)*(3:ℝ)^d  ≤  1/2)
    (F P:Cube n→ℝ) (hP:degreeLE d P) (hEq:project d (mask B P)=project d F) :
    cubeL2 P  ≤  2*cubeL2 F := by
  have hG:=gram_pairing B (⟨P,hP⟩:lowSpace n d)
  change cubeMean (fun x=>project d (mask B P) x*P x)=_ at hG
  rw [hEq,project_pairing _ _ hP] at hG
  have hLo:=band_square_lower B hSmall hP
  have hCS:=cube_mean_cauchy_schwarz F P
  have hS: (cubeL2 P)^2=cubeMean (fun x=>P x^2) := Real.sq_sqrt (mean_sq_nonnegative _)
  unfold cubeL2 at *
  by_cases h0:cubeMean (fun x=>P x^2)=0
  · rw [h0,Real.sqrt_zero];positivity
  · have hp:0 < Real.sqrt (cubeMean (fun x=>P x^2)) := Real.sqrt_pos.mpr (lt_of_le_of_ne (mean_sq_nonnegative _) (Ne.symm h0))
    have hB: (1/2:ℝ)*(Real.sqrt (cubeMean (fun x=>P x^2)))^2 ≤ 
      Real.sqrt (cubeMean (fun x=>F x^2))*Real.sqrt (cubeMean (fun x=>P x^2)) := by
      rw [hS];exact hLo.trans (hG.symm ▸ hCS)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hB]
end R572
