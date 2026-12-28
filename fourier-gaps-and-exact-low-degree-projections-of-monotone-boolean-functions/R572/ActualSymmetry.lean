module
public import R572.ActualGram
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem exists_perm_map_finset {n:ℕ} {S T:Finset (Fin n)} (hST:S.card=T.card) :
    ∃ e:Equiv.Perm (Fin n), S.map e.toEmbedding=T := by
  let e₁ : {i:Fin n//i∈S} ≃ {i:Fin n//i∈T} := Fintype.equivOfCardEq (by simpa using hST)
  let e₂ : {i:Fin n//i∉S} ≃ {i:Fin n//i∉T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    simp [hST])
  let e : Equiv.Perm (Fin n) := (Equiv.sumCompl (·∈S)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (·∈T)))
  have he (i:Fin n) : i∈S ↔ e i∈T := by
    by_cases hi:i∈S
    · have h : e i=(e₁ ⟨i,hi⟩).val := by simp [e,Equiv.sumCompl_symm_apply_of_pos hi]
      rw [h]
      simp [hi]
    · have h : e i=(e₂ ⟨i,hi⟩).val := by simp [e,Equiv.sumCompl_symm_apply_of_neg hi]
      rw [h]
      exact iff_of_false hi (e₂ ⟨i,hi⟩).property
  refine ⟨e,?_⟩
  ext j
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩;exact (he i).mp hi
  · intro hj
    refine ⟨e.symm j,(he _).mpr ?_,by simp⟩
    simpa using hj

theorem weight_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) (x:Cube n) :
    weight (relabelCube e x)=weight x := by
  apply Nat.cast_injective (R:=ℝ)
  rw [weight_eq_sum_bits,weight_eq_sum_bits]
  change (∑ i:Fin n,boolVal (x (e.symm i)))=_
  exact Equiv.sum_comp e.symm (fun i=>boolVal (x i))

theorem weight_orbit {n:ℕ} {x y:Cube n} (h:weight x=weight y) :
    ∃ e:Equiv.Perm (Fin n),relabelCube e x=y := by
  let S:Finset (Fin n):=Finset.univ.filter (fun i=>x i=true)
  let T:Finset (Fin n):=Finset.univ.filter (fun i=>y i=true)
  obtain ⟨e,he⟩:=exists_perm_map_finset (show S.card=T.card from h)
  refine ⟨e,?_⟩
  funext i
  have hh : x (e.symm i)=true ↔ y i=true := by
    have H:i∈S.map e.toEmbedding ↔ i∈T := by rw [he]
    simpa [S,T,Finset.mem_map,Equiv.eq_symm_apply] using H
  change x (e.symm i)=y i
  cases hx:x (e.symm i) <;> cases hy:y i <;> simp_all

def invariantPerm {n:ℕ} (f:Cube n→ℝ) : Prop :=
  ∀ e:Equiv.Perm (Fin n),∀ x,f (relabelCube e x)=f x

theorem invariantPerm_weight {n:ℕ} {f:Cube n→ℝ} (hf:invariantPerm f) {x y:Cube n} (h:weight x=weight y) :
    f x=f y := by
  obtain ⟨e,he⟩:=weight_orbit h
  simpa [he] using (hf e x).symm

theorem invariant_coeff_same_card {n:ℕ} {f:Cube n→ℝ} (hf:invariantPerm f) {S T:Finset (Fin n)} (h:S.card=T.card) :
    coeff f S=coeff f T := by
  obtain ⟨e,he⟩:=exists_perm_map_finset h
  have hf':(fun x=>f (relabelCube e x))=f := funext (hf e)
  have hC:=coeff_relabel e f S
  rwa [hf',he] at hC

theorem project_relabel {n d:ℕ} (e:Equiv.Perm (Fin n)) (f:Cube n→ℝ) :
    project d (fun x=>f (relabelCube e x))=fun x=>project d f (relabelCube e x) := by
  apply coeff_unique
  intro S
  rw [coeff_project,coeff_relabel,coeff_relabel,coeff_project,Finset.card_map]

theorem degree_relabel {n d:ℕ} (e:Equiv.Perm (Fin n)) {f:Cube n→ℝ} (hf:degreeLE d f) :
    degreeLE d (fun x=>f (relabelCube e x)) := by
  unfold degreeLE
  rw [project_relabel,show project d f=f from hf]

theorem gram_solution_invariant {n d:ℕ} (B:Set (Cube n))
    (hB:∀ e:Equiv.Perm (Fin n),∀ x,relabelCube e x∈B↔x∈B)
    (hSmall:Real.sqrt (bandProbability Bᶜ)*(3:ℝ)^d ≤ 1/2)
    (F P:Cube n→ℝ) (hInv:invariantPerm F) (hP:degreeLE d P)
    (hEq:project d (mask B P)=project d F) :
    invariantPerm P := by
  intro e x
  have hu:=bandGram_injective (d:=d) B hSmall
  let Q:lowSpace n d:=⟨fun x=>P (relabelCube e x),degree_relabel e hP⟩
  let P':lowSpace n d:=⟨P,hP⟩
  have hQ : bandGram d B Q=bandGram d B P' := by
    apply Subtype.ext
    change project d (mask B (fun x=>P (relabelCube e x)))=project d (mask B P)
    have hh : mask B (fun x=>P (relabelCube e x))=fun x=>mask B P (relabelCube e x) := by
      funext y;simp only [mask,hB]
    rw [hh,project_relabel,hEq,←project_relabel]
    rw [show (fun x=>F (relabelCube e x))=F from funext (hInv e)]
  have H:=hu hQ
  exact congrFun (congrArg Subtype.val H) x

end R572
