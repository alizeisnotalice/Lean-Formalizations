module
public import R564R566.GowersComplex
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

variable {G:Type*} [Fintype G] [AddCommGroup G]

def cubeVertex {n:ℕ} (x:G) (h:Fin n→G) (ω:Fin n→Bool) : G :=
    x+∑ i,if ω i then h i else 0

def cubeProduct {n:ℕ} (D:G→ℝ) (x:G) (h:Fin n→G) : ℝ :=
    ∏ ω:Fin n→Bool,D (cubeVertex x h ω)

theorem meanR_product {I J:Type*} [Fintype I] [Fintype J] (f:I×J→ℝ) :
    meanR f=meanR (fun i=>meanR (fun j=>f (i,j))) := by
  simpa only [meanR,Finset.univ_product_univ] using (Finset.expect_product (univ:Finset I) (univ:Finset J) f)

theorem cubeVertex_cons {n:ℕ} (x t:G) (h:Fin n→G) (a:Bool) (ω:Fin n→Bool) :
    cubeVertex x (Fin.cons t h) (Fin.cons a ω)=
      cubeVertex x h ω + (if a then t else 0) := by
  simp [cubeVertex,Fin.sum_univ_succ,add_assoc] <;> abel

theorem cubeProduct_cons {n:ℕ} (D:G→ℝ) (x t:G) (h:Fin n→G) :
    cubeProduct D x (Fin.cons t h)=cubeProduct (differWeight D t) x h := by
  unfold cubeProduct
  trans ∏ ω:Bool×(Fin n→Bool), D (cubeVertex x (Fin.cons t h) (Fin.cons ω.1 ω.2))
  · symm
    exact Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>Bool)) _ _ (fun _=>rfl)
  · rw [Fintype.prod_prod_type_right]
    apply prod_congr rfl; intro ω hω
    rw [Fintype.prod_bool]
    simp [cubeVertex_cons,differWeight,mul_comm]

theorem cubeEnergy_formula (D:G→ℝ) (n:ℕ) :
    cubeEnergy D n=meanR (fun h:Fin n→G=>meanR (fun x:G=>cubeProduct D x h)) := by
  induction n generalizing D with
  | zero =>
    simp [cubeEnergy,cubeProduct,cubeVertex,meanR_const]
  | succ n ih =>
    simp only [cubeEnergy,ih]
    symm
    trans meanR (fun v:G×(Fin n→G)=>meanR (fun x:G=>cubeProduct D x (Fin.cons v.1 v.2)))
    · exact Fintype.expect_equiv ((Fin.consEquiv (fun _ : Fin (n+1)=>G)).symm) _ _
        (fun h=>by change _=meanR (fun x:G=>cubeProduct D x (Fin.cons (h 0) (Fin.tail h))); rw [Fin.cons_self_tail])
    · rw [meanR_product]
      simp_rw [cubeProduct_cons]

theorem cubeEnergy_nonneg (D:G→ℝ) {n:ℕ} (hn:0 < n) : 0 ≤ cubeEnergy D n := by
  let L : List (LinearFactor G) := List.replicate n (0,fun _=>0)
  have h := linearCorrelation_cube D L (by intro f hf z; simp [L] at hf; simp [hf])
  have hzero : linearCorrelation D L=0 := by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [L,linearCorrelation,linearFactors,List.replicate_succ,meanR]
  simpa [hzero,L] using h

def cubeConflict {n:ℕ} [DecidableEq G] (x:G) (h:Fin n→G) : Prop :=
    ¬Function.Injective (cubeVertex x h : (Fin n→Bool)→G)

instance cubeConflict_decidable {n:ℕ} [DecidableEq G] (x:G) (h:Fin n→G) : Decidable (cubeConflict x h) := Classical.propDecidable _

theorem cube_pair_collision {n:ℕ} [DecidableEq G] (x:G) (ω η:Fin n→Bool) (hne:ω≠η) :
    meanR (fun h:Fin n→G=>if cubeVertex x h ω=cubeVertex x h η then (1:ℝ) else 0) =
      1/(Fintype.card G:ℝ) := by
  classical
  cases n with
  | zero => exact False.elim (hne (Subsingleton.elim _ _))
  | succ n =>
    obtain ⟨j,hj⟩ : ∃ j:Fin (n+1),ω j≠η j := by
      by_contra! h
      exact hne (funext h)
    let e := Fin.insertNthEquiv (fun _:Fin (n+1)=>G) j
    trans meanR (fun v:G×(Fin n→G)=>if cubeVertex x (e v) ω=cubeVertex x (e v) η then (1:ℝ) else 0)
    · symm; exact meanR_equiv e (fun h:Fin (n+1)→G=>if cubeVertex x h ω=cubeVertex x h η then (1:ℝ) else 0)
    · rw [meanR_product,meanR_comm]
      trans meanR (fun v:Fin n→G=>1/(Fintype.card G:ℝ))
      · congr 1; funext v
        let a := ∑ i:Fin n,if ω (j.succAbove i) then v i else 0
        let b := ∑ i:Fin n,if η (j.succAbove i) then v i else 0
        have he (t:G) : (cubeVertex x (e (t,v)) ω=cubeVertex x (e (t,v)) η) ↔
            (if ω j then t else 0)+a=(if η j then t else 0)+b := by
          unfold cubeVertex
          rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove _ j]
          simp [e,a,b,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
        simp_rw [he]
        cases hw:ω j <;> cases hh:η j
        · exact False.elim (hj (hw.trans hh.symm))
        · simp only [hw,hh, Bool.false_eq_true,ite_false,ite_true,zero_add]
          have hShift : ∀ t:G,a=t+b ↔ t=a-b := fun t=>by exact ⟨fun h=>by rw [h]; abel,fun h=>by rw [h]; abel⟩
          simp_rw [hShift]
          simp [meanR,Finset.expect,NNRat.smul_def,div_eq_mul_inv]
        · simp only [hw,hh, Bool.false_eq_true,ite_false,ite_true,zero_add]
          have hShift : ∀ t:G,t+a=b ↔ t=b-a := fun t=>by exact ⟨fun h=>by rw [←h]; abel,fun h=>by rw [h]; abel⟩
          simp_rw [hShift]
          simp [meanR,Finset.expect,NNRat.smul_def,div_eq_mul_inv]
        · exact False.elim (hj (hw.trans hh.symm))
      · exact meanR_const _

theorem cube_conflict_bound (n:ℕ) [DecidableEq G] (x:G) :
    meanR (fun h:Fin n→G=>if cubeConflict x h then (1:ℝ) else 0) ≤ 
      (4:ℝ)^n/(Fintype.card G:ℝ) := by
  classical
  let F := fun (ω η:Fin n→Bool) (h:Fin n→G)=>
       if ω≠η ∧ cubeVertex x h ω=cubeVertex x h η then (1:ℝ) else 0
  have hle : ∀ h:Fin n→G,(if cubeConflict x h then (1:ℝ) else 0) ≤ ∑ ω,∑ η,F ω η h := by
    intro h
    by_cases hh:cubeConflict x h
    · rw [if_pos hh]
      have h' : ∃ω η:Fin n→Bool,ω≠η ∧ cubeVertex x h ω=cubeVertex x h η := by
        obtain ⟨ω,η,he,hne⟩ := (show ∃ω η:Fin n→Bool,cubeVertex x h ω=cubeVertex x h η ∧ ω≠η from by
          simpa only [cubeConflict,Function.Injective,not_forall,not_imp,exists_prop] using hh)
        exact ⟨ω,η,hne,he⟩
      obtain ⟨ω,η,hne,he⟩ := h'
      have h1 : (1:ℝ) ≤ ∑ z,F ω z h := by
        have hh' := single_le_sum (f:=fun z=>F ω z h) (fun z _=>by unfold F;split<;>norm_num) (mem_univ η)
        simpa [F,hne,he] using hh'
      exact h1.trans (single_le_sum (f:=fun z=>∑ η,F z η h) (fun z _=>sum_nonneg fun z' _=>by unfold F;split<;>norm_num) (mem_univ ω))
    · rw [if_neg hh]
      exact sum_nonneg fun ω _=>sum_nonneg fun η _=>by unfold F;split<;>norm_num
  have H := meanR_mono hle
  change _ ≤ meanR (fun h=>∑ω,∑η,F ω η h) at H
  have hMean : meanR (fun h=>∑ω,∑η,F ω η h)=∑ω,∑η,meanR (F ω η) := by
    unfold meanR
    simp_rw [Finset.expect_sum_comm]
  rw [hMean] at H
  refine H.trans ?_
  have hp : ∀ ω η,meanR (F ω η) ≤ 1/(Fintype.card G:ℝ) := by
    intro ω η
    by_cases hne:ω=η
    · subst η; simp [F,meanR]
    · have he:=cube_pair_collision x ω η hne
      simpa [F,hne] using he.le
  calc
    _ ≤ ∑ω:Fin n→Bool,∑η:Fin n→Bool,(1/(Fintype.card G:ℝ)) :=
        sum_le_sum fun ω _=>sum_le_sum fun η _=>hp ω η
    _=_ := by simp [Fintype.card_fun]; rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; simp [div_eq_mul_inv,mul_assoc]

end PTZ.R564R566
