module
public import R572.ActualDegree
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def liftSet {n:ℕ} (S:Finset (Fin n)) : Finset (Fin (n+1)) := S.map (Fin.succEmb n)
def addHead {n:ℕ} (b:Bool) (S:Finset (Fin n)) : Finset (Fin (n+1)) :=
  if b then insert 0 (liftSet S) else liftSet S
def dropHead {n:ℕ} (S:Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>i.succ∈S)

theorem mem_liftSet_succ {n:ℕ} (S:Finset (Fin n)) (i:Fin n) :
    i.succ∈liftSet S↔i∈S := by simp [liftSet]
theorem zero_not_mem_liftSet {n:ℕ} (S:Finset (Fin n)) :
    (0:Fin (n+1))∉liftSet S := by simp [liftSet]
theorem mem_addHead_succ {n:ℕ} (b:Bool) (S:Finset (Fin n)) (i:Fin n) :
    i.succ∈addHead b S↔i∈S := by cases b <;> simp [addHead,mem_liftSet_succ]
theorem zero_mem_addHead {n:ℕ} (b:Bool) (S:Finset (Fin n)) :
    (0:Fin (n+1))∈addHead b S↔b=true := by cases b <;> simp [addHead,zero_not_mem_liftSet]
theorem addHead_card {n:ℕ} (b:Bool) (S:Finset (Fin n)) :
    (addHead b S).card=S.card+(if b then 1 else 0) := by
  cases b
  · simp [addHead,liftSet]
  · change (insert 0 (liftSet S)).card=S.card+1
    rw [Finset.card_insert_of_notMem (zero_not_mem_liftSet S)]
    simp [liftSet]

def setSplitEquiv (n:ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n+1)) where
  toFun p := addHead p.1 p.2
  invFun S := (decide ((0:Fin (n+1))∈S),dropHead S)
  left_inv p := by
    apply Prod.ext
    · cases h:p.1 <;> simp [zero_mem_addHead,h]
    · ext i; simp [dropHead,mem_addHead_succ]
  right_inv S := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [zero_mem_addHead]
    · simp [mem_addHead_succ,dropHead]

theorem cubeMean_cons {n:ℕ} (f:Cube (n+1)→ℝ) :
    cubeMean f=(cubeMean (fun x=>f (Fin.cons true x))+cubeMean (fun x=>f (Fin.cons false x)))/2 := by
  let e : Bool × Cube n ≃ Cube (n+1) := Fin.consEquiv (fun _=>Bool)
  unfold cubeMean
  rw [←Equiv.sum_comp e f,Fintype.sum_prod_type,Fintype.sum_bool]
  have H (b:Bool) (x:Cube n) : e (b,x)=Fin.cons b x := rfl
  simp_rw [H]
  rw [pow_succ]
  ring

theorem walsh_lift_cons {n:ℕ} (S:Finset (Fin n)) (b:Bool) (x:Cube n) :
    walsh (liftSet S) (Fin.cons b x)=walsh S x := by
  unfold walsh liftSet
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  simp [sigma,boolVal]
theorem walsh_addHead_true {n:ℕ} (S:Finset (Fin n)) (b:Bool) (x:Cube n) :
    walsh (addHead true S) (Fin.cons b x)=(2*boolVal b-1)*walsh S x := by
  change walsh (insert 0 (liftSet S)) (Fin.cons b x)=_
  unfold walsh
  rw [Finset.prod_insert (zero_not_mem_liftSet S)]
  change sigma 0 (Fin.cons b x)*walsh (liftSet S) (Fin.cons b x)=_
  rw [walsh_lift_cons]
  simp [sigma,walsh]

def headEven {n:ℕ} (f:Cube (n+1)→ℝ) (x:Cube n) : ℝ :=
  (f (Fin.cons true x)+f (Fin.cons false x))/2
def headOdd {n:ℕ} (f:Cube (n+1)→ℝ) (x:Cube n) : ℝ :=
  (f (Fin.cons true x)-f (Fin.cons false x))/2

theorem headEven_coeff {n:ℕ} (f:Cube (n+1)→ℝ) (S:Finset (Fin n)) :
    coeff (headEven f) S=coeff f (liftSet S) := by
  unfold coeff
  rw [cubeMean_cons]
  simp_rw [walsh_lift_cons]
  have he : (fun x=>headEven f x*walsh S x) =
      (fun x=>(1/2:ℝ)*(f (Fin.cons true x)*walsh S x+f (Fin.cons false x)*walsh S x)) := by
    funext x; unfold headEven; ring
  rw [he,mean_smul,mean_add]
  ring

theorem headOdd_coeff {n:ℕ} (f:Cube (n+1)→ℝ) (S:Finset (Fin n)) :
    coeff (headOdd f) S=coeff f (addHead true S) := by
  unfold coeff
  rw [cubeMean_cons]
  simp_rw [walsh_addHead_true]
  have he : (fun x=>headOdd f x*walsh S x) =
      (fun x=>(1/2:ℝ)*(f (Fin.cons true x)*walsh S x-f (Fin.cons false x)*walsh S x)) := by
    funext x; unfold headOdd; ring
  rw [he,mean_smul,mean_sub]
  norm_num [boolVal]
  have H : (fun x:Cube n=> -(f (Fin.cons false x)*walsh S x)) =
      (fun x=> (-1:ℝ)*(f (Fin.cons false x)*walsh S x)) := by funext x; ring
  rw [H,mean_smul]; ring

theorem headEvenOdd_reconstruct {n:ℕ} (f:Cube (n+1)→ℝ) (x:Cube n) :
    f (Fin.cons true x)=headEven f x+headOdd f x ∧
      f (Fin.cons false x)=headEven f x-headOdd f x := by
  constructor <;> unfold headEven headOdd <;> ring

theorem sum_setSplit {n:ℕ} (F:Finset (Fin (n+1))→ℝ) :
    (∑ S:Finset (Fin (n+1)),F S)=
      (∑ S:Finset (Fin n),F (addHead true S))+
      (∑ S:Finset (Fin n),F (addHead false S)) := by
  rw [←Equiv.sum_comp (setSplitEquiv n) F,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

end R572
