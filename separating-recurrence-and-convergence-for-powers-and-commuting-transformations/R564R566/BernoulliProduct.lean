module
public import R564R566.CubeVertices
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566
variable {I:Type*} [Fintype I] [DecidableEq I]

def bernAtom (p:ℝ) (b:Bool) : ℝ := if b then p else 1-p

def bernWeight (p:I→ℝ) (ω:I→Bool) : ℝ := ∏ i,bernAtom (p i) (ω i)

def bernExpect (p:I→ℝ) (f:(I→Bool)→ℝ) : ℝ := ∑ω,bernWeight p ω*f ω

def boolReal (b:Bool) : ℝ := if b then 1 else 0

def bernCenter (p:I→ℝ) (ω:I→Bool) (i:I) : ℝ := boolReal (ω i)-p i

theorem bernWeight_nonneg (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (ω:I→Bool) :
    0 ≤ bernWeight p ω := by
  apply prod_nonneg
  intro i hi
  cases h:ω i <;> simp [bernAtom,h,hp,sub_nonneg.mpr]

theorem bernWeight_sum (p:I→ℝ) : ∑ω,bernWeight p ω=1 := by
  classical
  unfold bernWeight
  rw [←Fintype.prod_sum]
  simp [Fintype.sum_bool,bernAtom]

theorem bernExpect_const (p:I→ℝ) (c:ℝ) : bernExpect p (fun _=>c)=c := by
  rw [bernExpect,←sum_mul,bernWeight_sum,one_mul]

theorem bernExpect_mono (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    {f g:(I→Bool)→ℝ} (h:∀ω,f ω ≤ g ω) :
    bernExpect p f ≤ bernExpect p g :=
  by unfold bernExpect; exact sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left (h ω) (bernWeight_nonneg p hp ω)

theorem bernExpect_nonneg (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) {f:(I→Bool)→ℝ} (h:∀ω,0 ≤ f ω) :
    0 ≤ bernExpect p f := by simpa only [bernExpect_const] using bernExpect_mono p hp h

theorem bernExpect_prod (p:I→ℝ) (g:I→Bool→ℝ) :
    bernExpect p (fun ω=>∏ i,g i (ω i))=∏ i,(p i*g i true+(1-p i)*g i false) := by
  classical
  unfold bernExpect bernWeight
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i:I) (b:Bool)=>bernAtom (p i) b*g i b)]
  simp [Fintype.sum_bool,bernAtom]

theorem bernCenter_abs_le (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (ω:I→Bool) (i:I) :
    |bernCenter p ω i| ≤ 1 := by
  rw [bernCenter,abs_le]
  cases h:ω i <;> simp only [boolReal,h,Bool.false_eq_true,ite_false,ite_true,zero_sub] <;> constructor <;> linarith [(hp i).1,(hp i).2]

theorem bernExpect_center_product {V:Type*} [Fintype V] [Nonempty V] (p:I→ℝ)
    (e:V→I) (he:Function.Injective e) :
    bernExpect p (fun ω=>∏ v,bernCenter p ω (e v))=0 := by
  classical
  let S := univ.image e
  let g:I→Bool→ℝ := fun i b=>if i∈S then boolReal b-p i else 1
  have hEq (ω:I→Bool) : (∏ v,bernCenter p ω (e v))=∏ i,g i (ω i) := by
    trans ∏ i∈S,bernCenter p ω i
    · rw [show S=univ.image e by rfl,prod_image (fun x _ y _ h=>he h)]
    · trans ∏ i∈S,g i (ω i)
      · apply prod_congr rfl; intro i hi; simp [g,hi,bernCenter]
      · apply prod_subset (subset_univ _)
        intro i hi hnot
        simp [g,hnot]
  simp_rw [hEq]
  rw [bernExpect_prod]
  let v:V := Classical.choice inferInstance
  have hz : p (e v)*g (e v) true+(1-p (e v))*g (e v) false=0 := by
    have hmem : e v∈S:=mem_image_of_mem _ (mem_univ _)
    simp [g,hmem,boolReal]; ring
  exact prod_eq_zero (mem_univ (e v)) hz

theorem bernExpect_one_pick (p:I→ℝ) (i:I) :
    bernExpect p (fun ω=>boolReal (ω i))=p i := by
  classical
  let g : I→Bool→ℝ := fun j b=>if j=i then boolReal b else 1
  have he (ω:I→Bool) : boolReal (ω i)=∏ j,g j (ω j) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j hj hji; simp [g,hji]
    · simp
  simp_rw [he]
  rw [bernExpect_prod,prod_eq_single i]
  · simp [g,boolReal]
  · intro j hj hji; simp [g,hji]
  · simp

theorem bernExpect_two_pick (p:I→ℝ) {i j:I} (hne:i≠j) :
    bernExpect p (fun ω=>boolReal (ω i)*boolReal (ω j))=p i*p j := by
  classical
  let S : Finset I := {i,j}
  let g : I→Bool→ℝ := fun k b=>if k∈S then boolReal b else 1
  have he (ω:I→Bool) : boolReal (ω i)*boolReal (ω j)=∏ k,g k (ω k) := by
    trans ∏ k∈S,g k (ω k)
    · simp [S,g,hne,prod_insert]
    · apply prod_subset (subset_univ _); intro k hk hnot; simp [g,hnot]
  simp_rw [he]
  rw [bernExpect_prod]
  trans ∏ k∈S,(p k*g k true+(1-p k)*g k false)
  · symm; apply prod_subset (subset_univ _); intro k hk hn; simp [g,hn]
  · simp [S,g,hne,boolReal,prod_insert]

theorem bernExpect_exists_positive_le (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (f:(I→Bool)→ℝ) :
    ∃ω,0 < bernWeight p ω ∧ f ω ≤ bernExpect p f := by
  by_contra! h
  have hPos : ∃ω,0 < bernWeight p ω := by
    by_contra! hn
    have h0 : ∀ω,bernWeight p ω=0 := fun ω=>le_antisymm (hn ω) (bernWeight_nonneg p hp ω)
    have he:=bernWeight_sum p
    simp [h0] at he
  obtain ⟨ω,hω⟩:=hPos
  have hlt : bernExpect p f < bernExpect p f := by
    calc
      _=∑ω,bernWeight p ω * bernExpect p f := by rw [←sum_mul,bernWeight_sum,one_mul]
      _<∑ω,bernWeight p ω*f ω := by
        apply sum_lt_sum
        · intro v hv
          by_cases hz:bernWeight p v=0
          · simp [hz]
          · exact mul_le_mul_of_nonneg_left (le_of_lt (h v (lt_of_le_of_ne (bernWeight_nonneg p hp v) (Ne.symm hz)))) (bernWeight_nonneg p hp v)
        · exact ⟨ω,mem_univ _,mul_lt_mul_of_pos_left (h ω hω) hω⟩
  exact lt_irrefl _ hlt

theorem bern_zero_probability (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) {ω:I→Bool}
    (hω:0 < bernWeight p ω) (i:I) (hpi:p i=0) :
    ω i=false := by
  cases he:ω i
  · rfl
  · have hz : bernAtom (p i) (ω i)=0 := by simp [bernAtom,he,hpi]
    unfold bernWeight at hω
    rw [prod_eq_zero (mem_univ i) hz] at hω; exact False.elim ((lt_irrefl 0) hω)

end PTZ.R564R566
