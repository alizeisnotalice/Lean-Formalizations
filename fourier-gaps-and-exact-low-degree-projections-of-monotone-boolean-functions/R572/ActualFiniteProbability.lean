module
public import R572.ActualCentralBand
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def finiteExpectation {Ω:Type*} [Fintype Ω] (w f:Ω→ℝ) : ℝ := ∑ x,w x*f x
def probabilityWeight {Ω:Type*} [Fintype Ω] (w:Ω→ℝ) : Prop :=
  (∀ x,0 ≤ w x) ∧ (∑ x,w x)=1

theorem finiteExpectation_add {Ω:Type*} [Fintype Ω] (w f g:Ω→ℝ) :
    finiteExpectation w (fun x=>f x+g x)=finiteExpectation w f+finiteExpectation w g := by
  unfold finiteExpectation;simp_rw [mul_add,Finset.sum_add_distrib]
theorem finiteExpectation_sub {Ω:Type*} [Fintype Ω] (w f g:Ω→ℝ) :
    finiteExpectation w (fun x=>f x-g x)=finiteExpectation w f-finiteExpectation w g := by
  unfold finiteExpectation;simp_rw [mul_sub,Finset.sum_sub_distrib]
theorem finiteExpectation_smul {Ω:Type*} [Fintype Ω] (w f:Ω→ℝ) (c:ℝ) :
    finiteExpectation w (fun x=>c*f x)=c*finiteExpectation w f := by
  unfold finiteExpectation;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x hx;ring
theorem finiteExpectation_finset_sum {Ω ι:Type*} [Fintype Ω] (w:Ω→ℝ) (I:Finset ι) (f:ι→Ω→ℝ) :
    finiteExpectation w (fun x=>∑ i∈I,f i x)=∑ i∈I,finiteExpectation w (f i) := by
  unfold finiteExpectation;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
theorem finiteExpectation_const {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w) (a:ℝ) :
    finiteExpectation w (fun _=>a)=a := by
  unfold finiteExpectation;rw [←Finset.sum_mul,hw.2,one_mul]
theorem finiteExpectation_mono {Ω:Type*} [Fintype Ω] {w f g:Ω→ℝ} (hw:probabilityWeight w)
    (hfg:∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g :=
  Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (hfg x) (hw.1 x)
theorem finiteExpectation_nonnegative {Ω:Type*} [Fintype Ω] {w f:Ω→ℝ} (hw:probabilityWeight w)
    (hf:∀ x, 0 ≤ f x) : 0 ≤ finiteExpectation w f :=
  Finset.sum_nonneg fun x _=>mul_nonneg (hw.1 x) (hf x)

theorem finiteExpectation_exists_le {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w) (f:Ω→ℝ) :
    ∃ x,f x ≤ finiteExpectation w f := by
  have hne : (Finset.univ:Finset Ω).Nonempty := by
    by_contra! h
    have h0 : (Finset.univ:Finset Ω)=∅ := h
    have he:=hw.2;rw [h0,Finset.sum_empty] at he;norm_num at he
  obtain ⟨x,hx,hmin⟩:=Finset.exists_min_image _ f hne
  refine ⟨x,?_⟩
  rw [←finiteExpectation_const hw (f x)]
  exact finiteExpectation_mono hw fun y=>hmin y (Finset.mem_univ y)

def productWeight {ι α:Type*} [Fintype ι] (p:ι→α→ℝ) (ω:ι→α) : ℝ := ∏ i,p i (ω i)

theorem productWeight_probability {ι α:Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (p:ι→α→ℝ) (hp:∀ i, probabilityWeight (p i)) :
    probabilityWeight (productWeight p) := by
  constructor
  · intro ω;exact Finset.prod_nonneg fun i _=>(hp i).1 _
  · unfold productWeight
    rw [←Fintype.prod_sum]
    simp_rw [(hp _).2];simp

theorem productExpectation_factor {ι α:Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p f:ι→α→ℝ) :
    finiteExpectation (productWeight p) (fun ω=>∏ i,f i (ω i)) =
      ∏ i,finiteExpectation (p i) (f i) := by
  unfold finiteExpectation productWeight
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a=>p i a*f i a)).symm

def bitWeight (p:ℝ) (b:Bool) : ℝ := if b then p else 1-p
theorem bitWeight_probability {p:ℝ} (hp:p∈Icc (0:ℝ) 1) : probabilityWeight (bitWeight p) := by
  constructor
  · intro b;cases b <;> simp [bitWeight,hp.1,hp.2]
  · rw [Fintype.sum_bool];simp [bitWeight] <;> ring

def avoidance {ι:Type*} (A:Finset ι) (ω:ι→Bool) : ℝ :=
  if ∀ i∈A,ω i=false then 1 else 0

theorem avoidance_product {ι:Type*} [Fintype ι] [DecidableEq ι] (A:Finset ι) (ω:ι→Bool) :
    avoidance A ω=∏ i:ι,if i∈A then if ω i=false then (1:ℝ) else 0 else 1 := by
  unfold avoidance
  by_cases h:∀ i∈A,ω i=false
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one (fun i _=>by by_cases H:i∈A <;> simp [H,h])
  · rw [if_neg h]
    push_neg at h;obtain ⟨i,hi,hω⟩:=h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hω])

theorem avoidance_expectation {ι:Type*} [Fintype ι] [DecidableEq ι] (p:ι→ℝ)
    (hp:∀ i, p i∈Icc (0:ℝ) 1) (A:Finset ι) :
    finiteExpectation (productWeight (fun i=>bitWeight (p i))) (avoidance A)=∏ i∈A,(1-p i) := by
  have he : avoidance A=fun ω=>∏ i:ι,if i∈A then if ω i=false then (1:ℝ) else 0 else 1 := funext (avoidance_product A)
  rw [he,productExpectation_factor (fun i=>bitWeight (p i)) (fun i b=>if i∈A then if b=false then 1 else 0 else 1)]
  have h (i:ι) : finiteExpectation (bitWeight (p i)) (fun b=>if i∈A then if b=false then 1 else 0 else 1)=
    if i∈A then 1-p i else 1 := by
    unfold finiteExpectation
    rw [Fintype.sum_bool]
    by_cases hi:i∈A <;> simp [hi,bitWeight] <;> ring
  simp_rw [h]
  rw [←Finset.prod_filter]
  congr 1;ext i;simp

theorem avoidance_union {ι:Type*} [DecidableEq ι] (A B:Finset ι) (ω:ι→Bool) :
    avoidance A ω*avoidance B ω=avoidance (A∪B) ω := by
  unfold avoidance
  have he:(∀ i∈A∪B,ω i=false)↔(∀ i∈A,ω i=false) ∧ (∀ i∈B,ω i=false) := by
    simp only [Finset.mem_union];constructor
    · intro h;exact ⟨fun i hi=>h i (Or.inl hi),fun i hi=>h i (Or.inr hi)⟩
    · rintro ⟨ha,hb⟩ i (h|h);exact ha i h;exact hb i h
  by_cases ha:∀ i∈A,ω i=false <;> by_cases hb:∀ i∈B,ω i=false
  · rw [if_pos ha,if_pos hb,if_pos (he.mpr ⟨ha,hb⟩)];norm_num
  · rw [if_pos ha,if_neg hb,if_neg (fun h=>hb (he.mp h).2)];norm_num
  · rw [if_neg ha,if_pos hb,if_neg (fun h=>ha (he.mp h).1)];norm_num
  · rw [if_neg ha,if_neg hb,if_neg (fun h=>ha (he.mp h).1)];norm_num

theorem exp_avoidance {ι:Type*} [Fintype ι] [DecidableEq ι] (h:ι→ℝ) (hh:∀ i, 0 ≤ h i) (A:Finset ι) :
    finiteExpectation (productWeight (fun i=>bitWeight (1-Real.exp (-h i)))) (avoidance A)=
      Real.exp (-(∑ i∈A,h i)) := by
  rw [avoidance_expectation]
  · simp_rw [sub_sub_cancel]
    rw [←Real.exp_sum,Finset.sum_neg_distrib]
  · intro i
    have H:Real.exp (-h i) ≤ 1 := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith [hh i])
    exact ⟨by linarith,by linarith [Real.exp_nonneg (-h i)]⟩

def covariance {Ω:Type*} [Fintype Ω] (w f g:Ω→ℝ) : ℝ :=
  finiteExpectation w (fun x=>f x*g x)-finiteExpectation w f*finiteExpectation w g

theorem exp_avoidance_cov_bound {ι:Type*} [Fintype ι] [DecidableEq ι] (h:ι→ℝ) (hh:∀ i, 0 ≤ h i) (A B:Finset ι) :
    0 ≤ covariance (productWeight (fun i=>bitWeight (1-Real.exp (-h i)))) (avoidance A) (avoidance B) ∧
    covariance (productWeight (fun i=>bitWeight (1-Real.exp (-h i)))) (avoidance A) (avoidance B)
       ≤ ∑ i∈A∩B,h i := by
  unfold covariance
  simp_rw [avoidance_union,exp_avoidance h hh]
  have hS:=Finset.sum_union_inter (f:=h) (s₁:=A) (s₂:=B)
  have he : Real.exp (-(∑ i∈A,h i))*Real.exp (-(∑ i∈B,h i)) =
      Real.exp (-(∑ i∈A∪B,h i))*Real.exp (-(∑ i∈A∩B,h i)) := by
    rw [←Real.exp_add,←Real.exp_add];congr 1;linarith
  rw [he]
  have hFac : Real.exp (-(∑ i∈A∪B,h i))-Real.exp (-(∑ i∈A∪B,h i))*Real.exp (-(∑ i∈A∩B,h i))=Real.exp (-(∑ i∈A∪B,h i))*(1-Real.exp (-(∑ i∈A∩B,h i))) := by ring
  simp only [hFac]
  have hU : 0 ≤ ∑ i∈A∪B,h i := Finset.sum_nonneg fun i _=>hh i
  have hI : 0 ≤ ∑ i∈A∩B,h i := Finset.sum_nonneg fun i _=>hh i
  have hE : Real.exp (-(∑ i∈A∩B,h i)) ≤ 1 := (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith))
  have hE' : 1-Real.exp (-(∑ i∈A∩B,h i)) ≤ ∑ i∈A∩B,h i := by
    linarith [Real.add_one_le_exp (-(∑ i∈A∩B,h i))]
  have hEU : Real.exp (-(∑ i∈A∪B,h i))≤1 := by
    rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hE),?_⟩
  calc _≤1*(1-Real.exp (-(∑ i∈A∩B,h i))) := mul_le_mul_of_nonneg_right hEU (sub_nonneg.mpr hE)
    _≤_ := by rw [one_mul];exact hE'
end R572
