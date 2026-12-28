module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Finset Filter
namespace PTZ.R564R566

structure RectPlan where
  m : ℕ → ℕ
  b : ℕ → ℕ
  m_pos : ∀i,0 < m i
  b_pos : ∀i,0 < b i

def RectPlan.len (R:RectPlan) (i:ℕ) : ℕ := R.m i*R.b i

def RectPlan.start (R:RectPlan) (i:ℕ) : ℕ := ∑j∈range i,R.len j

theorem RectPlan.len_pos (R:RectPlan) (i:ℕ) : 0 < R.len i := Nat.mul_pos (R.m_pos i) (R.b_pos i)

theorem RectPlan.start_succ (R:RectPlan) (i:ℕ) : R.start (i+1)=R.start i+R.len i := sum_range_succ _ _

theorem RectPlan.start_strict (R:RectPlan) : StrictMono R.start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [R.start_succ]
  exact Nat.lt_add_of_pos_right (R.len_pos i)

theorem RectPlan.start_ge (R:RectPlan) (i:ℕ) : i ≤ R.start i := by
  induction i with
  | zero=>simp [RectPlan.start]
  | succ i ih=>rw [R.start_succ];have h:=R.len_pos i;omega

def RectPlan.stage (R:RectPlan) (n:ℕ) : ℕ :=
  Nat.find (show ∃ i,n < R.start (i+1) from ⟨n,lt_of_lt_of_le (by omega) (R.start_ge _)⟩)

theorem RectPlan.stage_lt (R:RectPlan) (n:ℕ) : n < R.start (R.stage n+1) := by unfold RectPlan.stage; exact Nat.find_spec (p:=fun i:ℕ=>n < R.start (i+1)) _

theorem RectPlan.stage_le (R:RectPlan) (n:ℕ) : R.start (R.stage n) ≤ n := by
  cases h:R.stage n with
  | zero=>simp [RectPlan.start]
  | succ i=>
    by_contra! hlt
    have h' : R.stage n ≤ i := Nat.find_min' _ hlt
    omega

theorem RectPlan.stage_eq (R:RectPlan) {i n:ℕ} (h₁:R.start i ≤ n) (h₂:n < R.start (i+1)) :
    R.stage n=i := by
  have h:=R.stage_lt n
  have h' := R.stage_le n
  rcases lt_trichotomy (R.stage n) i with hlt|he|hgt
  · have hh:=R.start_strict.monotone (show R.stage n+1 ≤ i by omega)
    omega
  · exact he
  · have hh:=R.start_strict.monotone (show i+1 ≤ R.stage n by omega)
    omega

theorem RectPlan.stage_monotone (R:RectPlan) : Monotone R.stage := by
  intro n N hn
  have h1:=R.stage_le n
  have h2:=R.stage_lt N
  by_contra! hgt
  have h3:=R.start_strict.monotone (show R.stage N+1 ≤ R.stage n by omega)
  omega

def RectPlan.groupAt (R:RectPlan) (n:ℕ) : ℕ := (n-R.start (R.stage n))/R.b (R.stage n)
def RectPlan.entryAt (R:RectPlan) (n:ℕ) : ℕ := (n-R.start (R.stage n))%R.b (R.stage n)

theorem RectPlan.groupAt_lt (R:RectPlan) (n:ℕ) : R.groupAt n < R.m (R.stage n) := by
  apply (Nat.div_lt_iff_lt_mul (R.b_pos _)).mpr
  have h1:=R.stage_lt n
  have h2:=R.stage_le n
  rw [R.start_succ] at h1
  unfold RectPlan.len at h1
  omega

theorem RectPlan.entryAt_lt (R:RectPlan) (n:ℕ) : R.entryAt n < R.b (R.stage n) :=
  Nat.mod_lt _ (R.b_pos _)

theorem RectPlan.index_decomp (R:RectPlan) (n:ℕ) :
    n=R.start (R.stage n)+R.groupAt n*R.b (R.stage n)+R.entryAt n := by
  have h:=Nat.mod_add_div (n-R.start (R.stage n)) (R.b (R.stage n))
  have hs:=R.stage_le n
  unfold RectPlan.groupAt RectPlan.entryAt
  rw [Nat.mul_comm ((n-R.start (R.stage n))/R.b (R.stage n))]
  omega

def RectPlan.concat {X:Type*} (R:RectPlan) (u:ℕ → ℕ → ℕ → X) (n:ℕ) : X :=
  u (R.stage n) (R.groupAt n) (R.entryAt n)

theorem RectPlan.concat_at (R:RectPlan) {X:Type*} (u:ℕ → ℕ → ℕ → X)
    (i t s:ℕ) (ht:t < R.m i) (hs:s < R.b i) :
    R.concat u (R.start i+t*R.b i+s)=u i t s := by
  have hB : t*R.b i+s < R.len i := by
    unfold RectPlan.len
    have h:=Nat.mul_le_mul_right (R.b i) (show t+1 ≤ R.m i by omega)
    rw [Nat.add_mul,one_mul] at h
    omega
  have hj : R.stage (R.start i+t*R.b i+s)=i := R.stage_eq (by omega) (by rw [R.start_succ];omega)
  have hSub : (R.start i+t*R.b i+s)-R.start i=t*R.b i+s := by omega
  unfold RectPlan.concat RectPlan.groupAt RectPlan.entryAt
  rw [hj,hSub,Nat.mul_comm t,Nat.add_comm (R.b i*t),
    Nat.add_mul_div_left _ _ (R.b_pos i),Nat.div_eq_of_lt hs,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]

theorem RectPlan.concat_same_stage_order (R:RectPlan) {n N:ℕ} (h:n < N) (he:R.stage n=R.stage N) :
    R.groupAt n < R.groupAt N ∨ (R.groupAt n=R.groupAt N ∧ R.entryAt n < R.entryAt N) := by
  have h1:=R.index_decomp n
  have h2:=R.index_decomp N
  have h3:=R.entryAt_lt n
  have h4:=R.entryAt_lt N
  rw [he] at h1 h3
  rcases lt_trichotomy (R.groupAt n) (R.groupAt N) with hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr ⟨hh,by rw [hh] at h1;omega⟩
  · have hn:=Nat.mul_le_mul_right (R.b (R.stage N)) (show R.groupAt N+1 ≤ R.groupAt n by omega)
    rw [Nat.add_mul,one_mul] at hn
    omega

variable {X:Type*} [AddCommMonoid X] (R:RectPlan) (u:ℕ → ℕ → ℕ → X)

theorem RectPlan.sum_full_groups (i t:ℕ) (ht:t ≤ R.m i) :
    (∑ n∈range (t*R.b i),R.concat u (R.start i+n))=
      ∑ q∈range t,∑ s∈range (R.b i),u i q s := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih (by omega)]
    congr 1
    apply sum_congr rfl
    intro s hs
    rw [show R.start i+(t*R.b i+s)=R.start i+t*R.b i+s by omega]
    exact R.concat_at u i t s (by omega) (mem_range.mp hs)

theorem RectPlan.sum_completed (N:ℕ) :
    (∑ n∈range (R.start N),R.concat u n)=
      ∑ i∈range N,∑ t∈range (R.m i),∑ s∈range (R.b i),u i t s := by
  induction N with
  | zero=>simp [RectPlan.start]
  | succ N ih=>
    rw [R.start_succ,RectPlan.len,sum_range_add,ih,sum_range_succ,R.sum_full_groups u N (R.m N) le_rfl]

theorem RectPlan.sum_partial (N:ℕ) :
    (∑ n∈range N,R.concat u n)=
      (∑ i∈range (R.stage N),∑ t∈range (R.m i),∑ s∈range (R.b i),u i t s)+
      (∑ t∈range (R.groupAt N),∑ s∈range (R.b (R.stage N)),u (R.stage N) t s)+
      ∑ s∈range (R.entryAt N),u (R.stage N) (R.groupAt N) s := by
  conv_lhs => rw [R.index_decomp N]
  rw [sum_range_add,sum_range_add,R.sum_completed u]
  have hFull := R.sum_full_groups u (R.stage N) (R.groupAt N) (R.groupAt_lt N).le
  rw [hFull]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [show R.start (R.stage N)+R.groupAt N*R.b (R.stage N)+s=
    R.start (R.stage N)+R.groupAt N*R.b (R.stage N)+s by rfl]
  exact R.concat_at u _ _ _ (R.groupAt_lt N) (lt_trans (mem_range.mp hs) (R.entryAt_lt N))

end PTZ.R564R566
