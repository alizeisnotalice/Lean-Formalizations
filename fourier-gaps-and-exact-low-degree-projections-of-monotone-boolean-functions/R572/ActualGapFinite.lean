module
public import R572.ActualGapMass
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem dependsAll_iff_pos {n:ℕ} (f:BoolFunction n) :
    dependsAll f↔∀ i,0 < influence f i := by
  constructor
  · intro h i;exact (influence_pos_iff _ _).mpr (h i)
  · intro h i;exact (influence_pos_iff _ _).mp (h i)

theorem project_full {n d:ℕ} (hd:n  ≤  d) (f:Cube n→ℝ) : project d f=f := by
  funext x
  unfold project
  simp_rw [show ∀ S:Finset (Fin n),S.card ≤ d from fun S=>(by simpa using (Finset.card_le_univ S).trans (by simpa using hd)),if_true]
  exact fourier_inversion f x

theorem no_affine_allrelevant {n:ℕ} (hn:2  ≤  n) {f:BoolFunction n} (hf:Monotone f) (hAll:dependsAll f)
    (b:ℝ) : signReal f ≠ (fun x=>b+linearWalsh (influence f) x) := by
  intro he
  let i:Fin n:=⟨0,by omega⟩
  let j:Fin n:=⟨1,by omega⟩
  have hne:i≠j := by intro h;have hh:=congrArg Fin.val h;change 0=1 at hh;omega
  let x0:Cube n:=fun _=>false
  let x1:Cube n:=Function.update x0 i true
  let x2:Cube n:=Function.update x1 j true
  let a:=influence f
  have ha:∀ q,0 < a q := (dependsAll_iff_pos f).mp hAll
  have h01 : linearWalsh a x1-linearWalsh a x0=2*a i := by
    unfold linearWalsh
    rw [←Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [sigma,boolVal,x0,x1];ring
    · intro q hq hqi; simp [sigma,Function.update,x0,x1,hqi]
    · simp
  have h12 : linearWalsh a x2-linearWalsh a x1=2*a j := by
    unfold linearWalsh
    rw [←Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp [sigma,boolVal,x2,x1,x0,hne.symm];ring
    · intro q hq hqj;simp [sigma,Function.update,x2,hqj]
    · simp
  have H0:=congrFun he x0
  have H1:=congrFun he x1
  have H2:=congrFun he x2
  change signReal f x0=b+linearWalsh a x0 at H0
  change signReal f x1=b+linearWalsh a x1 at H1
  change signReal f x2=b+linearWalsh a x2 at H2
  have hL:signReal f x0<signReal f x1 := by linarith [ha i]
  have hR:signReal f x1<signReal f x2 := by linarith [ha j]
  cases e0:f x0 <;> cases e1:f x1 <;> cases e2:f x2 <;>
    norm_num [signReal,boolReal,boolVal,e0,e1,e2] at hL <;> norm_num [signReal,boolReal,boolVal,e0,e1,e2] at hR

theorem gap_lt_dim {n d:ℕ} (hn:2  ≤  n) {f:BoolFunction n} (hf:Monotone f)
    (hAll:dependsAll f) (hg:gap f d) : d<n := by
  by_contra! h
  have he:=gap_projection hf (by omega : 1 ≤ d) hg
  rw [project_full h] at he
  exact no_affine_allrelevant hn hf hAll _ he

def allBool (n:ℕ) (x:Cube n) : Bool := decide (∀ i,x i=true)
theorem allBool_monotone (n:ℕ) : Monotone (allBool n) := by
  intro x y hxy
  cases hx:allBool n x
  · exact Bool.false_le _
  · have hx':∀ i, x i=true := by simpa [allBool] using hx
    have hy:allBool n y=true := by
      unfold allBool
      apply decide_eq_true
      intro i
      have h:=hxy i
      rw [hx' i] at h
      cases hyi:y i
      · exact False.elim ((by decide : ¬(true ≤ false)) (hyi ▸ h))
      · rfl
    rw [hy]
theorem allBool_dependsAll (n:ℕ) : dependsAll (allBool n) := by
  intro i
  let x:Cube n:=fun _=>true
  refine ⟨x,?_⟩
  have h1:allBool n x=true := by simp [allBool,x]
  have h0:allBool n (flipCoord i x)=false := by
    unfold allBool
    apply decide_eq_false
    intro H
    have :=H i
    simp [flipCoord,x] at this
  rw [h1,h0];decide

theorem gapWitness_one (n:ℕ) : gapWitness n 1 :=
  ⟨allBool n,allBool_monotone n,allBool_dependsAll n,fun S h2 hd=>by omega⟩

theorem gapWitness_bounded {n:ℕ} (hn:2  ≤  n) : BddAbove {d:ℕ|gapWitness n d} := by
  refine ⟨n,?_⟩
  intro d hd
  obtain ⟨f,hf,hAll,hg⟩:=hd
  exact (gap_lt_dim hn hf hAll hg).le

theorem actual_gapLength_greatest {n:ℕ} (hn:2  ≤  n) :
    IsGreatest {d:ℕ|gapWitness n d} (gapLength n) := by
  have hne : ({d:ℕ|gapWitness n d}:Set ℕ).Nonempty := ⟨1,gapWitness_one n⟩
  have hb:=gapWitness_bounded hn
  exact ⟨Nat.sSup_mem hne hb,fun d hd=>le_csSup hb hd⟩

end R572
