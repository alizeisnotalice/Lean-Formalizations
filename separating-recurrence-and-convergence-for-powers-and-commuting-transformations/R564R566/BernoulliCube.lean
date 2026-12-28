module
public import R564R566.BernoulliProduct
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem bernExpect_sum (p:I→ℝ) (f:J→(I→Bool)→ℝ) :
    bernExpect p (fun ω=>∑ j,f j ω)=∑ j,bernExpect p (f j) := by
  unfold bernExpect
  simp_rw [mul_sum]
  rw [sum_comm]

theorem bernExpect_smul (p:I→ℝ) (a:ℝ) (f:(I→Bool)→ℝ) :
    bernExpect p (fun ω=>a*f ω)=a*bernExpect p f := by
  unfold bernExpect
  rw [mul_sum]
  apply sum_congr rfl;intro i hi;ring

theorem bernExpect_add (p:I→ℝ) (f g:(I→Bool)→ℝ) :
    bernExpect p (fun ω=>f ω+g ω)=bernExpect p f+bernExpect p g := by
  simp [bernExpect,mul_add,sum_add_distrib]

theorem bernExpect_meanR (p:I→ℝ) (f:J→(I→Bool)→ℝ) :
    bernExpect p (fun ω=>meanR (fun j=>f j ω))=meanR (fun j=>bernExpect p (f j)) := by
  unfold bernExpect meanR
  simp_rw [Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ (fun j ω=>bernWeight p ω*f j ω)).symm

def bernRow {Y G:Type*} [Fintype Y] [Fintype G] (p:Y×G→ℝ) (ω:Y×G→Bool) (y:Y) : G→ℝ :=
    fun s=>bernCenter p ω (y,s)

theorem bernCubeProduct_bound {Y G:Type*} [Fintype Y] [DecidableEq Y] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (p:Y×G→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (y:Y) (x:G) {n:ℕ} (h:Fin n→G) :
    bernExpect p (fun ω=>cubeProduct (bernRow p ω y) x h) ≤ if cubeConflict x h then 1 else 0 := by
  classical
  by_cases hc:cubeConflict x h
  · rw [if_pos hc,←bernExpect_const p 1]
    apply bernExpect_mono _ hp
    intro ω
    have H : |cubeProduct (bernRow p ω y) x h| ≤ 1 := by
      rw [cubeProduct,Finset.abs_prod]
      exact prod_le_one₀ (fun i hi=>abs_nonneg _) (fun i hi=>bernCenter_abs_le p hp ω _)
    exact (le_abs_self _).trans H
  · rw [if_neg hc]
    have hInj : Function.Injective (fun ξ:Fin n→Bool=>(y,cubeVertex x h ξ)) := by
      have h := not_not.mp hc
      intro u v huv
      exact h (congrArg Prod.snd huv)
    unfold cubeProduct bernRow
    exact (bernExpect_center_product p _ hInj).le

theorem bernCubeEnergy_bound {Y G:Type*} [Fintype Y] [DecidableEq Y] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (p:Y×G→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (y:Y) (n:ℕ) :
    bernExpect p (fun ω=>cubeEnergy (bernRow p ω y) n) ≤ 4^n/(Fintype.card G:ℝ) := by
  classical
  simp_rw [cubeEnergy_formula,bernExpect_meanR]
  refine (meanR_mono (fun h=>meanR_mono (fun x=>bernCubeProduct_bound p hp y x h))).trans ?_
  rw [meanR_comm]
  trans meanR (fun _ : G=>(4:ℝ)^n/(Fintype.card G:ℝ))
  · exact meanR_mono fun x=>cube_conflict_bound n x
  · rw [meanR_const]

def bernSelected {Y G:Type*} [Fintype Y] [Fintype G] (ω:Y×G→Bool) : Finset (Y×G) :=
    univ.filter fun a=>ω a=true

def collisionCost {Y G:Type*} [Fintype Y] [Fintype G] [DecidableEq Y] (ω:Y×G→Bool) : ℝ :=
  ∑ s:G,∑ y:Y,∑ z:Y,if y≠z then boolReal (ω (y,s))*boolReal (ω (z,s)) else 0

theorem collisionCost_nonneg {Y G:Type*} [Fintype Y] [Fintype G] [DecidableEq Y] (ω:Y×G→Bool) :
    0 ≤ collisionCost ω := by
  unfold collisionCost
  apply sum_nonneg; intro s hs
  apply sum_nonneg; intro y hy
  apply sum_nonneg; intro z hz
  split <;> simp [boolReal] <;> positivity

theorem collisionCost_mean {Y G:Type*} [Fintype Y] [Fintype G] [DecidableEq Y] [DecidableEq G]
    (p:Y×G→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (L M:ℝ) (hL:0 ≤ L) (hM:0 < M)
    (hTotal:∑ a,p a=L) (hCap:∀s,∑ y,p (y,s) ≤ L/M) :
    bernExpect p collisionCost  ≤  L^2/M := by
  classical
  unfold collisionCost
  simp_rw [bernExpect_sum]
  have h (s:G) (y z:Y) : bernExpect p (fun ω=>if y≠z then boolReal (ω (y,s))*boolReal (ω (z,s)) else 0) ≤ p (y,s)*p (z,s) := by
    by_cases hy:y=z
    · simp [hy,bernExpect_const]; exact mul_nonneg (hp _).1 (hp _).1
    · simp only [hy,ne_eq,not_false_eq_true,ite_true]
      exact (bernExpect_two_pick p (show (y,s)≠(z,s) from fun he=>hy (congrArg Prod.fst he))).le
  refine (sum_le_sum (fun s hs=>sum_le_sum (fun y hy=>sum_le_sum (fun z hz=>h s y z)))).trans ?_
  calc
    _ = ∑ s:G,(∑ y:Y,p (y,s))^2 := by
      apply sum_congr rfl; intro s hs; rw [pow_two,sum_mul]; simp_rw [mul_sum]
    _  ≤  ∑ s:G,(L/M)*(∑ y:Y,p (y,s)) := by
      apply sum_le_sum; intro s hs
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hCap s) (sum_nonneg fun y _=>(hp _).1)
    _ = L^2/M := by
      rw [←mul_sum,←Fintype.sum_prod_type_right',hTotal]
      ring

theorem bernCube_selected_outcome {Y G:Type*} [Fintype Y] [Nonempty Y] [Fintype G] [AddCommGroup G]
    [DecidableEq G] [DecidableEq Y] (p:Y×G→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (n:ℕ) (hn:0 < n) (L M:ℝ) (hL:0 < L) (hM:0 < M)
    (hTotal:∑ a,p a=L) (hCap:∀s,∑ y,p (y,s) ≤ L/M) :
    ∃ ω:Y×G→Bool,0 < bernWeight p ω ∧
      (∀ y,cubeEnergy (bernRow p ω y) n ≤ 2*((Fintype.card Y:ℝ)*4^n/(Fintype.card G:ℝ))) ∧
      collisionCost ω  ≤  2*L^2/M := by
  let a:ℝ := (Fintype.card Y:ℝ)*4^n/(Fintype.card G:ℝ)
  let b:ℝ := L^2/M
  have ha : 0 < a := by dsimp [a];positivity
  have hb : 0 < b := by dsimp [b];positivity
  let f := fun ω:Y×G→Bool=>(∑ y,cubeEnergy (bernRow p ω y) n)/a + collisionCost ω/b
  have hE : bernExpect p f ≤ 2 := by
    unfold f
    simp_rw [bernExpect_add,div_eq_inv_mul,bernExpect_smul,bernExpect_sum]
    have h1 : ∑ y:Y,bernExpect p (fun ω=>cubeEnergy (bernRow p ω y) n) ≤ a := by
      calc
        _  ≤  ∑ y:Y,(4:ℝ)^n/(Fintype.card G:ℝ) := sum_le_sum fun y hy=>bernCubeEnergy_bound p hp y n
        _=a := by simp [a];ring
    have h2 := collisionCost_mean p hp L M hL.le hM hTotal hCap
    have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
    have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb.le)
    rw [inv_mul_cancel₀ ha.ne'] at h1'
    change b⁻¹*bernExpect p collisionCost ≤ b⁻¹*b at h2'
    rw [inv_mul_cancel₀ hb.ne'] at h2'
    linarith
  obtain ⟨ω,hω,hf⟩:=bernExpect_exists_positive_le p hp f
  have hCost:=hf.trans hE
  have hSum : 0 ≤ ∑ y:Y,cubeEnergy (bernRow p ω y) n :=
    sum_nonneg fun y _=>cubeEnergy_nonneg _ hn
  have hCol := collisionCost_nonneg ω
  have hA : ∑ y:Y,cubeEnergy (bernRow p ω y) n ≤ 2*a := by
    apply (div_le_iff₀ ha).mp
    dsimp [f] at hCost
    have h := div_nonneg hCol hb.le
    linarith
  have hB : collisionCost ω ≤ 2*b := by
    apply (div_le_iff₀ hb).mp
    dsimp [f] at hCost
    have h := div_nonneg hSum ha.le
    linarith
  refine ⟨ω,hω,?_,?_⟩
  · intro y
    exact (single_le_sum (fun z hz=>cubeEnergy_nonneg _ hn) (mem_univ y)).trans hA
  · convert hB using 1 <;> dsimp [b] <;> ring

end PTZ.R564R566
