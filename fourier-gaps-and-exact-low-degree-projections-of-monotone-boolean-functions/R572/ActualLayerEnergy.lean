module
public import R572.ActualWalshLayers
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem aProd_erase {n:ℕ} (a:Fin n→ℝ) {S:Finset (Fin n)} {i:Fin n} (hi:i∈S) :
    a i*aProd a (S.erase i)=aProd a S := by
  unfold aProd
  exact Finset.mul_prod_erase S a hi

theorem weighted_adjacent_inner {n k:ℕ} (a:Fin n→ℝ) (hk:0<k) :
    cubeMean (fun x=>layerSynthesis (k-1) (aProd a) x*layerSynthesis k (aProd a) x*linearWalsh a x)=
      (k:ℝ)*layerEnergy k (aProd a) := by
  rw [layer_shift_adjacent _ _ _ hk]
  unfold layerEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hcard := (layer_mem T).mp hT
  calc
    _ = ∑ i∈T,aProd a T^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have he:=aProd_erase a hi
      calc _ = aProd a T*(a i*aProd a (T.erase i)) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by simp [hcard]

theorem layerEnergy_recursion {n k:ℕ} (a:Fin n→ℝ) (hk:0<k) :
    (k:ℝ)*layerEnergy k (aProd a)=
      ∑ T∈layer n (k-1),aProd a T^2*(∑ i∈Finset.univ.filter (fun i:Fin n=>i∉T),a i^2) := by
  let L : Finset (Finset (Fin n) × Fin n) :=
    (Finset.univ : Finset (Finset (Fin n) × Fin n)).filter (fun p=>p.1.card=k ∧ p.2∈p.1)
  let R : Finset (Finset (Fin n) × Fin n) :=
    (Finset.univ : Finset (Finset (Fin n) × Fin n)).filter (fun p=>p.1.card=k-1 ∧ p.2∉p.1)
  have hL : (∑ p∈L,aProd a p.1^2)=(k:ℝ)*layerEnergy k (aProd a) := by
    unfold L
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    unfold layerEnergy layer
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hcard:S.card=k
    · simp only [hcard,true_and,if_pos rfl]
      rw [←Finset.sum_filter]
      have he : Finset.univ.filter (fun i:Fin n=>i∈S)=S := by ext i; simp
      rw [he]; simp [hcard]
    · simp [hcard]
  have hR : (∑ p∈R,aProd a p.1^2*a p.2^2)=
      ∑ T∈layer n (k-1),aProd a T^2*(∑ i∈Finset.univ.filter (fun i:Fin n=>i∉T),a i^2) := by
    unfold R
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    unfold layer
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hcard:S.card=k-1
    · simp only [hcard,true_and,if_pos rfl,Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h:i∈S <;> simp [h]
    · simp [hcard]
  rw [←hL,←hR]
  refine Finset.sum_bij (fun p _=>(p.1.erase p.2,p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have H : p.1.card=k ∧ p.2∈p.1 := by simpa [L] using hp
    simp [R,Finset.card_erase_of_mem H.2,H.1]
  · intro p hp q hq h
    have Hp : p.2∈p.1 := (show p.1.card=k ∧ p.2∈p.1 by simpa [L] using hp).2
    have Hq : q.2∈q.1 := (show q.1.card=k ∧ q.2∈q.1 by simpa [L] using hq).2
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    change p.1.erase p.2=q.1.erase q.2 at h1
    change p.2=q.2 at h2
    apply Prod.ext
    · calc p.1=insert p.2 (p.1.erase p.2) := (Finset.insert_erase Hp).symm
        _=insert q.2 (q.1.erase q.2) := by rw [h1,h2]
        _=q.1 := Finset.insert_erase Hq
    · exact h2
  · intro q hq
    have H : q.1.card=k-1 ∧ q.2∉q.1 := by simpa [R] using hq
    refine ⟨(insert q.2 q.1,q.2),?_,?_⟩
    · simp [L,Finset.card_insert_of_notMem H.2,H.1,show k-1+1=k by omega]
    · simp [Finset.erase_insert H.2]
  · intro p hp
    have H : p.2∈p.1 := (show p.1.card=k ∧ p.2∈p.1 by simpa [L] using hp).2
    change aProd a p.1^2 = aProd a (p.1.erase p.2)^2*a p.2^2
    rw [←aProd_erase a H] at *
    ring

theorem layer_weighted_test {n m:ℕ} (g:Cube n→ℝ) (hg:∀ x, |g x|  ≤  1)
    (b:ℝ) (a:Fin n→ℝ) (ha:∀ i, 0 < a i) (hm:0 < m) (hmn:m ≤ n)
    (hProj:project (2*m) g=fun x=>b+linearWalsh a x) :
    (m:ℝ)^2*layerEnergy m (aProd a) ≤ (1-|b|)^2*layerEnergy (m-1) (aProd a) := by
  let Z := layerEnergy (m-1) (aProd a)
  let W := layerEnergy m (aProd a)
  have hZ : 0 < Z := layerEnergy_pos (by omega) fun S _=>(aProd_pos ha S).ne'
  have hW : 0 < W := layerEnergy_pos hmn fun S _=>(aProd_pos ha S).ne'
  let X:=layerSynthesis (m-1) (aProd a)
  let Y:=layerSynthesis m (aProd a)
  let u:=Real.sqrt W
  let v:=Real.sqrt Z
  let P:Cube n→ℝ:=fun x=>u*X x+v*Y x
  have hu : 0 < u := Real.sqrt_pos.mpr hW
  have hv : 0 < v := Real.sqrt_pos.mpr hZ
  have hu2 : u^2=W := Real.sq_sqrt hW.le
  have hv2 : v^2=Z := Real.sq_sqrt hZ.le
  have hX:degreeLE m X := degree_mono (by omega) (layerSynthesis_degree _)
  have hY:degreeLE m Y := layerSynthesis_degree _
  have hP:degreeLE m P := degree_add (degree_smul u hX) (degree_smul v hY)
  have hCross : cubeMean (fun x=>X x*Y x)=0 := by
    unfold X Y
    rw [layerSynthesis_inner,if_neg (by omega)]
  have hSquare : cubeMean (fun x=>P x^2)=2*W*Z := by
    have he : (fun x=>P x^2)=(fun x=>u^2*X x^2+v^2*Y x^2+(2*u*v)*(X x*Y x)) := by
      funext x; unfold P; ring
    rw [he,mean_add,mean_add,mean_smul,mean_smul,mean_smul,hCross]
    change u^2*cubeMean (fun x=>layerSynthesis (m-1) (aProd a) x^2)+v^2*cubeMean (fun x=>layerSynthesis m (aProd a) x^2)+(2*u*v)*0=_
    rw [layerSynthesis_sq,layerSynthesis_sq,hu2,hv2]
    change W*Z+Z*W+2*u*v*0=_; ring
  have hShift : cubeMean (fun x=>P x^2*linearWalsh a x)=(2*u*v)*(m:ℝ)*W := by
    have he : (fun x=>P x^2*linearWalsh a x)=
        fun x=>u^2*(X x*X x*linearWalsh a x)+v^2*(Y x*Y x*linearWalsh a x)+(2*u*v)*(X x*Y x*linearWalsh a x) := by
      funext x; unfold P; ring
    rw [he,mean_add,mean_add,mean_smul,mean_smul,mean_smul]
    unfold X Y
    rw [layer_shift_same_zero,layer_shift_same_zero,weighted_adjacent_inner _ hm]
    change u^2*0+v^2*0+2*u*v*((m:ℝ)*W)=_;ring
  have ht:=squareTest_abs g hg b a hProj hP
  rw [hSquare,hShift,abs_of_nonneg (by positivity)] at ht
  have h1 : (m:ℝ)*u ≤ (1-|b|)*v := by
    have hpos : 0 < 2*v*W := by positivity
    apply le_of_mul_le_mul_right _ hpos
    calc (m:ℝ)*u*(2*v*W)= (2*u*v)*(m:ℝ)*W := by ring
      _ ≤ (1-|b|)*(2*W*Z) := ht
      _=(1-|b|)*v*(2*v*W) := by rw [←hv2]; ring
  have h2:=sq_le_sq' (by linarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) hu.le]) h1
  calc (m:ℝ)^2*layerEnergy m (aProd a)=((m:ℝ)*u)^2 := by rw [mul_pow,hu2]
    _ ≤ ((1-|b|)*v)^2 := h2
    _=_ := by rw [mul_pow,hv2]
end R572
