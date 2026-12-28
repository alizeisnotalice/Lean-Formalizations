module
public import R572.ActualLayerEnergy
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem tail_deleting {n m:ℕ} (a:Fin n→ℝ) (ha:∀ i,0 ≤ a i) (hord:Antitone a)
    (hm:0 < m) (hmn:m ≤ n) (S:Finset (Fin n)) (hS:S.card=m-1) :
    (∑ i∈Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1),a i^2) ≤ 
    ∑ i∈Finset.univ.filter (fun i:Fin n=>i∉S),a i^2 := by
  let z : Fin n := ⟨m-1,by omega⟩
  let U : Finset (Fin n) := Finset.Iio z
  have hU : U.card=m-1 := by simp [U,z]
  have hc : (S \ U).card=(U \ S).card := by
    rw [Finset.card_sdiff,Finset.card_sdiff,hS,hU,Finset.inter_comm]
  have hle : ∑ i∈S \ U,a i^2  ≤  ∑ i∈U \ S,a i^2 := by
    calc
      _ ≤ ∑ i∈S \ U,a z^2 := Finset.sum_le_sum fun i hi=>by
        have hzi : z ≤ i := le_of_not_gt (by simpa [U] using (Finset.mem_sdiff.mp hi).2)
        exact pow_le_pow_left₀ (ha i) (hord hzi) 2
      _=∑ i∈U \ S,a z^2 := by simp [hc]
      _ ≤ _ := Finset.sum_le_sum fun i hi=>by
        have hiz : i ≤ z := le_of_lt (by simpa [U] using (Finset.mem_sdiff.mp hi).1)
        exact pow_le_pow_left₀ (ha z) (hord hiz) 2
  have hsplitS : (∑ i∈S \ U,a i^2)+(∑ i∈S∩U,a i^2)=∑ i∈S,a i^2 := by
    have he : S \ (S∩U)=S \ U := by ext i; simp
    rw [←he,Finset.sum_sdiff (Finset.inter_subset_left : S∩U⊆S)]
  have hsplitU : (∑ i∈U \ S,a i^2)+(∑ i∈S∩U,a i^2)=∑ i∈U,a i^2 := by
    rw [Finset.inter_comm S U]
    have he : U \ (U∩S)=U \ S := by ext i; simp
    rw [←he,Finset.sum_sdiff (Finset.inter_subset_left : U∩S⊆U)]
  have hsum : (∑ i∈S,a i^2) ≤ ∑ i∈U,a i^2 := by linarith
  have hTail : Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1)=Finset.univ \ U := by
    ext i
    simp [U,z,Fin.lt_def]
  have hTailS : Finset.univ.filter (fun i:Fin n=>i∉S)=Finset.univ \ S := by ext i; simp
  rw [hTail,hTailS]
  have h1 := Finset.sum_sdiff (f:=fun i=>a i^2) (Finset.subset_univ U)
  have h2 := Finset.sum_sdiff (f:=fun i=>a i^2) (Finset.subset_univ S)
  linarith

theorem squareTail {n m:ℕ} (g:Cube n→ℝ) (hg:∀ x,|g x|  ≤  1)
    (b:ℝ) (a:Fin n→ℝ) (ha:∀ i,0 < a i) (hord:Antitone a)
    (hm:0 < m) (hmn:m ≤ n)
    (hProj:project (2*m) g=fun x=>b+linearWalsh a x) :
    (∑ i∈Finset.univ.filter (fun i:Fin n =>m ≤ i.val+1),a i^2) ≤ (1-|b|)^2/m := by
  let tail := ∑ i∈Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1),a i^2
  let Z:=layerEnergy (m-1) (aProd a)
  let W:=layerEnergy m (aProd a)
  have hZ : 0 < Z := layerEnergy_pos (by omega) fun S _=>(aProd_pos ha S).ne'
  have h1 : Z*tail ≤ (m:ℝ)*W := by
    change _ ≤ (m:ℝ)*layerEnergy m (aProd a)
    rw [layerEnergy_recursion _ hm]
    unfold Z layerEnergy
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun S hS=>mul_le_mul_of_nonneg_left
      (tail_deleting a (fun i=>(ha i).le) hord hm hmn S ((layer_mem S).mp hS)) (sq_nonneg _)
  have h2 : (m:ℝ)^2*W ≤ (1-|b|)^2*Z := layer_weighted_test g hg b a ha hm hmn hProj
  have hmR : 0 < (m:ℝ) := by positivity
  apply (le_div_iff₀ hmR).mpr
  apply le_of_mul_le_mul_right _ hZ
  calc tail*(m:ℝ)*Z=(m:ℝ)*(Z*tail) := by ring
    _ ≤ (m:ℝ)*((m:ℝ)*W) := mul_le_mul_of_nonneg_left h1 hmR.le
    _=(m:ℝ)^2*W := by ring
    _ ≤ _ := h2

end R572
