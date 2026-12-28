module
public import R533.ActualLengthFourCosine

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators

theorem screenRows4_exact:screenRows 4=[![(-2:ℤ),(0:ℤ),(0:ℤ),(2:ℤ)],![(-2:ℤ),(0:ℤ),(1:ℤ),(1:ℤ)],![(-2:ℤ),(0:ℤ),(2:ℤ),(0:ℤ)],![(-2:ℤ),(1:ℤ),(0:ℤ),(1:ℤ)],![(-2:ℤ),(1:ℤ),(1:ℤ),(0:ℤ)],![(-2:ℤ),(2:ℤ),(0:ℤ),(0:ℤ)],![(-1:ℤ),(-1:ℤ),(0:ℤ),(2:ℤ)],![(-1:ℤ),(-1:ℤ),(1:ℤ),(1:ℤ)],![(-1:ℤ),(-1:ℤ),(2:ℤ),(0:ℤ)],![(-1:ℤ),(0:ℤ),(-1:ℤ),(2:ℤ)],![(-1:ℤ),(0:ℤ),(2:ℤ),(-1:ℤ)],![(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)],![(-1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)],![(-1:ℤ),(2:ℤ),(-1:ℤ),(0:ℤ)],![(-1:ℤ),(2:ℤ),(0:ℤ),(-1:ℤ)],![(0:ℤ),(-2:ℤ),(0:ℤ),(2:ℤ)],![(0:ℤ),(-2:ℤ),(1:ℤ),(1:ℤ)],![(0:ℤ),(-2:ℤ),(2:ℤ),(0:ℤ)],![(0:ℤ),(-1:ℤ),(-1:ℤ),(2:ℤ)],![(0:ℤ),(-1:ℤ),(2:ℤ),(-1:ℤ)],![(0:ℤ),(0:ℤ),(-2:ℤ),(2:ℤ)],![(0:ℤ),(0:ℤ),(2:ℤ),(-2:ℤ)],![(0:ℤ),(1:ℤ),(-2:ℤ),(1:ℤ)],![(0:ℤ),(1:ℤ),(1:ℤ),(-2:ℤ)],![(0:ℤ),(2:ℤ),(-2:ℤ),(0:ℤ)],![(0:ℤ),(2:ℤ),(-1:ℤ),(-1:ℤ)],![(0:ℤ),(2:ℤ),(0:ℤ),(-2:ℤ)],![(1:ℤ),(-2:ℤ),(0:ℤ),(1:ℤ)],![(1:ℤ),(-2:ℤ),(1:ℤ),(0:ℤ)],![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)],![(1:ℤ),(-1:ℤ),(1:ℤ),(-1:ℤ)],![(1:ℤ),(0:ℤ),(-2:ℤ),(1:ℤ)],![(1:ℤ),(0:ℤ),(1:ℤ),(-2:ℤ)],![(1:ℤ),(1:ℤ),(-2:ℤ),(0:ℤ)],![(1:ℤ),(1:ℤ),(-1:ℤ),(-1:ℤ)],![(1:ℤ),(1:ℤ),(0:ℤ),(-2:ℤ)],![(2:ℤ),(-2:ℤ),(0:ℤ),(0:ℤ)],![(2:ℤ),(-1:ℤ),(-1:ℤ),(0:ℤ)],![(2:ℤ),(-1:ℤ),(0:ℤ),(-1:ℤ)],![(2:ℤ),(0:ℤ),(-2:ℤ),(0:ℤ)],![(2:ℤ),(0:ℤ),(-1:ℤ),(-1:ℤ)],![(2:ℤ),(0:ℤ),(0:ℤ),(-2:ℤ)]]:=by decide +kernel

theorem lengthFour_endpoints {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4→ℤ}(hk:affineRelation (fourTuple A B H) k)(hl:relationLength k=4):
    (k 0).natAbs≤1∧(k 3).natAbs≤1∧(k 3≠0→H≤2*B):=by
  have hm:=screenRows_complete hk.1 hl
  rw[screenRows4_exact] at hm
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hm
  obtain ⟨hA,hAB,hBH,hcop,hSum⟩:=hn
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num[affineRelation,Fin.sum_univ_four,fourTuple] at hk ⊢
  all_goals omega

noncomputable section

theorem actual_lengthFour_D_ge_H {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hb:affineBasis (fourTuple A B H) k b)(hk:affineRelation (fourTuple A B H) k)
    (hl:relationLength k=4): (H:ℝ)≤transverseDistance k b:=by
  obtain ⟨h0,h3,hB⟩:=lengthFour_endpoints hn hk hl
  have hhalf(i:Fin 4):(k i).natAbs≤2:=by
    have M:=relationLength_coordinate_half hk.1 i
    rw[hl] at M
    norm_num at M
    exact M
  obtain ⟨i,hi,hD⟩:=(normalized_D_formula hn hb).1
  have hDen:0< |(k i:ℝ)|:=abs_pos.mpr (by exact_mod_cast hi)
  rw[hD]
  apply (le_div_iff₀ hDen).2
  rw[←natAbs_real]
  have hA:=hn.1
  have hAB:=hn.2.1
  have hBH:=hn.2.2.1
  have hSum:=hn.2.2.2.2
  fin_cases i
  · change (H:ℝ)*((k 0).natAbs:ℝ)≤2*(complementDiameter A B H 0:ℝ)
    change k 0≠0 at hi
    have hK:(k 0).natAbs=1:=by omega
    rw[hK]
    change (H:ℝ)*((1:ℕ):ℝ)≤2*((H-A:ℕ):ℝ)
    norm_num only[Nat.cast_one,mul_one]
    have h: H≤2*(H-A):=by omega
    exact_mod_cast h
  · change (H:ℝ)*((k 1).natAbs:ℝ)≤2*(complementDiameter A B H 1:ℝ)
    have hN:((k 1).natAbs:ℝ)≤2:=by exact_mod_cast hhalf 1
    change (H:ℝ)*_≤2*(H:ℝ)
    simpa only[mul_comm] using mul_le_mul_of_nonneg_left hN (show (0:ℝ)≤H by positivity)
  · change (H:ℝ)*((k 2).natAbs:ℝ)≤2*(complementDiameter A B H 2:ℝ)
    have hN:((k 2).natAbs:ℝ)≤2:=by exact_mod_cast hhalf 2
    change (H:ℝ)*_≤2*(H:ℝ)
    simpa only[mul_comm] using mul_le_mul_of_nonneg_left hN (show (0:ℝ)≤H by positivity)
  · change (H:ℝ)*((k 3).natAbs:ℝ)≤2*(complementDiameter A B H 3:ℝ)
    change k 3≠0 at hi
    have hK:(k 3).natAbs=1:=by omega
    rw[hK]
    change (H:ℝ)*((1:ℕ):ℝ)≤2*(B:ℝ)
    norm_num only[Nat.cast_one,mul_one]
    exact_mod_cast (hB hi)

end
end R533.Actual
