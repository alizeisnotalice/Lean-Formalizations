module
public import R604.ActualFlatGridSharp

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section

theorem flatGridCell_pairwise {k m:ℕ} (hm:0<m):
    Pairwise (fun q q':Fin k→Fin m=>Disjoint (flatGridCell q) (flatGridCell q')):=by
  intro q q' h
  obtain ⟨i,hi⟩:=Function.ne_iff.mp h
  have hi':(q i).val≠(q' i).val:=fun he=>hi (Fin.ext he)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  apply disjoint_left.mpr
  intro x hx hx'
  rcases lt_or_gt_of_ne hi' with hL|hR
  · have H:(((q i).val:ℝ)+1)/(m:ℝ)≤((q' i).val:ℝ)/(m:ℝ):=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hL) hmR.le
    linarith [(hx i).2,(hx' i).1]
  · have H:(((q' i).val:ℝ)+1)/(m:ℝ)≤((q i).val:ℝ)/(m:ℝ):=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hR) hmR.le
    linarith [(hx' i).2,(hx i).1]

theorem flatGridCell_injective {k m:ℕ} (hm:0<m):
    Function.Injective (flatGridCell (k:=k) (m:=m)) :=by
  intro q q' h
  by_contra hn
  have H:Disjoint (flatGridCell q) (flatGridCell q'):=flatGridCell_pairwise hm hn
  rw [←h,disjoint_self] at H
  exact Set.notMem_empty _ (H ▸ flatGridCenter_mem hm q)

theorem flatGrid_exact_components {k m:ℕ} (hm:0<m):
    Set.range (flatGridCell (k:=k) (m:=m))=
      {C:Set (Ambient k)|∃x∈flatGridComplement k m,C=connectedComponentIn (flatGridComplement k m) x}:=by
  ext C
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨flatGridCenter q,flatGridCell_subset_complement hm q (flatGridCenter_mem hm q),
      flatGridCell_component hm q⟩
  · rintro ⟨x,hx,rfl⟩
    rw [flatGridComplement_cover hm] at hx
    obtain ⟨q,hq⟩:=mem_iUnion.mp hx
    refine ⟨q,?_⟩
    have HX:x∈connectedComponentIn (flatGridComplement k m) (flatGridCenter q):=flatGridCell_component hm q ▸ hq
    rw [flatGridCell_component hm q,connectedComponentIn_eq HX]

/-- Exact order L^(d−1) attained by genuine cells of a polynomial
wall of degree at most L, for each fixed positive parameter dimension d.
No artificial list with repeated identical components is used. -/
theorem actual_partition_sharp_degree (k L:ℕ) (hL:0<L):
    ∃ (m:ℕ) (hm:0<m),
    (flatGridPolynomial (k+1) m).totalDegree≤L ∧
    Function.Injective (flatGridCell (k:=k+1) (m:=m)) ∧
    Set.range (flatGridCell (k:=k+1) (m:=m))=
      {C:Set (Ambient (k+1))|∃x∈flatGridComplement (k+1) m,C=connectedComponentIn (flatGridComplement (k+1) m) x} ∧
    ∃ f:AmbientL2 (k+2),0<‖f‖ ∧
      ((L:ℝ)/((k:ℝ)+1))^k*‖f‖^2≤∑q:Fin (k+1)→Fin m,
        ‖actualFrequencyProjection (k+2) (flatGridFrequency q) (flatGridFrequency_measurable hm q) f‖^2:=by
  let m:=L/(k+1)+1
  have hm:0<m:=Nat.succ_pos _
  have hDeg:(k+1)*(m-1)≤L:=by
    unfold m
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have hLM:L<(k+1)*m:=by
    unfold m
    have H:=Nat.mod_add_div L (k+1)
    have H':L%(k+1)<k+1:=Nat.mod_lt _ (by omega)
    rw [Nat.mul_add,mul_one]
    omega
  have hLr:(L:ℝ)<((k:ℝ)+1)*(m:ℝ):=by exact_mod_cast hLM
  have hLpow:((L:ℝ)/((k:ℝ)+1))^k≤(m:ℝ)^k:=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) _
  obtain ⟨hD,hComp,f,hf,H⟩:=actual_flat_grid_projection_sharp k m hm
  exact ⟨m,hm,hD.trans hDeg,flatGridCell_injective hm,flatGrid_exact_components hm,f,hf,
    (mul_le_mul_of_nonneg_right hLpow (sq_nonneg _)).trans H⟩

end
end R604
