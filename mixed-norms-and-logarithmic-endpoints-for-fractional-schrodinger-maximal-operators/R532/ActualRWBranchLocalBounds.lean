module
public import R532.ActualRWBranchLocalNodes

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranchLocal_formula {S N c j d:ℕ}(hS:1 < S) (hcj:c ≤ j) (hjd:j ≤ d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q r:ℤ×ℤ}
    (hr:r∈(rwBranchLocalNodes S N P c d q).image (rwParent (S^(d-j)))):
    (((rwBranchLocalNodes S N P c d q).filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ)=
      (1/(S:ℝ))^(rwBranchActualProfile S N P j-rwBranchActualProfile S N P d):=by
  rw [rwBranchLocalNodes_fiber (by omega : 0 < S) hcj hjd hd hP hU hr]
  unfold rwBranchActualProfile
  rw [rwBranchInterp_integer _ (hjd.trans hd),rwBranchInterp_integer _ hd,rwBranchValue_powRatio hS hP]

theorem rwBranchLocal_total_formula {S N c d:ℕ}(hS:1 < S) (hcd:c ≤ d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c):
    ((rwBranchLocalNodes S N P c d q).card:ℝ)=
      (1/(S:ℝ))^(rwBranchActualProfile S N P c-rwBranchActualProfile S N P d):=by
  rw [rwBranchLocalNodes_card (by omega : 0 < S) hcd hd hP hU hq]
  unfold rwBranchActualProfile
  rw [rwBranchInterp_integer _ (hcd.trans hd),rwBranchInterp_integer _ hd,rwBranchValue_powRatio hS hP]

theorem rwBranchLocal_exact_exponent {S N c d:ℕ}(hS:1 < S) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c):
    ((rwBranchLocalNodes S N P c d q).card:ℝ)=
      ((1/(S:ℝ))^(d-c):ℝ)^(-rwBranchSlope (rwBranchActualProfile S N P) c d):=by
  rw [rwBranchLocal_total_formula hS hcd.le hd hP hU hq,
    ←Real.rpow_natCast_mul (by positivity : 0 ≤ 1/(S:ℝ))]
  congr 1
  rw [Nat.cast_sub hcd.le]
  have hD:((d:ℝ)-c)≠0:=sub_ne_zero.mpr (by exact_mod_cast hcd.ne')
  unfold rwBranchSlope
  field_simp [hD]
  <;> ring

/-- Linear type: exact both-sided local density estimates on actual
occupied block-scale ancestors, and a global upper bound on all ancestors. -/
theorem rwBranchLocal_linear_aligned {S N c j d:ℕ}(hS:1 < S) (hcj:c ≤ j) (hjd:j ≤ d) (hd:d ≤ N)
    (hcd:c < d){P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c)
    {ε:ℝ}(hLin:rwBranchLinear (rwBranchActualProfile S N P) ε c d):
    let Δ:=1/(S:ℝ)
    let t:=rwBranchSlope (rwBranchActualProfile S N P) c d
    let L:=rwBranchLocalNodes S N P c d q
    (∀r∈L.image (rwParent (S^(d-j))),
      Δ^(ε*((d:ℝ)-c))*((Δ^(j-c):ℝ)^t)*(L.card:ℝ) ≤
      ((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ)) ∧
    ∀r:ℤ×ℤ,((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ) ≤
      Δ^(-ε*((d:ℝ)-c))*((Δ^(j-c):ℝ)^t)*(L.card:ℝ):=by
  intro Δ t L
  have hΔ:0 < Δ:=by dsimp[Δ];positivity
  have hΔ1:Δ ≤ 1:=by
    dsimp[Δ];apply (div_le_iff₀ (by positivity : (0:ℝ) < S)).2
    norm_num
    exact_mod_cast hS.le
  let f:=rwBranchActualProfile S N P
  have hJ:((j:ℝ)∈Icc (c:ℝ) d):=⟨by exact_mod_cast hcj,by exact_mod_cast hjd⟩
  have hLin':=abs_le.mp (hLin j hJ)
  change -(ε*((d:ℝ)-c)) ≤ f j-f c-t*((j:ℝ)-c) ∧ f j-f c-t*((j:ℝ)-c) ≤ ε*((d:ℝ)-c) at hLin'
  have hTotal:(L.card:ℝ)=Δ^(f c-f d):=rwBranchLocal_total_formula hS hcd.le hd hP hU hq
  have hPow:((Δ^(j-c):ℝ)^t)=Δ^(t*((j:ℝ)-c)):=by
    rw [←Real.rpow_natCast_mul hΔ.le,Nat.cast_sub hcj,mul_comm]
  have hLower:Δ^(ε*((d:ℝ)-c))*((Δ^(j-c):ℝ)^t)*(L.card:ℝ) ≤ Δ^(f j-f d):=by
    rw [hPow,hTotal,←Real.rpow_add hΔ,←Real.rpow_add hΔ]
    apply Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1
    change f j-f d ≤ ε*((d:ℝ)-c)+t*((j:ℝ)-c)+(f c-f d)
    linarith only [hLin'.2]
  have hUpper:Δ^(f j-f d) ≤ Δ^(-ε*((d:ℝ)-c))*((Δ^(j-c):ℝ)^t)*(L.card:ℝ):=by
    rw [hPow,hTotal,←Real.rpow_add hΔ,←Real.rpow_add hΔ]
    apply Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1
    linarith only [hLin'.1]
  constructor
  · intro r hr
    have H:(((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card):ℝ)=Δ^(f j-f d):=
      rwBranchLocal_formula hS hcj hjd hd hP hU hr
    rw [H];exact hLower
  · intro r
    by_cases hr:r∈L.image (rwParent (S^(d-j)))
    · rw [show ((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ)=Δ^(f j-f d) from
        rwBranchLocal_formula hS hcj hjd hd hP hU hr];exact hUpper
    · have H:L.filter (fun p=>rwParent (S^(d-j)) p=r)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hr (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
      rw [H,Finset.card_empty,Nat.cast_zero]
      positivity

/-- Tent type: literal semi-well-spaced maximum density bound at aligned
block scales, from the proved branching partition. -/
theorem rwBranchLocal_tent_aligned {S N c j d:ℕ}(hS:1 < S) (hcj:c ≤ j) (hjd:j ≤ d) (hd:d ≤ N)
    (hcd:c < d){P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c)
    {ε s u:ℝ}(hT:rwBranchTent (rwBranchActualProfile S N P) s u ε c d):
    let Δ:=1/(S:ℝ)
    let L:=rwBranchLocalNodes S N P c d q
    ∀r:ℤ×ℤ,((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ) ≤
      Δ^(-ε*((d:ℝ)-c))*max (((Δ^(j-c):ℝ)^u)*(L.card:ℝ)) (((Δ^(j-c):ℝ)/(Δ^(d-c):ℝ))^s):=by
  intro Δ L r
  have hΔ:0 < Δ:=by dsimp[Δ];positivity
  have hΔ1:Δ ≤ 1:=by
    dsimp[Δ];apply (div_le_iff₀ (by positivity : (0:ℝ) < S)).2
    norm_num
    exact_mod_cast hS.le
  let f:=rwBranchActualProfile S N P
  have hJ:((j:ℝ)∈Icc (c:ℝ) d):=⟨by exact_mod_cast hcj,by exact_mod_cast hjd⟩
  have hP1:=hT.2 j hJ
  change min (f c+u*((j:ℝ)-c)) (f d-s*((d:ℝ)-j))-ε*((d:ℝ)-c) ≤ f j at hP1
  have hTotal:(L.card:ℝ)=Δ^(f c-f d):=rwBranchLocal_total_formula hS hcd.le hd hP hU hq
  have hPow:((Δ^(j-c):ℝ)^u)=Δ^(u*((j:ℝ)-c)):=by
    rw [←Real.rpow_natCast_mul hΔ.le,Nat.cast_sub hcj,mul_comm]
  have hPow2:((Δ^(j-c):ℝ)/(Δ^(d-c):ℝ))^s=Δ^(-s*((d:ℝ)-j)):=by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub hΔ,←Real.rpow_mul hΔ.le,
      Nat.cast_sub hcj,Nat.cast_sub hcd.le]
    congr 1;ring
  by_cases hr:r∈L.image (rwParent (S^(d-j)))
  · rw [show ((L.filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ)=Δ^(f j-f d) from
      rwBranchLocal_formula hS hcj hjd hd hP hU hr]
    rcases min_cases (f c+u*((j:ℝ)-c)) (f d-s*((d:ℝ)-j)) with hh|hh
    · rw [hh.1] at hP1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hΔ.le _))
      rw [hPow,hTotal,←Real.rpow_add hΔ,←Real.rpow_add hΔ]
      exact Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith only [hP1])
    · rw [hh.1] at hP1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg hΔ.le _))
      rw [hPow2,←Real.rpow_add hΔ]
      exact Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith only [hP1])
  · have H:L.filter (fun p=>rwParent (S^(d-j)) p=r)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hr (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R532
