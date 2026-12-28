module
public import R533.ActualMissingNoEquality
public import R533.ActualAccumulationClassification

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

theorem halfCircularDistance_grid_finite {l:ℕ}(hl:0<l)(p:ℤ):
    ∃r:Fin (l+1),halfCircularDistance ((π/l)*(p:ℝ))=(π/l)*((r:ℕ):ℝ):=by
  obtain ⟨r,hr,hR⟩:=circular_half_integer_phase hl p
  exact ⟨⟨r,by omega⟩,hR⟩

/-- For fixed even l, the *actual* gap from c is uniformly positive in
the missing-coordinate problem.  Only finitely many half-circular phases
and positive integer g<l occur; no rounding of the real cosine is used. -/

theorem actual_missing_uniform_gap {l:ℕ}(hl:4≤l)(hEven:Even l):
    ∃γ:ℝ,0<γ∧∀g:ℕ,0<g→g<l→∀p:ℤ,
      γ≤|missingAStar (g:ℝ) ((π/l)*(p:ℝ))-cos (π/l)|:=by
  let c:=cos (π/l)
  let S:Set ℝ:=Set.range fun q:Fin (l+1)×Fin (l+1)=>
    (cos (π/(q.1:ℕ))+cos ((π-2*(π/l)*((q.2:ℕ):ℝ))/(q.1:ℕ)))/2
  have hS:S.Finite:=Set.finite_range _
  obtain ⟨δ,hδ,hGap⟩:=finite_real_gap (hS.subset (Set.sdiff_subset : S\{c}⊆S))
    (show c∉S\{c} by simp)
  have hc:0<c:=by
    dsimp[c]
    have hθ:0<π/(l:ℝ):=by positivity
    have hθ':π/(l:ℝ)<π/2:=div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2<l by omega))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],hθ'⟩
  refine ⟨min c δ,lt_min hc hδ,fun g hg hgl p=>?_⟩
  by_cases hg1:g=1
  · subst g
    rw[Nat.cast_one,missingAStar_g_one]
    have hneg:-|cos (π/l*(p:ℝ))|-c≤0:=by linarith[abs_nonneg (cos (π/l*(p:ℝ)))]
    change min c δ≤|-|cos (π/l*(p:ℝ))|-c|
    rw[abs_of_nonpos hneg]
    exact (min_le_left _ _).trans (by linarith[abs_nonneg (cos (π/l*(p:ℝ)))])
  · have hne:=missing_AStar_ne_c hl hEven hg hgl p
    have hmem:missingAStar (g:ℝ) ((π/l)*(p:ℝ))∈S:=by
      obtain ⟨r,hR⟩:=halfCircularDistance_grid_finite (show 0<l by omega) p
      rw[actual_missingAStar_formula _ _ (by exact_mod_cast (show 2≤g by omega)),hR]
      refine ⟨(⟨g,by omega⟩,r),?_⟩
      change (cos (π/(g:ℝ))+cos ((π-2*(π/l)*((r:ℕ):ℝ))/(g:ℝ)))/2=
        (cos (π/(g:ℝ))+cos ((π-2*((π/l)*((r:ℕ):ℝ)))/(g:ℝ)))/2
      congr 1
      congr 1
      congr 1
      ring
    exact (min_le_right _ _).trans (hGap _ ⟨hmem,hne⟩)

theorem missingAlpha_integer {m:ℕ}(k b:Fin m→ℤ):
    ∃p:ℤ,relationDot b (fun i=>angleSign (k i)*(π/relationLength k))=
      (π/relationLength k)*(p:ℝ):=by
  let q:Fin m→ℤ:=fun i=>if k i=0 then 0 else if 0<k i then 1 else -1
  refine ⟨∑i,b i*q i,?_⟩
  unfold relationDot
  push_cast
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hq:(q i:ℝ)=angleSign (k i):=by
    unfold q angleSign
    split_ifs <;> simp
  rw[hq];ring

end
end R533.Actual
