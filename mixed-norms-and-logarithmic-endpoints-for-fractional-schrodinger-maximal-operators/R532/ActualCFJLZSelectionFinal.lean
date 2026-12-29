module
public import R532.ActualCFJLZSelectionGrowth

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

theorem SelectionParameters.dim_lt_top (p:SelectionParameters) {j:ℕ}(hj:j<p.m):
    p.dim j<3/2 := by
  rw [←p.dim_top]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) p.step_pos

theorem SelectionParameters.log_mass_factor (p:SelectionParameters):
    ((p.m+1:ℕ)*(p.N+1):ℕ) ≤
      (p.m+1:ℝ)*(Real.log (2*p.K)/Real.log 2) := by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hL:Real.log 2 ≤ Real.log p.L:=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.L_large)
  have hK:0 ≤ Real.log p.K:=Real.log_nonneg (by linarith [p.K_large])
  have hN:(p.N:ℝ) ≤ Real.log p.K / Real.log 2 :=
    p.levelCount_log.trans (div_le_div_of_nonneg_left hK hlog hL)
  rw [Real.log_mul (by norm_num) p.K_pos.ne']
  have h: (p.N:ℝ)+1 ≤ (Real.log 2 + Real.log p.K)/Real.log 2 := by
    rw [add_div,div_self hlog.ne']
    linarith
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Literal CFJLZ Lemma 2.4 (all admissible continuous square sides,
the actual occupied half-open grid and the d=3/2 default level).
The fixed constants are explicit rather than encoded as \\lesssim. -/
theorem actual_CFJLZ_lemma24 (p:SelectionParameters)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E0:Set Plane)(o:Plane)(hE0:MeasurableSet E0)
    (hSub:E0⊆halfOpenSquare o (p.K^2))(hM:0<μ.real E0):
    ∃ (j n:ℕ) (E:Set Plane),
      j ≤ p.m ∧ n ≤ p.N ∧ MeasurableSet E ∧ E⊆E0 ∧
      μ.real E0 / ((p.m+1:ℝ)*(Real.log (2*p.K)/Real.log 2)) ≤ μ.real E ∧
      0<μ.real E ∧
      p.K^(p.b 0)/(p.L:ℝ) ≤ p.scale n ∧ p.scale n ≤ p.K ∧
      (∀ (c:Plane)(l:ℝ),p.K ≤ l→l ≤ p.K^2→
        μ.real (E∩closedSquare c l) ≤
          4*(p.L:ℝ)^(p.ζ+p.dim j)*μ.real E0*(p.scale n)^p.ζ*(l/p.K^2)^(p.dim j)) ∧
      (∀g:GridIndex,g∈occupiedGridKeys E o (p.width n) (p.scaleNat n) ↔
        (E∩gridSquare o (p.width n) g).Nonempty) ∧
      (p.dim j<3/2→(↑(occupiedGridKeys E o (p.width n) (p.scaleNat n)).card:ℝ) ≤
        (p.scale n)^(p.dim j+p.step)) ∧
      (p.dim j=3/2→n=p.N) := by
  obtain ⟨i,hi,hF,hsub,hMass,hPos⟩:=physicalSelectedClass_exists p μ E0 o hE0 hM
  let F:=physicalSelectedClass p μ E0 o i
  let j:=selectionJ p.N i
  let n:=selectionLevel p.N i
  have hNe:F.Nonempty:=by
    by_contra! h
    change 0<μ.real F at hPos
    rw [h,measureReal_empty] at hPos
    exact (lt_irrefl _ hPos)
  obtain ⟨z,hz⟩:=hNe
  have hD:=selectedClass_level_bounds p μ E0 o i hz
  have hden:0<(((p.m+1:ℕ)*(p.N+1):ℕ):ℝ):=by positivity
  refine ⟨j,n,F,hD.1,hD.2.1,hF,hsub,?_,hPos,hD.2.2.2.1,hD.2.2.2.2,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left hM.le hden p.log_mass_factor).trans hMass
  · intro c l hl hl'
    exact selectedClass_square_growth p μ E0 o i ⟨z,hz⟩ c hl hl'
  · intro g
    have hW:p.width n=p.K^2/(p.scaleNat n:ℝ):=by rw [p.scale_cast];rfl
    rw [hW]
    exact occupiedGridKeys_mem_iff (sq_pos_of_pos p.K_pos) (p.scaleNat_pos n) (hsub.trans hSub) g
  · intro hd
    have hj:j<p.m:=by
      by_contra! hh
      have he:j=p.m:=le_antisymm hD.1 hh
      rw [he,p.dim_top] at hd
      exact (lt_irrefl _ hd)
    exact selectedClass_occupied_count p μ E0 o hE0 hM hSub i hj
  · intro hd
    rcases selectedClass_pair_data p μ E0 o i hz with h|h
    · exact ((p.dim_lt_top h.1).ne hd).elim
    · exact h.2

theorem actual_CFJLZ_lemma24_local (p:SelectionParameters)(μ:Measure Plane)
    (E0:Set Plane)(o:Plane)(hE0:MeasurableSet E0)
    (hSub:E0⊆halfOpenSquare o (p.K^2))(hM:0<μ.real E0)(hfin:μ E0≠∞):
    ∃ (j n:ℕ) (E:Set Plane),
      j ≤ p.m ∧ n ≤ p.N ∧ MeasurableSet E ∧ E⊆E0 ∧
      μ.real E0 / ((p.m+1:ℝ)*(Real.log (2*p.K)/Real.log 2)) ≤ μ.real E ∧
      0<μ.real E ∧
      p.K^(p.b 0)/(p.L:ℝ) ≤ p.scale n ∧ p.scale n ≤ p.K ∧
      (∀ (c:Plane)(l:ℝ),p.K ≤ l→l ≤ p.K^2→
        μ.real (E∩closedSquare c l) ≤
          4*(p.L:ℝ)^(p.ζ+p.dim j)*μ.real E0*(p.scale n)^p.ζ*(l/p.K^2)^(p.dim j)) ∧
      (∀g:GridIndex,g∈occupiedGridKeys E o (p.width n) (p.scaleNat n) ↔
        (E∩gridSquare o (p.width n) g).Nonempty) ∧
      (p.dim j<3/2→(↑(occupiedGridKeys E o (p.width n) (p.scaleNat n)).card:ℝ) ≤
        (p.scale n)^(p.dim j+p.step)) ∧
      (p.dim j=3/2→n=p.N) := by
  let ν:=μ.restrict E0
  haveI:IsFiniteMeasure ν:=⟨by simpa [ν,Measure.restrict_apply_univ,lt_top_iff_ne_top] using hfin⟩
  have hSame (A:Set Plane)(hA:MeasurableSet A)(ha:A⊆E0):ν.real A=μ.real A:=by
    unfold ν Measure.real
    rw [Measure.restrict_apply hA,inter_eq_self_of_subset_left ha]
  have hE:=hSame E0 hE0 subset_rfl
  obtain ⟨j,n,E,hj,hn,hm,hsub,hMass,hpos,hlo,hhi,hgrowth,hkeys,hcnt,htop⟩:=
    actual_CFJLZ_lemma24 p ν E0 o hE0 hSub (by rw [hE];exact hM)
  have he:=hSame E hm hsub
  rw [hE,he] at hMass
  rw [he] at hpos
  refine ⟨j,n,E,hj,hn,hm,hsub,hMass,hpos,hlo,hhi,?_,hkeys,hcnt,htop⟩
  intro c l hl hl'
  have H:=hgrowth c l hl hl'
  rw [hE,hSame _ (hm.inter (closedSquare_measurable _ _)) (inter_subset_left.trans hsub)] at H
  exact H

end R532.CFJLZSelection
