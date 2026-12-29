module
public import R532.ActualCFJLZSelectionParameters

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

def selectionTest (p:SelectionParameters) (μ:Measure Plane) (E:Set Plane) (o:Plane)
    (j n:ℕ)(z:Plane):Prop :=
  p.K^(p.b j) ≤ p.scale n ∧
    μ.real E*(p.scale n)^(-(p.dim (j+1))) ≤ gridCellMass μ E o (p.width n) z

theorem selectionTest_measurable (p:SelectionParameters) (μ:Measure Plane)(E:Set Plane)(o:Plane)
    (j n:ℕ):MeasurableSet {z|selectionTest p μ E o j n z} := by
  by_cases H:p.K^(p.b j) ≤ p.scale n
  · simpa [selectionTest,H] using (measurableSet_le measurable_const (gridCellMass_measurable μ E o (p.width_pos n)) :
      MeasurableSet {z|μ.real E*(p.scale n)^(-(p.dim (j+1))) ≤ gridCellMass μ E o (p.width n) z})
  · simp [selectionTest,H]

def physicalSelectedClass (p:SelectionParameters) (μ:Measure Plane)(E:Set Plane)(o:Plane)(i:ℕ):Set Plane :=
  selectedClass E p.m p.N (selectionTest p μ E o) i

theorem physicalSelectedClass_exists (p:SelectionParameters) (μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(o:Plane)(hE:MeasurableSet E)(hM:0<μ.real E):
    ∃i ≤ selectionDefault p.m p.N,
      MeasurableSet (physicalSelectedClass p μ E o i) ∧ physicalSelectedClass p μ E o i⊆E ∧
      μ.real E/((p.m+1:ℕ)*(p.N+1):ℕ) ≤ μ.real (physicalSelectedClass p μ E o i) ∧
      0<μ.real (physicalSelectedClass p μ E o i) :=
  lexSelection_largest_class μ E hE hM p.m p.N (selectionTest p μ E o) (selectionTest_measurable p μ E o)

theorem selectedClass_pair_data (p:SelectionParameters)(μ:Measure Plane)(E:Set Plane)(o:Plane)
    (i:ℕ){z:Plane}(hz:z∈physicalSelectedClass p μ E o i):
    let j:=selectionJ p.N i
    let n:=selectionLevel p.N i
    (j<p.m ∧ selectionTest p μ E o j n z) ∨ (j=p.m ∧ n=p.N) := by
  have H:lexSelection p.m p.N (selectionTest p μ E o) z=i:=hz.2
  simpa only [H] using lexSelection_pair p.m p.N (selectionTest p μ E o) z

theorem selectedClass_level_bounds (p:SelectionParameters)(μ:Measure Plane)(E:Set Plane)(o:Plane)
    (i:ℕ){z:Plane}(hz:z∈physicalSelectedClass p μ E o i):
    let j:=selectionJ p.N i
    let n:=selectionLevel p.N i
    j ≤ p.m ∧ n ≤ p.N ∧ p.K^(p.b j) ≤ (p.L:ℝ)*p.scale n ∧
      p.K^(p.b 0)/(p.L:ℝ) ≤ p.scale n ∧ p.scale n ≤ p.K := by
  dsimp
  let j:=selectionJ p.N i
  let n:=selectionLevel p.N i
  have hn:n ≤ p.N:=selectionLevel_le _ _
  rcases selectedClass_pair_data p μ E o i hz with h|h
  · have hj:j≤p.m:=h.1.le
    have hK:p.K^(p.b j) ≤ p.scale n:=h.2.1
    have hL:(1:ℝ) ≤ p.L:=p.L_one_le
    have hLH:p.K^(p.b j) ≤ (p.L:ℝ)*p.scale n:=hK.trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hL (p.scale_pos n).le])
    have hB:p.K^(p.b 0) ≤ p.K^(p.b j):=
      Real.rpow_le_rpow_of_exponent_le (by linarith [p.K_large]) (p.b_mono (Nat.zero_le j))
    refine ⟨hj,hn,hLH,?_,p.scale_le_K hn⟩
    rw [div_le_iff₀ p.L_pos,mul_comm]
    exact hB.trans hLH
  · have hj:j=p.m:=h.1
    have hn':n=p.N:=h.2
    have hK:p.K^(p.b j) ≤ (p.L:ℝ)*p.scale n:=by
      rw [hj,p.b_top,Real.rpow_one,hn',mul_comm,←p.scale_next]
      exact p.top_next.le
    have hB:p.K^(p.b 0) ≤ p.K^(p.b j):=
      Real.rpow_le_rpow_of_exponent_le (by linarith [p.K_large]) (p.b_mono (Nat.zero_le j))
    refine ⟨hj.le,hn,hK,?_,p.scale_le_K hn⟩
    rw [div_le_iff₀ p.L_pos,mul_comm]
    exact hB.trans hK

/-- Early levels, before the previous lexicographic threshold, obey
the actual small-power loss in (2.9). -/
theorem selection_early_power (p:SelectionParameters){j:ℕ}(hj:0<j)(hjm:j ≤ p.m)
    {A H:ℝ}(hA:0<A)(hH:p.K^(p.b j) ≤ (p.L:ℝ)*H)
    (he:A < p.K^(p.b (j-1))):
    A^(p.dim j) ≤ ((p.L:ℝ)*H)^p.ζ := by
  have hd:=p.dim_nonneg j
  have hc:p.b (j-1)*p.dim j ≤ p.b j*p.ζ := by
    rw [p.b_prev hj hjm]
    calc
      _=(p.b j*p.ζ)*(p.dim j/10):=by ring
      _≤(p.b j*p.ζ)*1:=mul_le_mul_of_nonneg_left
        (by linarith [p.dim_le hjm]) (mul_nonneg (p.b_pos j).le p.ζ_pos.le)
      _=_:=mul_one _
  calc
    _ ≤ (p.K^(p.b (j-1)))^(p.dim j):=Real.rpow_le_rpow hA.le he.le hd
    _=p.K^(p.b (j-1)*p.dim j):=(Real.rpow_mul p.K_pos.le _ _).symm
    _≤p.K^(p.b j*p.ζ):=Real.rpow_le_rpow_of_exponent_le (by linarith [p.K_large]) hc
    _=(p.K^(p.b j))^p.ζ:=Real.rpow_mul p.K_pos.le _ _
    _≤_:=Real.rpow_le_rpow (Real.rpow_nonneg p.K_pos.le _) hH p.ζ_pos.le

/-- Every actual selected point satisfies the tree-scale growth bound,
including the d=0 branch and the previous-j exclusion branch of 2.4. -/
theorem selectedClass_tree_growth (p:SelectionParameters)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(o:Plane)(i:ℕ){z:Plane}(hz:z∈physicalSelectedClass p μ E o i)
    {a:ℕ}(ha:a ≤ p.N):
    let j:=selectionJ p.N i
    let n:=selectionLevel p.N i
    gridCellMass μ E o (p.width a) z ≤
      μ.real E*((p.L:ℝ)*p.scale n)^p.ζ*(p.scale a)^(-(p.dim j)) := by
  dsimp
  let j:=selectionJ p.N i
  let n:=selectionLevel p.N i
  let A:=p.scale a
  let H:=p.scale n
  let C:=((p.L:ℝ)*H)^p.ζ
  let M:=μ.real E
  have hA:0<A:=p.scale_pos a
  have hB:1 ≤ (p.L:ℝ)*H:=by
    have hL:=p.L_one_le
    have hH:=p.scale_one_le n
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hH),hL,hH]
  have hC:1 ≤ C:=Real.one_le_rpow hB p.ζ_pos.le
  have hM:0 ≤ M:=measureReal_nonneg
  have hMass:gridCellMass μ E o (p.width a) z ≤ M:=measureReal_mono inter_subset_left
  have hD:=selectedClass_level_bounds p μ E o i hz
  have hjm:j ≤ p.m:=hD.1
  have hH:p.K^(p.b j) ≤ (p.L:ℝ)*H:=hD.2.2.1
  change gridCellMass μ E o (p.width a) z ≤ M*C*A^(-(p.dim j))
  by_cases hj:j=0
  · have hdim:p.dim j=0:=by rw [hj];simp [SelectionParameters.dim]
    rw [hdim,neg_zero,Real.rpow_zero,mul_one]
    exact hMass.trans (by nlinarith only [mul_le_mul_of_nonneg_left hC hM])
  · by_cases hEarly:p.K^(p.b (j-1)) ≤ A
    · have hF:lexSelection p.m p.N (selectionTest p μ E o) z=i:=hz.2
      have hprev:j-1<selectionJ p.N (lexSelection p.m p.N (selectionTest p μ E o) z):=by rw [hF];change j-1<j;omega
      have hnot:=lexSelection_lower_excluded p.m p.N (selectionTest p μ E o) z (j-1) a hprev ha
      have hdim:p.dim (j-1+1)=p.dim j:=by congr 1;omega
      have hE':gridCellMass μ E o (p.width a) z<M*A^(-(p.dim j)):=by
        by_contra! HH
        apply hnot
        exact ⟨hEarly,by rw [hdim]; exact HH⟩
      apply hE'.le.trans
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hC hM])
        (Real.rpow_nonneg hA.le _)
    · have hEarly':A<p.K^(p.b (j-1)):=lt_of_not_ge hEarly
      have hh:A^(p.dim j) ≤ C:=selection_early_power p (by omega) hjm hA hH hEarly'
      rw [Real.rpow_neg hA.le,←div_eq_mul_inv]
      apply hMass.trans
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hA _)]
      exact mul_le_mul_of_nonneg_left hh hM

end R532.CFJLZSelection
