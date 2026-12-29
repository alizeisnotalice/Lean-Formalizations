module
public import R532.ActualCFJLZSelectionMass
public import Mathlib.Algebra.Order.Interval.Finset.Basic

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

theorem selectedClass_subset (p:SelectionParameters)(μ:Measure Plane)(E:Set Plane)(o:Plane)(i:ℕ):
    physicalSelectedClass p μ E o i⊆E:=inter_subset_left

theorem selectedClass_box_mass (p:SelectionParameters)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(o:Plane)(i:ℕ){a:ℕ}(ha:a ≤ p.N)(g:GridIndex):
    μ.real (physicalSelectedClass p μ E o i∩gridSquare o (p.width a) g) ≤
      μ.real E*((p.L:ℝ)*p.scale (selectionLevel p.N i))^p.ζ*
        (p.scale a)^(-(p.dim (selectionJ p.N i))) := by
  by_cases h:(physicalSelectedClass p μ E o i∩gridSquare o (p.width a) g).Nonempty
  · obtain ⟨z,hz⟩:=h
    have H:=selectedClass_tree_growth p μ E o i hz.1 ha
    change gridCellMass μ E o (p.width a) z ≤ _ at H
    unfold gridCellMass at H
    rw [gridSquareAt_eq_of_mem o (p.width_pos a) hz.2] at H
    exact (measureReal_mono (Set.inter_subset_inter_left _ (selectedClass_subset p μ E o i))).trans H
  · have he:physicalSelectedClass p μ E o i∩gridSquare o (p.width a) g=∅:=Set.not_nonempty_iff_eq_empty.mp h
    rw [he,measureReal_empty]
    positivity [measureReal_nonneg (μ:=μ) (s:=E),p.scale_pos a,p.L_pos,p.scale_pos (selectionLevel p.N i)]

/-- Literal original (2.9), with an explicit fixed L-dependent constant.
Every translated square at every continuous admissible side is covered
by at most four actual half-open cells. -/
theorem selectedClass_square_growth (p:SelectionParameters)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(o:Plane)(i:ℕ)(hNonempty:(physicalSelectedClass p μ E o i).Nonempty)
    (c:Plane){l:ℝ}(hl:p.K ≤ l)(hl':l ≤ p.K^2):
    μ.real (physicalSelectedClass p μ E o i∩closedSquare c l) ≤
      4*(p.L:ℝ)^(p.ζ+p.dim (selectionJ p.N i))*μ.real E*
      (p.scale (selectionLevel p.N i))^p.ζ*(l/p.K^2)^(p.dim (selectionJ p.N i)) := by
  obtain ⟨a,ha,hw1,hw2⟩:=p.exists_comparable_width hl hl'
  let F:=physicalSelectedClass p μ E o i
  let j:=selectionJ p.N i
  let n:=selectionLevel p.N i
  let A:=p.scale a
  let H:=p.scale n
  let C:=μ.real E*((p.L:ℝ)*H)^p.ζ*A^(-(p.dim j))
  have hC:0 ≤ C:=by unfold C; positivity [p.scale_pos a,p.scale_pos n,p.L_pos,measureReal_nonneg (μ:=μ) (s:=E)]
  let S:=squareGridCover o (p.width a) c
  have hsub:F∩closedSquare c l⊆⋃g∈S,F∩gridSquare o (p.width a) g:=by
    intro z hz
    have hcover:=closedSquare_grid_cover o (p.width_pos a) hw1 c hz.2
    obtain ⟨g,hg,hz'⟩:=Set.mem_iUnion₂.mp hcover
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hz.1,hz'⟩
  have hBound:μ.real (F∩closedSquare c l) ≤ 4*C := by
    calc
      _≤μ.real (⋃g∈S,F∩gridSquare o (p.width a) g):=measureReal_mono hsub (measure_ne_top _ _)
      _≤∑g∈S,μ.real (F∩gridSquare o (p.width a) g):=measureReal_biUnion_finset_le _ _
      _≤∑g∈S,C:=Finset.sum_le_sum (fun g _=>selectedClass_box_mass p μ E o i ha g)
      _=(S.card:ℝ)*C:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast squareGridCover_card o (p.width a) c) hC
  have hW:A⁻¹=p.width a/p.K^2:=by
    unfold A SelectionParameters.width
    field_simp [(p.scale_pos a).ne',p.K_pos.ne']
  have hInv:A⁻¹≤(p.L:ℝ)*(l/p.K^2):=by
    rw [hW,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hw2 (sq_nonneg _)
  have hp:A^(-(p.dim j))≤((p.L:ℝ)*(l/p.K^2))^(p.dim j):=by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (inv_nonneg.mpr (p.scale_pos a).le) hInv (p.dim_nonneg j)
  have hP:0 ≤ μ.real E*((p.L:ℝ)*H)^p.ζ:=by positivity [measureReal_nonneg (μ:=μ) (s:=E),p.L_pos,p.scale_pos n]
  change μ.real (F∩closedSquare c l) ≤
    4*(p.L:ℝ)^(p.ζ+p.dim j)*μ.real E*H^p.ζ*(l/p.K^2)^(p.dim j)
  apply hBound.trans
  unfold C
  calc
    _≤4*(μ.real E*((p.L:ℝ)*H)^p.ζ*((p.L:ℝ)*(l/p.K^2))^(p.dim j)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hP) (by norm_num)
    _=_:=by
      rw [Real.mul_rpow p.L_pos.le (p.scale_pos n).le,
        Real.mul_rpow p.L_pos.le (div_nonneg (p.K_pos.le.trans hl) (sq_nonneg _)),
        Real.rpow_add p.L_pos]
      ring

/-- Finite exact occupied cells, no positive-measure surrogate for
"meets E". Empty intersections are the only omitted cells. -/
def occupiedGridKeys (F:Set Plane)(o:Plane)(w:ℝ)(A:ℕ):Finset GridIndex :=
  ((Finset.Icc (0:ℤ) ((A:ℤ)-1)) ×ˢ (Finset.Icc (0:ℤ) ((A:ℤ)-1))).filter
    (fun g=>(F∩gridSquare o w g).Nonempty)

theorem occupiedGridKeys_mem_iff {F:Set Plane}{o:Plane}{s:ℝ}(hs:0<s){A:ℕ}(hA:0<A)
    (hF:F⊆halfOpenSquare o s)(g:GridIndex):
    g∈occupiedGridKeys F o (s/A) A ↔ (F∩gridSquare o (s/A) g).Nonempty := by
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨z,hz⟩:=h
    have hB:=gridKey_inside_square o hs hA (hF hz.1)
    have hw:0<s/(A:ℝ):=div_pos hs (by exact_mod_cast hA)
    rw [(gridKey_eq_iff o hw z g).mpr hz.2] at hB
    apply Finset.mem_filter.mpr
    refine ⟨?_,⟨z,hz⟩⟩
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨⟨hB.1,by omega⟩,⟨hB.2.2.1,by omega⟩⟩

/-- The actual measure of all occupied cells is counted once because
their half-open geometric carriers are pairwise disjoint. -/
theorem selectedClass_occupied_count (p:SelectionParameters)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(o:Plane)(hE:MeasurableSet E)(hMass:0<μ.real E)
    (hSub:E⊆halfOpenSquare o (p.K^2))(i:ℕ)
    (hj:selectionJ p.N i<p.m):
    let n:=selectionLevel p.N i
    let H:=p.scale n
    let S:=occupiedGridKeys (physicalSelectedClass p μ E o i) o (p.width n) (p.scaleNat n)
    ((S.card:ℕ):ℝ) ≤ H^(p.dim (selectionJ p.N i)+p.step) := by
  dsimp
  let F:=physicalSelectedClass p μ E o i
  let j:=selectionJ p.N i
  let n:=selectionLevel p.N i
  let H:=p.scale n
  let S:=occupiedGridKeys F o (p.width n) (p.scaleNat n)
  have hH:0<H:=p.scale_pos n
  let B:=μ.real E*H^(-(p.dim j+p.step))
  have hB:0<B:=mul_pos hMass (Real.rpow_pos_of_pos hH _)
  have hLower:∀g∈S,B ≤ μ.real (E∩gridSquare o (p.width n) g):=by
    intro g hg
    have hF: (F∩gridSquare o (p.width n) g).Nonempty:=(Finset.mem_filter.mp hg).2
    obtain ⟨z,hz⟩:=hF
    rcases selectedClass_pair_data p μ E o i hz.1 with HH|HH
    · have h := HH.2.2
      rw [p.dim_succ] at h
      unfold gridCellMass at h
      rw [gridSquareAt_eq_of_mem o (p.width_pos n) hz.2] at h
      exact h
    · omega
  have hdisj:(↑S:Set GridIndex).PairwiseDisjoint (fun g=>E∩gridSquare o (p.width n) g):=by
    intro a ha b hb hab
    exact (gridSquare_disjoint o (p.width_pos n) hab).mono inter_subset_right inter_subset_right
  have hSum:(∑g∈S,μ.real (E∩gridSquare o (p.width n) g)) ≤ μ.real E:=by
    rw [←measureReal_biUnion_finset hdisj (fun g _=>hE.inter (gridSquare_measurable _ _ _))]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro z hz
    obtain ⟨g,hg,hz⟩:=Set.mem_iUnion₂.mp hz
    exact hz.1
  have hCount:(S.card:ℝ)*B ≤ μ.real E:=by
    calc
      _=∑g∈S,B:=by simp
      _≤∑g∈S,μ.real (E∩gridSquare o (p.width n) g):=Finset.sum_le_sum hLower
      _≤_:=hSum
  have hScale:0<H^(p.dim j+p.step):=Real.rpow_pos_of_pos hH _
  unfold B at hCount
  rw [Real.rpow_neg hH.le,←div_eq_mul_inv,←mul_div_assoc,div_le_iff₀ hScale] at hCount
  change (S.card:ℝ) ≤ H^(p.dim j+p.step)
  exact le_of_mul_le_mul_right (by simpa [mul_comm] using hCount) hMass

end R532.CFJLZSelection
