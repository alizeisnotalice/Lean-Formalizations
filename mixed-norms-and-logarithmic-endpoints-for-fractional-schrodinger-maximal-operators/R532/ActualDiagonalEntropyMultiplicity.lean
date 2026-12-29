module
public import R532.ActualDiagonalEntropyScale
@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

theorem diagonalSpatialDepth_multiplicity (α:ℝ)(hα1:α<1):
    ∃B:ℕ,0<B∧∀N m:ℕ,((Finset.range N).filter (fun j=>diagonalSpatialDepth α j=m)).card≤B:=by
  obtain ⟨B,hB⟩:=exists_nat_gt (1/(1-α))
  have hBpos:0<B:=by
    have H:0<1/(1-α):=by positivity
    exact_mod_cast H.trans hB
  refine ⟨B,hBpos,?_⟩
  intro N m
  let S:Finset ℕ:=(Finset.range N).filter (fun j=>diagonalSpatialDepth α j=m)
  by_cases hS:S.Nonempty
  · let a:=S.min' hS
    have ha:a∈S:=S.min'_mem hS
    have hA:diagonalSpatialDepth α a=m:=(Finset.mem_filter.mp ha).2
    apply (Finset.card_le_card_of_injOn (fun j:ℕ=>j-a) (t:=Finset.range B) ?_ ?_).trans_eq (Finset.card_range B)
    · intro j hj
      have hJ:diagonalSpatialDepth α j=m:=(Finset.mem_filter.mp hj).2
      have haj : a ≤ j := S.min'_le _ hj
      have H:=diagonalSpatialDepth_near α hα1 j a (hJ.trans hA.symm)
      rw[abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast haj))] at H
      apply Finset.mem_range.mpr
      change j-a<B
      exact_mod_cast (show ((j-a:ℕ):ℝ)<(B:ℝ) from by rw[Nat.cast_sub haj];exact H.trans hB)
    · intro i hi j hj h
      have hai : a ≤ i := S.min'_le _ hi
      have haj : a ≤ j := S.min'_le _ hj
      dsimp at h
      omega
  · change S.card≤B
    simp[Finset.not_nonempty_iff_eq_empty.mp hS]

theorem diagonalSpatialDepth_sum (α:ℝ)(hα:0≤α)(hα1:α<1):
    ∃B:ℕ,0<B∧∀N:ℕ,∀F:ℕ→ℝ,(∀m,0≤F m)→
      (∑j∈Finset.range N,F (diagonalSpatialDepth α j))≤(B:ℝ)*(∑m∈Finset.range N,F m):=by
  obtain ⟨B,hB,hM⟩:=diagonalSpatialDepth_multiplicity α hα1
  refine ⟨B,hB,?_⟩
  intro N F hF
  have H:=Finset.sum_fiberwise_of_maps_to (s:=Finset.range N) (t:=Finset.range N)
    (g:=diagonalSpatialDepth α)
    (fun j hj=>Finset.mem_range.mpr ((diagonalSpatialDepth_le α hα hα1.le j).trans_lt (Finset.mem_range.mp hj)))
    (fun j=>F (diagonalSpatialDepth α j))
  rw[←H,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have he:(∑j∈(Finset.range N).filter (fun j=>diagonalSpatialDepth α j=m),F (diagonalSpatialDepth α j))=
      (((Finset.range N).filter (fun j=>diagonalSpatialDepth α j=m)).card:ℝ)*F m:=by
    have hE:∀j∈(Finset.range N).filter (fun j=>diagonalSpatialDepth α j=m),F (diagonalSpatialDepth α j)=F m:=
      fun j hj=>congrArg F ((Finset.mem_filter.mp hj).2)
    rw[Finset.sum_congr rfl hE,Finset.sum_const,nsmul_eq_mul]
  rw[he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM N m) (hF m)

theorem diagonalTimeEntropy_scaled (ν:Measure ℝ)[IsFiniteMeasure ν](K:ℕ)
    (T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1)(α:ℝ)(hα:0≤α)(hα1:α<1):
    ∃B:ℕ,0<B∧∀N d:ℕ,
      (∑j∈Finset.range N,diagonalDyadicException ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d)
        (diagonalSpatialDepth α j) (3*d))≤
        (B:ℝ)*((((3*d:ℕ):ℝ)*(ν.real univ*((d+2:ℝ)*Real.log 2)))/diagonalEntropyC):=by
  obtain ⟨B,hB,hSum⟩:=diagonalSpatialDepth_sum α hα hα1
  refine ⟨B,hB,?_⟩
  intro N d
  exact (hSum N (fun m=>diagonalDyadicException ν K (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) m (3*d))
    (fun m=>Finset.sum_nonneg (fun _ _=>measureReal_nonneg))).trans
    (mul_le_mul_of_nonneg_left (diagonalTimeEntropy_all ν K T hT hTb N d) (by positivity))
end
end R532
