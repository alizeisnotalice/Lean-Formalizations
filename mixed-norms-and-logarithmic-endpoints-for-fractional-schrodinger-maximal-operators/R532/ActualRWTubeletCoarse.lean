module
public import R532.ActualRWTubeletCoordinates

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletLabel_reverse {δ w:ℝ}(hδ:0<δ)(hw:0<w){U:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1){p t:ℤ×ℤ}{L:ℝ}
    (hI:|rwCornerResidual w (rwTubeletLabel δ w U (rwParent U t) p) (rwTubeRemainder U t)| ≤L*w):
    |rwCornerResidual δ p t| ≤(L+2)*δ:=by
  let B:=rwParent U t
  let z:=rwTubeletAffine δ U B (rwCellCorner δ p)
  let u:=rwTubeletLabel δ w U B p
  let a:=rwTubeRemainder U t
  have hz:z∈rwCell w u:=rwFloorCell_member hw z
  have hA:=rwTubeRemainder_slope hw hU hUw t
  have hC:=rwCornerResidual_close hw hA hz
  have hE:z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))=rwCornerResidual δ p t/((U:ℝ)*δ):=
    rwTubeletAffine_residual hδ hU hUw p t
  have hP:0<(U:ℝ)*δ:=mul_pos (by exact_mod_cast hU) hδ
  have hR:|z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))| ≤(L+2)*w:=by
    have H:=abs_sub_abs_le_abs_sub (z.2-w*((a.1:ℝ)*z.1+(a.2:ℝ))) (rwCornerResidual w u a)
    linarith only [H,hC,hI]
  rw [hE,abs_div,abs_of_pos hP,div_le_iff₀ hP] at hR
  have he:(L+2)*w*((U:ℝ)*δ)=(L+2)*δ:=by
    calc
      _=(L+2)*δ*((U:ℝ)*w):=by ring
      _=_:=by rw [hUw,mul_one]
  exact hR.trans_eq he

theorem rwResidual_parent_thickening {δ R:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p t:ℤ×ℤ}
    (ht:|δ*t.1| ≤1)(hI:|rwCornerResidual δ p t|+2*((S:ℝ)*δ)≤R):
    rwComplexPoint '' (rwCell ((S:ℝ)*δ) (rwParent S p))⊆
      Metric.thickening R (rwPhysicalTube ((S:ℝ)*δ) (rwParent S t)):=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  let a:ℝ:=δ*t.1
  let b:ℝ:=δ*t.2
  let q:=rwCellCorner δ p
  rintro z ⟨q',hq',rfl⟩
  have hqC:q∈rwCell ρ (rwParent S p):=rwCell_parent hδ hS p (rwCell_lower_mem hδ p)
  obtain ⟨hX,hY⟩:=rwCell_coordinate_close hq' hqC
  have H:|a*(q'.1-q.1)| ≤ρ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa using hX.le)
  apply Metric.mem_thickening_iff.mpr
  refine ⟨rwComplexPoint (q'.1,a*q'.1+b),rwTube_parent hδ hS t ?_,?_⟩
  · exact ⟨(a,b),rwCell_lower_mem hδ t,rfl⟩
  · rw [rwTube_vertical_residual]
    have he:q'.2-(a*q'.1+b)=(q'.2-q.2)+rwCornerResidual δ p t-a*(q'.1-q.1):=by
      dsimp[q,a,b,rwCellCorner,rwCornerResidual];ring
    rw [he]
    have H₁:=abs_add_le (q'.2-q.2) (rwCornerResidual δ p t)
    have H₂:=abs_add_le (q'.2-q.2+rwCornerResidual δ p t) (-a*(q'.1-q.1))
    rw [neg_mul,abs_neg,←sub_eq_add_neg] at H₂
    change |q'.2-q.2| <ρ at hY
    change |q'.2-q.2+rwCornerResidual δ p t-a*(q'.1-q.1)| <R
    linarith only [H₁,H₂,hY,H,hI]

/-- A normalized low-frequency incidence between a true tubelet cell and
the normalized fine tube forces genuine physical four-thickening of
the original coarsened point and tube at scale Sδ. -/
theorem rwTubelet_low_parent_four {δ w:ℝ}(hδ:0<δ)(hw:0<w){U S:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(hS:4≤S){p t:ℤ×ℤ}(ht:|δ*t.1| ≤1)
    (hI:|rwCornerResidual w (rwTubeletLabel δ w U (rwParent U t) p) (rwTubeRemainder U t)| ≤((S:ℝ)+2)*w):
    rwFourIncidence ((S:ℝ)*δ) (rwParent S p) (rwParent S t):=by
  have hR:=rwTubeletLabel_reverse hδ hw hU hUw hI
  unfold rwFourIncidence
  apply Set.Subset.trans (rwResidual_parent_thickening hδ (show 0<S by omega) ht (R:=4*((S:ℝ)*δ)) ?_)
    (Metric.thickening_subset_cthickening _ _)
  have hSr:4≤(S:ℝ):=by exact_mod_cast hS
  nlinarith only [hR,mul_le_mul_of_nonneg_right hSr hδ.le]

/-- Every fine normalized residual cell with original fine points gives
the original physical six-neighborhood at the intermediate spatial scale. -/
theorem rwTubelet_fine_parent_six {δ w:ℝ}(hδ:0<δ)(hw:0<w){U W:ℕ}(hU:0<U)
    (hUw:(U:ℝ)*w=1)(hW:5≤W){p t:ℤ×ℤ}(ht:|δ*t.1| ≤1)
    (hI:|rwCornerResidual w (rwTubeletLabel δ w U (rwParent U t) p) (rwTubeRemainder U t)| ≤15*w):
    rwClosedSixIncidence ((W:ℝ)*δ) ((W:ℝ)*δ) (rwParent W p) (rwParent W t):=by
  have hR:=rwTubeletLabel_reverse hδ hw hU hUw hI
  unfold rwClosedSixIncidence
  apply Set.Subset.trans (rwResidual_parent_thickening hδ (show 0<W by omega) ht (R:=6*((W:ℝ)*δ)) ?_)
    (Metric.thickening_subset_cthickening _ _)
  have hWr:5≤(W:ℝ):=by exact_mod_cast hW
  nlinarith only [hR,hδ,mul_le_mul_of_nonneg_right hWr hδ.le]

end
end R532
