module
public import R532.ActualAnnularMixedDyadic
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def mixedDyadicMass (p:ℝ)(f:LineL2)(χ:ℝ→ℂ)(j k:ℕ):ℝ:=
  mixedIntervalMass p f χ (annularFreqLeft j k) (annularFreqLeft j (k+1))
theorem mixedDyadicMass_nonneg (p:ℝ)(f:LineL2)(χ:ℝ→ℂ)(j k:ℕ):0≤mixedDyadicMass p f χ j k:=mixedIntervalMass_nonneg _ _ _ _ _

theorem mixedDyadicMass_sum (p:ℝ)(f:LineL2)(χ:ℝ→ℂ)(j n d:ℕ)(hn:n+d≤2^j):
    ∑k∈Finset.range n,(mixedDyadicMass p f χ j k+mixedDyadicMass p f χ j (k+d))≤
      2*(∑k∈Finset.range (2^j),mixedDyadicMass p f χ j k):=by
  let V:=mixedDyadicMass p f χ j
  have h1:∑k∈Finset.range n,V k≤∑k∈Finset.range (2^j),V k:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun k _ _=>mixedDyadicMass_nonneg _ _ _ _ _)
  have h2:∑k∈Finset.range n,V (k+d)≤∑k∈Finset.range (2^j),V k:=by
    rw[←Finset.sum_image (g:=fun k=>k+d) (f:=V) (by intro a _ b _ h;exact Nat.add_right_cancel h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hk
      have H:=Finset.mem_range.mp ha
      exact Finset.mem_range.mpr (by omega)
    · intro k _ _
      exact mixedDyadicMass_nonneg _ _ _ _ _
  change ∑k∈Finset.range n,(V k+V (k+d))≤_
  rw[Finset.sum_add_distrib]
  linarith

theorem mixedDyadicMass_projection (f:LineL2)(p:ℝ)(hp:2≤p)(hp3:p<3)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j:ℕ):
    (∀k<2^j,Integrable (fun x=>‖𝓕⁻ ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)) x‖^p))∧
    (∑k∈Finset.range (2^j),mixedDyadicMass p f χ j k)≤mixedProjectionConstant p D χ*physicalPMass p f:=
  mixed_projection_mass f p hp hp3 hf χ hχ hc D hD hχD hBand j

theorem mixedProjectionConstant_nonneg (p D:ℝ)(χ:ℝ→ℂ):0≤mixedProjectionConstant p D χ:=by
  unfold mixedProjectionConstant
  split_ifs <;> positivity

end
end R532
