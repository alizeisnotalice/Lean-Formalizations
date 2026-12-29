module
public import R532.ActualAnnularFrequencyCrosswalk
public import R532.ActualAnnularGridLocalization
public import R532.ActualAnnularFiniteChoice

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

/-- Truly finite admissible dyadic roster with full frequency option.
No discarded admissible width. -/
theorem annularBroadMenu_exists (K β:ℝ)(hK:1≤K):
    ∃N:ℕ,∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→
      (j,k)∈(Finset.range N).biUnion (fun j=>(Finset.range (2^j)).image (fun k=>(j,k))) :=by
  classical
  have hK0:0<K:=by linarith
  have hX:0<K^(-100:ℝ):=Real.rpow_pos_of_pos hK0 _
  obtain ⟨t,ht,ht'⟩:=annularWidth_exists (K^(-100:ℝ)) hX
    ((Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num: (-100:ℝ)≤0)).trans (by norm_num))
  refine ⟨t+1,?_⟩
  intro j k hk hj
  have hJ:j<t+1:=by
    by_contra! H
    have H':annularFreqWidth j≤annularFreqWidth (t+1):=annularWidth_antitone H
    rw[annularFreqWidth_succ] at H'
    linarith
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hJ,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩⟩

/-- Scalar broad-or-narrow decomposition of the full localized input.
The one error on the chosen narrow interval and the one full error
are enough, rather than summing an error over every interval. -/
theorem annularBroadMenu_pointwise (F H:ℂ)(f g:ℕ×ℕ→ℂ)(K β ζ:ℝ)(hK:1≤K)(hζ:0≤ζ)
    (J:Finset (ℕ×ℕ))
    (hJ:∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→
      annularFreqWidth j≤K^(-β)→(j,k)∈J)
    (Narrow:ℝ)(hNarrow:0≤Narrow)(hNarrowCover:∀i∈J,(annularFreqWidth i.1)^(-ζ)*‖f i‖≤Narrow)
    (Err:ℝ)(hErr:0≤Err)(hFull:‖F-H‖≤Err)(hOther:∀i∈J,‖f i-g i‖≤Err):
    ‖F‖≤ (if ∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-β)→
      ‖g (j,k)‖≤(annularFreqWidth j)^ζ*‖H‖ then ‖H‖ else 0)
      + Narrow
      +(1+K^(100*ζ))*Err:=by
  classical
  have hK0:0<K:=by linarith
  have hFH:‖F‖≤‖H‖+Err:=by
    have H':F=H+(F-H):=by ring
    calc
      _=‖H+(F-H)‖:=congrArg norm H'
      _≤‖H‖+‖F-H‖:=norm_add_le _ _
      _≤_:=add_le_add_right hFull _
  split
  · rename_i h
    nlinarith[mul_nonneg (Real.rpow_nonneg hK0.le (100*ζ)) hErr]
  · rename_i h
    push_neg at h
    obtain ⟨j,k,hk,hl,hu,hFail⟩:=h
    have hmem:(j,k)∈J:=hJ j k hk hl hu
    have hr:0<annularFreqWidth j:=annularFreqWidth_pos _
    have hH:‖H‖≤(annularFreqWidth j)^(-ζ)*‖g (j,k)‖:=by
      have H':=(le_of_lt hFail)
      rw[Real.rpow_neg hr.le]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (by simpa only [mul_comm] using H')
    have hf:‖g (j,k)‖≤‖f (j,k)‖+Err:=by
      have hE:g (j,k)=f (j,k)+(g (j,k)-f (j,k)):=by ring
      calc
        _=‖f (j,k)+(g (j,k)-f (j,k))‖:=congrArg norm hE
        _≤‖f (j,k)‖+‖g (j,k)-f (j,k)‖:=norm_add_le _ _
        _≤_:=add_le_add_right (by rw[norm_sub_rev];exact hOther _ hmem) _
    have hw:0≤(annularFreqWidth j)^(-ζ):=Real.rpow_nonneg hr.le _
    have hW:(annularFreqWidth j)^(-ζ)≤K^(100*ζ):=by
      rw[Real.rpow_neg hr.le]
      have H:=Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) hl hζ
      rw[←Real.rpow_mul hK0.le] at H
      have hInv:=inv_anti₀ (Real.rpow_pos_of_pos hK0 _) H
      rw[←Real.rpow_neg hK0.le] at hInv
      convert hInv using 2 <;> ring
    have hI:=(hNarrowCover (j,k) hmem)
    have HH:=hH.trans (mul_le_mul_of_nonneg_left hf hw)
    nlinarith[mul_le_mul_of_nonneg_right hW hErr]
end
end R532
