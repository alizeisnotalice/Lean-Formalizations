module
public import R532.ActualCFJLZHeavyLabelLists

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem BetaFrequencyTree.freq_sep (T:BetaFrequencyTree){i j:ℕ}(hij:i≠j):
    1/T.H ≤ |T.freq i-T.freq j| :=by
  unfold BetaFrequencyTree.freq
  rw [show -2+(i:ℝ)/T.H-(-2+(j:ℝ)/T.H)=((i:ℝ)-j)/T.H by ring,abs_div,abs_of_pos T.H_pos]
  apply div_le_div_of_nonneg_right _ T.H_pos.le
  rcases lt_or_gt_of_ne hij with h|h
  · have H:(i:ℝ)+1 ≤ j:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [abs_of_nonpos (sub_nonpos.mpr (by linarith))]
    linarith
  · have H:(j:ℝ)+1 ≤ i:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [abs_of_nonneg (sub_nonneg.mpr (by linarith))]
    linarith

theorem betaFinalMass_window_bound_all {X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(e:ℕ→X→ℝ)(β Λ:ℝ)(hβ:0≤β)(hΛ:0≤Λ)
    (he:∀i∈T.freqKeys,∀z,0≤e i z)(hm:∀i∈T.freqKeys,Measurable (e i))
    (a s:ℝ)(hs:1/T.H≤s)(z:X):
    let f:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
    ∑i∈T.freqKeys.filter (fun i=>T.freq i∈Icc a (a+s)), f i z ≤
      2*Λ*((T.branching:ℝ)*s)^β := by
  by_cases hh:s≤4
  · exact betaFinalMass_window_bound T e β Λ hβ hΛ he hm a s hs hh z
  · dsimp
    let f:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
    have H:=betaTree_physical_redistribution T e β Λ hΛ he hm
    have hR:=H.2.2 T.depth le_rfl 0 z
    have hCap:betaTreeCap T β Λ T.depth=Λ:=by simp [betaTreeCap,BetaFrequencyTree.scale]
    have hRoot:(∑i∈T.freqKeys,f i z)≤Λ:=by
      rw [H.2.1 z]
      exact hR.2.trans_eq hCap
    have hB:1≤(T.branching:ℝ)*s:=by
      have hL:=T.branching_one_le
      have hs':1≤s:=by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hL (show 0≤s by linarith),hs']
    calc
      _≤∑i∈T.freqKeys,f i z:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>(H.1 i hi).2 z |>.1)
      _≤Λ:=hRoot
      _≤2*Λ*((T.branching:ℝ)*s)^β:=by
        have hh:=Real.one_le_rpow hB hβ
        nlinarith only [mul_le_mul_of_nonneg_left hh hΛ,hΛ]

/-- The actual slope-window bound by passing via a frequency window.
The map may be decreasing or increasing; only its proved lower
Lipschitz bound is used. -/
theorem betaFinalMass_slope_count {X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(e:ℕ→X→ℝ)(β Λ:ℝ)(hβ:0≤β)(hΛ:0≤Λ)
    (he:∀i∈T.freqKeys,∀z,0≤e i z)(hm:∀i∈T.freqKeys,Measurable (e i))
    (v:ℕ→ℝ){c D:ℝ}(hc:0<c)(hD:0<D)(hDc:1/c≤D)
    (hV:∀i∈T.freqKeys,∀j∈T.freqKeys,c*|T.freq i-T.freq j|≤|v i-v j|)
    (z:X)(L:Finset ℕ)(hL:L⊆T.freqKeys){a₁:ℝ}(ha₁:0<a₁)
    (hMass:∀i∈L,a₁≤betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ i z)
    (x r:ℝ)(hr:1/T.H≤D*r):
    ((L.filter (fun i=>v i∈Icc x (x+r))).card:ℝ) ≤
      (2*Λ/a₁)*((T.branching:ℝ)*D)^β*r^β :=by
  let F:=L.filter (fun i=>v i∈Icc x (x+r))
  let a:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
  have hr0:0<r:=by
    have h:0<D*r:=(div_pos (by norm_num) T.H_pos).trans_le hr
    exact pos_of_mul_pos_right h hD.le
  by_cases hF:F.Nonempty
  · let i0:=F.min' hF
    have hi0:i0∈F:=Finset.min'_mem _ _
    have hsub:F⊆T.freqKeys.filter (fun i=>T.freq i∈Icc (T.freq i0) (T.freq i0+D*r)):=by
      intro i hi
      have hmin:i0 ≤ i:=Finset.min'_le F _ hi
      have hν:T.freq i0≤T.freq i:=by
        unfold BetaFrequencyTree.freq
        linarith only [div_le_div_of_nonneg_right (show (i0:ℝ) ≤ i by exact_mod_cast hmin) T.H_pos.le]
      have hvi:v i∈Icc x (x+r):=(Finset.mem_filter.mp hi).2
      have hv0:v i0∈Icc x (x+r):=(Finset.mem_filter.mp hi0).2
      have hv:|v i-v i0|≤r:=abs_le.mpr ⟨by linarith [hvi.1,hv0.2],by linarith [hvi.2,hv0.1]⟩
      have hh:=hV i (hL (Finset.mem_filter.mp hi).1) i0 (hL (Finset.mem_filter.mp hi0).1)
      rw [abs_of_nonneg (sub_nonneg.mpr hν)] at hh
      have hh':T.freq i-T.freq i0≤r/c:=(le_div_iff₀ hc).mpr (by linarith only [hh,hv,show (T.freq i-T.freq i0)*c=c*(T.freq i-T.freq i0) by ring])
      have H:r/c≤D*r:=by rw [div_eq_mul_one_div,mul_comm r]; exact mul_le_mul_of_nonneg_right hDc hr0.le
      exact Finset.mem_filter.mpr ⟨hL (Finset.mem_filter.mp hi).1,hν,by linarith only [hh',H]⟩
    have hAll:=betaTree_physical_redistribution T e β Λ hΛ he hm
    have hCount:(F.card:ℝ)*a₁≤2*Λ*((T.branching:ℝ)*(D*r))^β:=by
      calc
        _=∑i∈F,a₁:=by simp
        _≤∑i∈F,a i z:=Finset.sum_le_sum (fun i hi=>hMass i (Finset.mem_filter.mp hi).1)
        _≤∑i∈T.freqKeys.filter (fun i=>T.freq i∈Icc (T.freq i0) (T.freq i0+D*r)),a i z:=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _=>(hAll.1 i (Finset.mem_filter.mp hi).1).2 z |>.1)
        _≤_:=betaFinalMass_window_bound_all T e β Λ hβ hΛ he hm (T.freq i0) (D*r) hr z
    change (F.card:ℝ)≤_
    rw [←mul_assoc,Real.mul_rpow (mul_nonneg T.branching_pos.le hD.le) hr0.le] at hCount
    apply le_of_mul_le_mul_right _ ha₁
    convert hCount using 1
    field_simp [ha₁.ne']
  · have h0:F=∅:=Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card:ℝ)≤_
    rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity

end R532.CFJLZSelection
