module
public import R532.ActualCFJLZBetaTreeCenters

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

theorem BetaFrequencyTree.exists_window_level (T:BetaFrequencyTree){s:ℝ}
    (hs:1/T.H ≤ s)(hs':s≤4):
    ∃r≤T.depth,s≤4/T.scale r ∧ 4/T.scale r≤(4*T.branching:ℝ)*s := by
  have hs0:0<s:=(div_pos (by norm_num) T.H_pos).trans_le hs
  let J:Finset ℕ:=(Finset.range (T.depth+1)).filter (fun r=>s≤4/T.scale r)
  have hJ:J.Nonempty:=⟨T.depth,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by simpa [BetaFrequencyTree.scale] using hs'⟩⟩
  let r:=J.min' hJ
  have hmem:r∈J:=Finset.min'_mem _ _
  have hr:r≤T.depth:=by have H:=Finset.mem_range.mp (Finset.mem_filter.mp hmem).1;omega
  have hwidth:s≤4/T.scale r:=(Finset.mem_filter.mp hmem).2
  refine ⟨r,hr,hwidth,?_⟩
  by_cases hzero:r=0
  · rw [hzero,T.scale_zero]
    have hL:1 ≤ (T.branching:ℝ):=T.branching_one_le
    have hA:4/T.H≤4*s:=by linarith only [hs,show 4/T.H=4*(1/T.H) by ring]
    apply hA.trans
    nlinarith only [mul_le_mul_of_nonneg_right hL hs0.le]
  · have hpr:r-1+1≤T.depth:=by omega
    have hnot:r-1∉J:=by
      intro H
      have h:=Finset.min'_le J _ H
      change r≤r-1 at h
      omega
    have hwidth':4/T.scale (r-1)<s:=by
      by_contra! HH
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),HH⟩)
    have hScale:=T.scale_child hpr
    rw [show r-1+1=r by omega] at hScale
    rw [hScale] at hwidth'
    have hB:T.scale r*(T.branching:ℝ)>0:=mul_pos (T.scale_pos _) T.branching_pos
    have hc:(4:ℝ)<s*(T.scale r*T.branching):=(div_lt_iff₀ hB).mp hwidth'
    apply (div_le_iff₀ (T.scale_pos _)).mpr
    nlinarith only [hc, mul_nonneg hs0.le (T.scale_pos r).le,
      mul_nonneg (mul_nonneg hs0.le (T.scale_pos r).le) T.branching_pos.le]

theorem BetaFrequencyTree.freq_ancestor (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth)(i:ℕ):
    T.freq i∈T.interval r (BetaFrequencyTree.freqLeaf i/T.branching^r) := by
  apply (T.freq_mem_interval_iff hr _ _).mpr
  constructor
  · exact Nat.div_mul_le_self _ _
  · exact (Nat.div_lt_iff_lt_mul (pow_pos (show 0<T.branching by have:=T.branching_ge;omega) _)).mp (Nat.lt_succ_self _)

theorem BetaFrequencyTree.freq_axisKey (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth)(i:ℕ):
    axisKey (-2) (4/T.scale r) (T.freq i) =
      ((BetaFrequencyTree.freqLeaf i/T.branching^r:ℕ):ℤ) := by
  apply (axisKey_eq_iff (div_pos (by norm_num) (T.scale_pos r)) _ _ _).mpr
  let k:=BetaFrequencyTree.freqLeaf i/T.branching^r
  have H:=T.freq_ancestor hr i
  change T.left r k ≤ T.freq i ∧ T.freq i < T.right r k at H
  change -2+((k:ℕ):ℝ)*(4/T.scale r) ≤ T.freq i ∧
    T.freq i < -2+(k:ℝ)*(4/T.scale r)+(4/T.scale r)
  unfold BetaFrequencyTree.left BetaFrequencyTree.right at H
  constructor
  · convert H.1 using 1 <;> ring
  · convert H.2 using 1 <;> ring

theorem BetaFrequencyTree.window_two_cells (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth)
    (a s:ℝ)(hs:0≤s)(hw:s≤4/T.scale r):
    ∃C:Finset ℕ,C.card≤2 ∧
      ∀i∈T.freqKeys,T.freq i∈Icc a (a+s)→
        ∃k∈C,T.freq i∈T.interval r k := by
  let J:=T.freqKeys.filter (fun i=>T.freq i∈Icc a (a+s))
  by_cases hJ:J.Nonempty
  · let i0:=J.min' hJ
    have hi0:i0∈J:=Finset.min'_mem _ _
    let k0:=BetaFrequencyTree.freqLeaf i0/T.branching^r
    refine ⟨{k0,k0+1},by simp,?_⟩
    intro i hi hv
    have hiJ:i∈J:=Finset.mem_filter.mpr ⟨hi,hv⟩
    have hmin:i0 ≤ i:=Finset.min'_le _ _ hiJ
    have hν:T.freq i0≤T.freq i:=by
      unfold BetaFrequencyTree.freq
      linarith only [div_le_div_of_nonneg_right (show (i0:ℝ) ≤ i by exact_mod_cast hmin) T.H_pos.le]
    have hν':T.freq i ≤ T.freq i0+4/T.scale r:=by
      have h0: T.freq i0∈Icc a (a+s):=(Finset.mem_filter.mp hi0).2
      linarith only [h0.1,hv.2,hw]
    have hnear:=axisKey_near (-2) (T.freq i0) (T.freq i) (div_pos (by norm_num) (T.scale_pos r)) hν hν'
    rw [T.freq_axisKey hr i0,T.freq_axisKey hr i] at hnear
    let k:=BetaFrequencyTree.freqLeaf i/T.branching^r
    have hkk:k=k0 ∨ k=k0+1:=by
      change (k0:ℤ) ≤ (k:ℤ) ∧ (k:ℤ) ≤ (k0:ℤ)+1 at hnear
      omega
    refine ⟨k,by simpa using hkk,T.freq_ancestor hr i⟩
  · refine ⟨∅,by simp,?_⟩
    intro i hi hv
    exact (hJ ⟨i,Finset.mem_filter.mpr ⟨hi,hv⟩⟩).elim

theorem betaFinalMass_window_bound {X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(e:ℕ→X→ℝ)(β Λ:ℝ)(hβ:0≤β)(hΛ:0≤Λ)
    (he:∀i∈T.freqKeys,∀z,0≤e i z)(hm:∀i∈T.freqKeys,Measurable (e i))
    (a s:ℝ)(hs:1/T.H≤s)(hs':s≤4)(z:X):
    let f:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
    ∑i∈T.freqKeys.filter (fun i=>T.freq i∈Icc a (a+s)), f i z ≤
      2*Λ*((T.branching:ℝ)*s)^β := by
  dsimp
  let f:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
  have H:=betaTree_physical_redistribution T e β Λ hΛ he hm
  obtain ⟨r,hr,hw,hw'⟩:=T.exists_window_level hs hs'
  obtain ⟨C,hC,hCover⟩:=T.window_two_cells hr a s (by positivity [show 0<s from (div_pos (by norm_num) T.H_pos).trans_le hs]) hw
  let B:=T.freqKeys.filter (fun i=>T.freq i∈Icc a (a+s))
  let D:=fun k=>T.freqKeys.filter (fun i=>T.freq i∈T.interval r k)
  have hs0:0<s:=(div_pos (by norm_num) T.H_pos).trans_le hs
  have hsub:B⊆C.biUnion D:=by
    intro i hi
    obtain ⟨k,hk,hki⟩:=hCover i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hki⟩⟩
  have hpos:∀i∈T.freqKeys,0≤f i z:=fun i hi=>(H.1 i hi).2 z |>.1
  have hCcap:0≤betaTreeCap T β Λ r:=mul_nonneg hΛ (Real.rpow_nonneg (T.scale_pos r).le _)
  have hSum:∑i∈B,f i z ≤ 2*betaTreeCap T β Λ r:=by
    calc
      _≤∑i∈C.biUnion D,f i z:=Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro i hi _
        obtain ⟨k,hk,hki⟩:=Finset.mem_biUnion.mp hi
        exact hpos i (Finset.mem_filter.mp hki).1)
      _=∑k∈C,∑i∈D k,f i z:=by
        apply Finset.sum_biUnion
        intro k hk l hl hne
        apply Finset.disjoint_left.mpr
        intro i hi hj
        have h1:BetaFrequencyTree.freqLeaf i∈T.block r k:=
          (T.freq_mem_interval_iff hr k i).mp (Finset.mem_filter.mp hi).2
        have h2:BetaFrequencyTree.freqLeaf i∈T.block r l:=
          (T.freq_mem_interval_iff hr l i).mp (Finset.mem_filter.mp hj).2
        exact hne ((T.block_quotient _ _ _ h1).symm.trans (T.block_quotient _ _ _ h2))
      _≤∑k∈C,betaTreeCap T β Λ r:=Finset.sum_le_sum (fun k _=>(H.2.2 r hr k z).1.trans (H.2.2 r hr k z).2)
      _=(C.card:ℝ)*betaTreeCap T β Λ r:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hCcap
  apply hSum.trans
  have hAinv:(T.scale r)⁻¹≤(T.branching:ℝ)*s:=by
    rw [show (4:ℝ)/T.scale r=4*(T.scale r)⁻¹ by ring] at hw'
    linarith
  unfold betaTreeCap
  rw [Real.rpow_neg_eq_inv_rpow]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr (T.scale_pos r).le) hAinv hβ) (by positivity : 0≤2*Λ)

end R532.CFJLZSelection
