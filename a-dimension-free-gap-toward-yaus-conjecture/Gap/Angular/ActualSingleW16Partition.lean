module

public import Gap.Angular.MovingDualBandApprox

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving

/-- At each physical time the logarithmic partition is a finite exact
partition on the whole sphere. The finite list can depend on the time. -/
theorem exists_single_moving_partition_at {n : ℕ} {s : ℝ} {v : Amb n → ℝ}
    (hv : Continuous v) (hp : ∀ x, ‖x‖ = Real.sqrt n → 0 < v x) :
    ∃ I : Finset ℤ, ∀ x, ‖x‖ = Real.sqrt n →
      (∑ j ∈ I,movingDualBandCutoff s v j x) = 1 ∧
      (∀ j ∉ I, movingDualBandCutoff s v j x = 0) := by
  let g x := (Real.log (v x)-Real.log s)/Real.log 2
  let S := sphere (0:Amb n) (Real.sqrt n)
  have hgc : ContinuousOn g S := ((hv.continuousOn.log (fun x hx ↦ (hp x
    (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx)).ne')).sub continuousOn_const).div_const _
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) _).exists_bound_of_continuousOn hgc
  obtain ⟨N,hN⟩ := exists_nat_gt B
  let k : ℤ := -(N:ℤ)
  let e (j : ℕ) : ℤ := k+j
  let F := Finset.range (2*N+1)
  let I := F.image e
  have hInj : Function.Injective e := fun i j h ↦ by unfold e at h; omega
  refine ⟨I,fun x hx ↦ ?_⟩
  have hxS : x ∈ S := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hG := hB x hxS
  rw [Real.norm_eq_abs] at hG
  have hLo : (k:ℝ) ≤ g x := by unfold k; push_cast; linarith only [(abs_le.mp hG).1,hN]
  have hHi : g x ≤ (k:ℝ)+((2*N+1:ℕ):ℝ)-1 := by unfold k; push_cast; linarith only [(abs_le.mp hG).2,hN]
  constructor
  · unfold I
    rw [Finset.sum_image hInj.injOn]
    exact movingDualBandBump_partition hLo hHi
  · intro j hj
    apply movingDualBandBump_zero
    intro hg
    have hj₁ : k ≤ j := by
      have hJ : (k:ℝ)-1 < j := by linarith only [hg.2,hLo]
      have hJ' : k-1 < j := by exact_mod_cast hJ
      omega
    have hj₂ : j < k+((2*N+1:ℕ):ℤ) := by
      have hJ : (j:ℝ) < (k:ℝ)+((2*N+1:ℕ):ℝ) := by linarith only [hg.1,hHi]
      exact_mod_cast hJ
    have hj₀ : 0 ≤ j-k := by omega
    let m := (j-k).toNat
    have hm : (m:ℤ) = j-k := Int.toNat_of_nonneg hj₀
    have hm' : m < 2*N+1 := by omega
    apply hj
    apply Finset.mem_image.mpr
    exact ⟨m,Finset.mem_range.mpr hm',by unfold e; omega⟩

/-- At sufficiently short outer times, every band retained by the genuine
cutoff satisfies the original W10 ceiling condition. Thus inactive bands
carry zero physical value and zero physical derivative of the cutoff. -/
theorem kept_high_band_activates {n : ℕ} {s t : ℝ} {v : Amb n → ℝ}
    (hs : 0 < s) (ht : 0 < t) (hshort : (2^57:ℝ)*Real.exp 1920000*t^30 ≤ 1)
    (j : ℤ) {x : Amb n} (hx : 0 < v x) (hχ : movingDualBandCutoff s v j x ≠ 0)
    (hInactive : ¬ (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    2*(s/t^18) < v x := by
  by_contra! hR
  obtain ⟨hL,_⟩ := movingDualBandCutoff_support hs j hx hχ
  have hR' : (2:ℝ)^(j-1) ≤ 2/t^18 := by
    apply le_of_mul_le_mul_right _ hs
    exact (hL.trans hR).trans_eq (by ring)
  have hj : (2:ℝ)^(j+3) = 16*(2:ℝ)^(j-1) := by
    rw [show j+3 = 4+(j-1) by omega,zpow_add₀ (by norm_num)]
    norm_num
  have hB : (2:ℝ)^(j+3) ≤ 32/t^18 := by
    rw [hj]
    exact (mul_le_mul_of_nonneg_left hR' (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)
  apply hInactive
  calc
    _ ≤ (32/t^18)*Real.exp 1920000*(2^52:ℝ)*t^48 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)) (by norm_num)) (by positivity)
    _ = (2^57:ℝ)*Real.exp 1920000*t^30 := by field_simp [ht.ne']; ring
    _ ≤ 1 := hshort

end YauGap.Geometry
