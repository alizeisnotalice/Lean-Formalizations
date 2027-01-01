module
public import R604.ActualProjectiveGeometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem lineAverage_nonneg {n:ℕ} (v:Ambient n) (R:ℝ) (hR:0<R)
    (f:Ambient n→ℂ) (x:Ambient n) :
    0≤lineAverage v R f x := by
  unfold lineAverage
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _=>norm_nonneg _))

theorem lineAverage_zero {n:ℕ} (R:ℝ) (hR:0<R)
    (f:Ambient n→ℂ) (x:Ambient n) : lineAverage 0 R f x=‖f x‖ := by
  unfold lineAverage
  simp only [smul_zero,sub_zero,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

/-- Exact scaling of the centered average for *either* sign of the
nonzero representative. All positive radii are available. -/
theorem lineAverage_smul {n:ℕ} (v:Ambient n) (c R:ℝ) (hc:c≠0) (hR:0<R)
    (f:Ambient n→ℂ) (x:Ambient n) :
    lineAverage (c • v) R f x=lineAverage v (|c| * R) f x := by
  let g:ℝ→ℝ:=fun t=>‖f (x-t • v)‖
  have he:(fun t:ℝ=>‖f (x-t • (c • v))‖)=(fun t:ℝ=>g (c*t)):=by
    funext t
    simp [g,smul_smul,mul_comm c]
  unfold lineAverage
  rw [he,intervalIntegral.integral_comp_mul_left g hc]
  change (2*R)⁻¹*(c⁻¹*(∫ t in c*(-R)..c*R,g t)) =
    (2*(|c| * R))⁻¹*(∫ t in -(|c| * R)..(|c| * R),g t)
  rcases lt_or_gt_of_ne hc with hneg|hpos
  · rw [abs_of_neg hneg]
    have h1:c*(-R)=(-c)*R:=by ring
    have h2:c*R=-((-c)*R):=by ring
    rw [h1,h2,intervalIntegral.integral_symm]
    field_simp <;> ring
  · rw [abs_of_pos hpos,show c*(-R)=-(c*R) by ring]
    field_simp

theorem lineMaximal_singleton_smul {n:ℕ} (v:Ambient n) (c:ℝ) (hc:c≠0)
    (f:Ambient n→ℂ) (x:Ambient n) :
    lineMaximal {c • v} f x=lineMaximal {v} f x := by
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  apply le_antisymm
  · refine iSup_le fun R=>iSup_le fun hR=>?_
    rw [lineAverage_smul v c R hc hR]
    exact le_iSup_of_le (|c| * R) (le_iSup (fun _ : 0 < |c| * R => ENNReal.ofReal (lineAverage v (|c| * R) f x)) (mul_pos (abs_pos.mpr hc) hR))
  · refine iSup_le fun R=>iSup_le fun hR=>?_
    have hr:0<R / |c|:=div_pos hR (abs_pos.mpr hc)
    have he:|c| * (R / |c|)=R:=by field_simp
    have h:=lineAverage_smul v c (R / |c|) hc hr f x
    rw [he] at h
    rw [←h]
    exact le_iSup_of_le (R / |c|) (le_iSup (fun _ : 0 < R / |c| => ENNReal.ofReal (lineAverage (c • v) (R / |c|) f x)) hr)

/-- Exact covariance of genuine truncated Hilbert integrals under
nonzero scaling, with the orientation sign retained. -/
theorem lineHilbertTruncation_smul {n:ℕ} (v:Ambient n) (c ε:ℝ)
    (hc:c≠0) (he:0<ε) (f:Ambient n→ℂ) (x:Ambient n) :
    lineHilbertTruncation (c • v) ε f x =
      (c * |c⁻¹|) • lineHilbertTruncation v (|c| * ε) f x := by
  let S:Set ℝ:={t|ε < |t|}
  let T:Set ℝ:={t | |c| * ε < |t|}
  let g:ℝ→ℂ:=T.indicator (fun t=>((Real.pi*t)⁻¹:ℝ) • f (x-t • v))
  have hS:MeasurableSet S:=(isOpen_lt continuous_const continuous_abs).measurableSet
  have hT:MeasurableSet T:=(isOpen_lt continuous_const continuous_abs).measurableSet
  have hfun : S.indicator (fun t=>((Real.pi*t)⁻¹:ℝ) • f (x-t • (c • v))) =
      (fun t=>c • g (c*t)) := by
    funext t
    have hm:t∈S ↔ c*t∈T:=by
      change ε < |t| ↔ |c| * ε < |c*t|
      rw [abs_mul,mul_lt_mul_iff_right₀ (abs_pos.mpr hc)]
    by_cases ht:t∈S
    · have ht':c*t∈T:=hm.mp ht
      have ht0:t≠0:=by
        intro h0
        have hp:ε < |t|:=ht
        rw [h0,abs_zero] at hp
        linarith
      rw [Set.indicator_of_mem ht]
      unfold g
      rw [Set.indicator_of_mem ht',smul_smul]
      have hco:c*(Real.pi*(c*t))⁻¹=(Real.pi*t)⁻¹:=by
        field_simp [Real.pi_ne_zero,ht0]
      rw [smul_smul,hco,mul_comm t c]
    · rw [Set.indicator_of_notMem ht]
      unfold g
      rw [Set.indicator_of_notMem (fun h=>ht (hm.mpr h)),smul_zero]
  unfold lineHilbertTruncation
  change (∫ t in S, ((Real.pi*t)⁻¹:ℝ) • f (x-t • (c • v))) =
    (c * |c⁻¹|) • ∫ t in T, ((Real.pi*t)⁻¹:ℝ) • f (x-t • v)
  rw [←integral_indicator hS,hfun,integral_smul,Measure.integral_comp_mul_left g c,smul_smul]
  unfold g
  rw [integral_indicator hT]

theorem lineHilbertTruncation_norm_smul {n:ℕ} (v:Ambient n) (c ε:ℝ)
    (hc:c≠0) (he:0<ε) (f:Ambient n→ℂ) (x:Ambient n) :
    ‖lineHilbertTruncation (c • v) ε f x‖ =
      ‖lineHilbertTruncation v (|c| * ε) f x‖ := by
  rw [lineHilbertTruncation_smul v c ε hc he,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_abs,abs_inv,mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_mul]

theorem lineHilbertMaximal_singleton_smul {n:ℕ} (v:Ambient n) (c:ℝ) (hc:c≠0)
    (f:Ambient n→ℂ) (x:Ambient n) :
    lineHilbertMaximal {c • v} f x=lineHilbertMaximal {v} f x := by
  unfold lineHilbertMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  apply le_antisymm
  · refine iSup_le fun R=>iSup_le fun hR=>?_
    rw [lineHilbertTruncation_norm_smul v c R hc hR]
    exact le_iSup_of_le (|c| * R) (le_iSup (fun _ : 0 < |c| * R => ENNReal.ofReal ‖lineHilbertTruncation v (|c| * R) f x‖) (mul_pos (abs_pos.mpr hc) hR))
  · refine iSup_le fun R=>iSup_le fun hR=>?_
    have hr:0<R / |c|:=div_pos hR (abs_pos.mpr hc)
    have he:|c| * (R / |c|)=R:=by field_simp
    have h:=lineHilbertTruncation_norm_smul v c (R / |c|) hc hr f x
    rw [he] at h
    rw [←h]
    exact le_iSup_of_le (R / |c|) (le_iSup (fun _ : 0 < R / |c| => ENNReal.ofReal ‖lineHilbertTruncation (c • v) (R / |c|) f x‖) hr)

end
end R604
