module

public import Gap.Angular.MovingDualPartition
public import Gap.Moving.SmoothLogApprox
public import Gap.Moving.ActualScaleSmoothApprox
public import Gap.Moving.ActualLogScale

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The scalar band bump composed with the physical normalized logarithmic
moving scale. -/
def movingDualBandCutoff (s : ℝ) (v : Amb n → ℝ) (j : ℤ) (x : Amb n) : ℝ :=
  movingDualBandBump j ((Real.log (v x)-Real.log s)/Real.log 2)

/-- A nonzero partition bump lies inside its two adjacent true dyadic levels. -/
theorem movingDualBandCutoff_support {s : ℝ} (hs : 0 < s) {v : Amb n → ℝ} (j : ℤ)
    {x : Amb n} (hv : 0 < v x) (hχ : movingDualBandCutoff s v j x ≠ 0) :
    x ∈ centralBand ((2:ℝ)^(j-1)) ((2:ℝ)^(j+1)) s (fun _ ↦ v) 0 := by
  let r := (Real.log (v x)-Real.log s)/Real.log 2
  have hr : r ∈ Ioo ((j:ℝ)-1) ((j:ℝ)+1) := by
    by_contra h
    exact hχ (movingDualBandBump_zero h)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : v x/s = Real.exp (r*Real.log 2) := by
    unfold r
    rw [div_mul_cancel₀ _ hlog.ne',← Real.log_div hv.ne' hs.ne',Real.exp_log (div_pos hv hs)]
  constructor
  · apply (le_div_iff₀ hs).mp
    rw [he,← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    rw [Int.cast_sub,Int.cast_one,mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right hr.1.le hlog.le
  · apply (div_le_iff₀ hs).mp
    rw [he,← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    rw [Int.cast_add,Int.cast_one,mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right hr.2.le hlog.le

/-- Smooth cutoffs approximating the actual dyadic partition retain a fixed
two-band spatial collar and the correct inverse square-root derivative bound. -/
theorem movingDualBandCutoff_uniform_approx
    (hn : 0 < n) {t m s : ℝ} (ht : 0 < t) (hm : 0 < m) (hs : 0 < s)
    {v : Amb n → ℝ} (hv : ∀ x, ‖x‖ = Real.sqrt n → m ≤ v x)
    (hG : ∀ x, ‖x‖ = Real.sqrt n → t*‖gradS v x‖^2 ≤ 4608*(v x)^2)
    (hL : ∀ x, ‖x‖ = Real.sqrt n → t*|lapS v x| ≤ 4752*v x)
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |v x-f x| ≤ δ ∧ ‖gradS v x-gradS f x‖ ≤ δ ∧ |lapS v x-lapS f x| ≤ δ)
    {D : ℝ} (hD : 0 ≤ D) (hDB : ∀ j : ℤ, ∀ r, |deriv (movingDualBandBump j) r| ≤ D)
    (j : ℤ) {α : ℝ} (hα : 0 < α) :
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-movingDualBandCutoff s v j x| ≤ α ∧
        (x ∉ centralBand ((2:ℝ)^(j-2)) ((2:ℝ)^(j+2)) s (fun _ ↦ v) t → χ x = 0) ∧
        ‖gradS χ x‖ ≤ (174*D/Real.log 2)/Real.sqrt t := by
  let r x := (Real.log (v x)-Real.log s)/Real.log 2
  let δ := min (1/2:ℝ) (α/(1+D))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hα (by positivity))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u,hu,hU⟩ := exists_smooth_log_approx hn ht hm hv hG hL hApprox (mul_pos hlog hδ)
  let w x := (u x-Real.log s)/Real.log 2
  have hw : ContDiff ℝ ∞ w := (hu.sub contDiff_const).div_const _
  let f := movingDualBandBump j
  let χ := f ∘ w
  have hf := movingDualBandBump_smooth j
  have hLip (x y : ℝ) : |f x-f y| ≤ D*|x-y| := by
    simpa only [Real.norm_eq_abs] using (Convex.norm_image_sub_le_of_norm_deriv_le
      (f := f) (fun z (_ : z ∈ (univ : Set ℝ)) ↦ hf.differentiable (by simp) z)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hDB j z) convex_univ (mem_univ y) (mem_univ x))
  have hχB (x : Amb n) : |χ x| ≤ 1 := by
    change |movingDualBandBump j (w x)| ≤ 1
    rw [abs_of_nonneg (movingDualBandBump_bounds j (w x)).1]
    exact (movingDualBandBump_bounds j (w x)).2
  refine ⟨χ,hf.comp hw,hχB,?_⟩
  intro x hx
  have hE : |w x-r x| ≤ δ := by
    have hA := (hU x hx).1
    unfold w r
    rw [← sub_div,abs_div,abs_of_pos hlog,div_le_iff₀ hlog,sub_sub_sub_cancel_right,abs_sub_comm,mul_comm]
    exact hA
  have hHalf : δ ≤ 1/2 := min_le_left _ _
  refine ⟨?_,?_,?_⟩
  · change |f (w x)-f (r x)| ≤ α
    have he := (le_div_iff₀ (show 0 < 1+D by positivity)).mp (min_le_right (1/2:ℝ) (α/(1+D)))
    exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hE hD).trans (by nlinarith only [he,hδ.le]))
  · intro hOut
    apply movingDualBandBump_zero
    intro hx'
    have hR : (j:ℝ)-2 ≤ r x ∧ r x ≤ (j:ℝ)+2 := by
      obtain ⟨hLo,hHi⟩ := abs_le.mp hE
      exact ⟨by linarith only [hLo,hHi,hHalf,hx'.1],by linarith only [hLo,hHi,hHalf,hx'.2]⟩
    have hv₀ : 0 < v x := hm.trans_le (hv x hx)
    have hEq : (v x/s) = Real.exp (r x*Real.log 2) := by
      unfold r
      rw [div_mul_cancel₀ _ hlog.ne',← Real.log_div hv₀.ne' hs.ne',Real.exp_log (div_pos hv₀ hs)]
    apply hOut
    constructor
    · apply (le_div_iff₀ hs).mp
      rw [hEq,← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      rw [Int.cast_sub,mul_comm (Real.log 2)]
      exact mul_le_mul_of_nonneg_right hR.1 hlog.le
    · apply (div_le_iff₀ hs).mp
      rw [hEq,← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      rw [Int.cast_add,mul_comm (Real.log 2)]
      exact mul_le_mul_of_nonneg_right hR.2 hlog.le
  · have hU' : ‖gradS u x‖ ≤ 174/Real.sqrt t := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [div_pow,Real.sq_sqrt ht.le]
      exact (hU x hx).2.1.trans (div_le_div_of_nonneg_right (by norm_num) ht.le)
    let u₀ : Amb n → ℝ := u+fun _ ↦ -Real.log s
    have hu₀ : ContDiff ℝ ∞ u₀ := hu.add contDiff_const
    have hwEq : w = (Real.log 2)⁻¹ • u₀ := funext fun x ↦ by
      change (u x-Real.log s)/Real.log 2 = (Real.log 2)⁻¹*(u x + -Real.log s)
      ring
    have hW' : gradS w x = (Real.log 2)⁻¹ • gradS u x := by
      rw [hwEq,gradS_smul _ hu₀,Pi.smul_apply]
      have hEq : gradS u₀ = gradS u := by
        unfold u₀
        rw [gradS_add hu contDiff_const]
        have h0 : gradS (fun _ : Amb n ↦ -Real.log s) = 0 := by
          funext y
          simp [gradS,gradient,fderiv_const_apply]
        rw [h0,add_zero]
      rw [hEq]
    rw [show χ = f ∘ w from rfl,round_gradient_chain (hw.differentiable (by simp)) (hf.differentiable (by simp))]
    change ‖deriv f (w x) • gradS w x‖ ≤ _
    rw [hW',norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_nonneg.mpr hlog.le)]
    refine (mul_le_mul (hDB j (w x)) (mul_le_mul_of_nonneg_left hU' (inv_nonneg.mpr hlog.le))
      (by positivity) hD).trans_eq ?_
    ring

end YauGap.Geometry
