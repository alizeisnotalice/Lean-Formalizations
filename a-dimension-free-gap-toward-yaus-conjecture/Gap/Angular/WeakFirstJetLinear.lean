module

public import Gap.Angular.WeakHOneProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

private theorem volume_jet_sq_add_tendsto {E : Type*} [NormedAddCommGroup E]
    {F G : ℕ → Amb n → E} {u v : Amb n → E}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hG : ∀ j, MemLp (G j) 2 (round n))
    (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n))
    (hU : Tendsto (fun j ↦ ∫ x,‖F j x-u x‖^2 ∂round n) atTop (𝓝 0))
    (hV : Tendsto (fun j ↦ ∫ x,‖G j x-v x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x,‖(F j x+G j x)-(u x+v x)‖^2 ∂round n) atTop (𝓝 0) := by
  have hBound := (hU.add hV).const_mul (2:ℝ)
  simp only [zero_add,mul_zero] at hBound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun j ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) (fun j ↦ ?_)
  have hA := ((hF j).sub hu).integrable_norm_pow (by norm_num)
  have hB := ((hG j).sub hv).integrable_norm_pow (by norm_num)
  have hA' : Integrable (fun x ↦ ‖F j x-u x‖^2) (round n) := hA
  have hB' : Integrable (fun x ↦ ‖G j x-v x‖^2) (round n) := hB
  rw [← integral_add hA' hB',← integral_const_mul]
  apply integral_mono (((hF j).add (hG j)).sub (hu.add hv) |>.integrable_norm_pow (by norm_num))
    ((hA'.add hB').const_mul _)
  intro x
  change ‖F j x+G j x-(u x+v x)‖^2 ≤ 2*(‖F j x-u x‖^2+‖G j x-v x‖^2)
  rw [show F j x+G j x-(u x+v x) = (F j x-u x)+(G j x-v x) by abel]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F j x-u x) (G j x-v x)) 2
  nlinarith only [h,sq_nonneg (‖F j x-u x‖-‖G j x-v x‖)]

/-- Addition of genuine first jets in the round volume graph. -/
theorem volumeHOne_add {a b : Amb n → ℝ} {da db : Amb n → Amb n}
    (ha : VolumeHOne a da) (hb : VolumeHOne b db) : VolumeHOne (a+b) (da+db) := by
  obtain ⟨ha,had,f,hf,hMa,hGa⟩ := ha
  obtain ⟨hb,hbd,g,hg,hMb,hGb⟩ := hb
  refine ⟨ha.add hb,had.add hbd,(fun j ↦ f j+g j),(fun j ↦ (hf j).add (hg j)),?_,?_⟩
  · have hh := volume_jet_sq_add_tendsto
      (fun j ↦ memLp_roundSupport (round_support n) (hf j).continuous)
      (fun j ↦ memLp_roundSupport (round_support n) (hg j).continuous) ha hb
      (by simpa only [Real.norm_eq_abs,sq_abs] using hMa) (by simpa only [Real.norm_eq_abs,sq_abs] using hMb)
    simpa only [Real.norm_eq_abs,sq_abs,Pi.add_apply] using hh
  · have hh := volume_jet_sq_add_tendsto
      (fun j ↦ memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous)
      (fun j ↦ memLp_roundSupport (round_support n) (contDiff_gradS (hg j)).continuous) had hbd hGa hGb
    simpa only [gradS_add (hf _) (hg _),Pi.add_apply] using hh

/-- Multiplication of the round volume first jet by a constant. -/
theorem volumeHOne_smul (c : ℝ) {a : Amb n → ℝ} {da : Amb n → Amb n}
    (ha : VolumeHOne a da) : VolumeHOne (c • a) (c • da) := by
  refine volumeHOne_congr_ae (volumeHOne_mul_smooth ha (contDiff_const (c := c)))
    (ae_of_all _ (fun x ↦ mul_comm (a x) c)) (ae_of_all _ (fun x ↦ ?_))
  have hz : gradS (fun _ : Amb n ↦ c) x = 0 := by simp [gradS,gradient]
  change c • da x+a x • gradS (fun _ : Amb n ↦ c) x = c • da x
  rw [hz,smul_zero,add_zero]

/-- A finite sum of weak first jets is in the same volume graph. -/
theorem volumeHOne_finsetSum {ι : Type*} (I : Finset ι) {a : ι → Amb n → ℝ} {da : ι → Amb n → Amb n}
    (h : ∀ i ∈ I, VolumeHOne (a i) (da i)) : VolumeHOne (∑ i ∈ I,a i) (∑ i ∈ I,da i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨MemLp.zero,MemLp.zero,(fun _ ↦ 0), (fun _ ↦ contDiff_const),?_,?_⟩
      · simpa only [Pi.zero_apply,sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
      · have hz : gradS (0 : Amb n → ℝ) = 0 := by
          change gradS (fun _ : Amb n ↦ (0:ℝ)) = 0
          funext x
          simp [gradS,gradient]
        simpa only [hz,sub_self,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  | insert i I hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact volumeHOne_add (h i (Finset.mem_insert_self i I)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end YauGap.Geometry
