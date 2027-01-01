module

public import Gap.Endpoint.WeakVolumeGreen
public import Gap.Angular.SobolevMultiplierLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem volume_sequence_patch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : ℕ → Amb n → E} {g : Amb n → E}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hG : ∀ j, MemLp (G j) 2 (round n))
    (hg : MemLp g 2 (round n))
    (hFG : Tendsto (fun j => ∫ x,‖F j x-G j x‖^2 ∂round n) atTop (𝓝 0))
    (hGg : Tendsto (fun j => ∫ x,‖G j x-g x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x,‖F j x-g x‖^2 ∂round n) atTop (𝓝 0) := by
  let A := fun j => (hF j).toLp (F j)
  let B := fun j => (hG j).toLp (G j)
  let C := hg.toLp g
  have hab (j : ℕ) : ‖A j-B j‖^2 = ∫ x,‖F j x-G j x‖^2 ∂round n := by
    apply lp_norm_sq_eq_of_ae
    filter_upwards [(hF j).coeFn_toLp,(hG j).coeFn_toLp,Lp.coeFn_sub (A j) (B j)] with x hx hy hxy
    rw [hxy,Pi.sub_apply,hx,hy]
  have h₁ : Tendsto (fun j => ‖A j-B j‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt (x := (0:ℝ)) |>.tendsto.comp hFG
    simpa only [Function.comp_def,← hab,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh
  have h₂ : Tendsto B atTop (𝓝 C) := tendsto_toLp_of_norm_sq_difference hG hg hGg
  have h₃ := (tendsto_iff_norm_sub_tendsto_zero.mp h₂)
  have hh := h₁.add h₃
  rw [add_zero] at hh
  have h : Tendsto A atTop (𝓝 C) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun j => norm_nonneg _) (fun j => ?_)
    rw [show A j-C = (A j-B j)+(B j-C) by abel]
    exact norm_add_le _ _
  exact roundLp_sq_error_of_limit h (fun j => (hF j).coeFn_toLp) hg.coeFn_toLp

/-- The physical first-order graph is closed also for sequences whose
entries are already weak first-order pairs. -/
theorem volumeHOne_of_strong_weak_pairs {F : ℕ → Amb n → ℝ} {D : ℕ → Amb n → Amb n}
    {f : Amb n → ℝ} {d : Amb n → Amb n}
    (hFD : ∀ j, VolumeHOne (F j) (D j)) (hf : MemLp f 2 (round n)) (hd : MemLp d 2 (round n))
    (hMass : Tendsto (fun j => ∫ x,(F j x-f x)^2 ∂round n) atTop (𝓝 0))
    (hGrad : Tendsto (fun j => ∫ x,‖D j x-d x‖^2 ∂round n) atTop (𝓝 0)) :
    VolumeHOne f d := by
  let t := fun j : ℕ => 1/((j:ℝ)+1)
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hA (j : ℕ) : ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      (∫ x,(g x-F j x)^2 ∂round n) ≤ t j ∧
      (∫ x,‖gradS g x-D j x‖^2 ∂round n) ≤ t j := by
    obtain ⟨_,_,G,hG,hm,hg⟩ := hFD j
    have hh := (hm.eventually_lt_const (ht j)).and (hg.eventually_lt_const (ht j))
    obtain ⟨i,hi,hii⟩ := hh.exists
    exact ⟨G i,hG i,hi.le,hii.le⟩
  choose g hg hMm hD using hA
  have hT : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM : Tendsto (fun j => ∫ x,(g j x-F j x)^2 ∂round n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hMm
  have hG : Tendsto (fun j => ∫ x,‖gradS (g j) x-D j x‖^2 ∂round n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hD
  refine ⟨hf,hd,g,hg,?_,?_⟩
  · have hh := volume_sequence_patch (fun j => memLp_roundSupport (round_support n) (hg j).continuous)
      (fun j => (hFD j).1) hf (by simpa only [Real.norm_eq_abs,sq_abs] using hM)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  · exact volume_sequence_patch (fun j => memLp_roundSupport (round_support n) (contDiff_gradS (hg j)).continuous)
      (fun j => (hFD j).2.1) hd hG hGrad

theorem volumeHOne_zero_gradient (hn : 0 < n) {d : Amb n → Amb n}
    (h : VolumeHOne (0 : Amb n → ℝ) d) :
    d =ᵐ[round n] 0 := by
  let μ := round n
  have hJet := h
  obtain ⟨_,hd,F,hF,_,hG⟩ := h
  have hL (j : ℕ) : MemLp (gradS (F j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous
  let D := hd.toLp d
  let U := fun j => (hL j).toLp (gradS (F j))
  have hT : Tendsto U atTop (𝓝 D) := tendsto_toLp_of_norm_sq_difference hL hd hG
  have hI (j : ℕ) : ⟪D,U j⟫_ℝ = 0 := by
    have hh := volumeHOne_round_green hn hJet (hF j)
    have hZero : ∫ x,(0 : Amb n → ℝ) x*lapS (F j) x ∂μ = 0 := by simp
    rw [hZero,eq_comm,neg_eq_zero] at hh
    rw [L2.inner_def,← hh]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp,(hL j).coeFn_toLp] with x hx hy
    change ⟪D x,U j x⟫_ℝ = _
    rw [hx,hy]
  have hJ := (tendsto_const_nhds (x := D)).inner (𝕜 := ℝ) hT
  have hx : ⟪D,D⟫_ℝ = 0 :=
    tendsto_nhds_unique hJ (by simpa only [hI] using (tendsto_const_nhds (x := (0:ℝ))))
  have hZ : D = 0 := inner_self_eq_zero.mp hx
  have hD : D =ᵐ[μ] (0 : Amb n → Amb n) := by
    rw [hZ]
    exact Lp.coeFn_zero (E := Amb n) (p := 2) (μ := μ)
  exact hd.coeFn_toLp.symm.trans hD

end YauGap.Recovery
