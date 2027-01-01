module

public import Gap.Recovery.VolumeHOneClosed
public import Gap.Angular.WeakSmoothComposition

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private def nearZeroCap (r v : ℝ) : ℝ :=
  r*sobolevIdentityCap 0 (v/r)

private theorem nearZeroCap_smooth (r : ℝ) : ContDiff ℝ ∞ (nearZeroCap r) :=
  contDiff_const.mul ((sobolevIdentityCap_smooth 0).comp (contDiff_id.div_const r))

private theorem nearZeroCap_zero {r v : ℝ} (hr : 0 < r) (hv : 2*r < |v|) :
    nearZeroCap r v = 0 := by
  by_cases h : 0 ≤ v
  · rw [abs_of_nonneg h] at hv
    have he : 1 ≤ v/r-1 := by
      have hv' := (lt_div_iff₀ hr).2 hv
      linarith
    simp [nearZeroCap,sobolevIdentityCap,Real.smoothTransition.one_of_one_le he]
  · rw [abs_of_neg (lt_of_not_ge h)] at hv
    have he : 1 ≤ -(v/r)-1 := by
      have hv' := (lt_div_iff₀ hr).2 hv
      rw [neg_div] at hv'
      linarith
    simp [nearZeroCap,sobolevIdentityCap,Real.smoothTransition.one_of_one_le he]

private theorem nearZeroCap_compactSupport {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (nearZeroCap r) := by
  apply (isCompact_Icc (a := -(2*r)) (b := 2*r)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro z hz
  by_contra h
  have h' : ¬ |z| ≤ 2*r := by
    intro hh
    exact h (abs_le.mp hh)
  exact hz (nearZeroCap_zero hr (lt_of_not_ge h'))

private theorem nearZeroCap_deriv {r v : ℝ} (hr : 0 < r) :
    deriv (nearZeroCap r) v = deriv (sobolevIdentityCap 0) (v/r) := by
  have hg : HasDerivAt (fun z => z/r) (1/r) v := (hasDerivAt_id v).div_const r
  have hφ := (((sobolevIdentityCap_smooth 0).differentiable (by simp) (v/r)).hasDerivAt.comp v hg).const_mul r
  have hh := hφ.deriv
  change deriv (nearZeroCap r) v = r*(deriv (sobolevIdentityCap 0) (v/r)*(1/r)) at hh
  rw [hh]
  field_simp

private theorem nearZeroCap_deriv_zero {r v : ℝ} (hr : 0 < r) (hv : 2*r < |v|) :
    deriv (nearZeroCap r) v = 0 := by
  have he : nearZeroCap r =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hv] with z hz
    exact nearZeroCap_zero hr hz
  rw [he.deriv_eq,deriv_const]

/-- Every weak volume H¹ derivative vanishes on its zero level set.
The proof uses shrinking smooth identity caps and the physical closed
gradient graph. -/
theorem volumeHOne_gradient_zero_on_value_zero (hn : 0 < n) {v : Amb n → ℝ}
    {dv : Amb n → Amb n} (h : VolumeHOne v dv) (hm : Measurable v) :
    ∀ᵐ x ∂round n, v x = 0 → dv x = 0 := by
  let area := round n
  let r := fun j : ℕ => 1/((j:ℝ)+1)
  let P := fun j => nearZeroCap (r j)
  let Z := fun x : Amb n => if v x = 0 then (1:ℝ) else 0
  let d := fun x => Z x • dv x
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrL : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hP (j : ℕ) := nearZeroCap_smooth (r j)
  have hSupport (j : ℕ) := nearZeroCap_compactSupport (hr j)
  have hPb (j : ℕ) : Continuous (deriv (P j)) :=
    (show ContDiff ℝ ((∞:ℕ∞ω)+1) (P j) by simpa using hP j).deriv'.continuous
  let C := sobolevIdentityCap 0
  have hC := sobolevIdentityCap_smooth 0
  have hCd : Continuous (deriv C) :=
    (show ContDiff ℝ ((∞:ℕ∞ω)+1) C by simpa using hC).deriv'.continuous
  obtain ⟨M,hM,hMbd⟩ := exists_abs_bound_of_compact_support hC.continuous (sobolevIdentityCap_support 0)
  obtain ⟨B,hB,hBbd⟩ := exists_abs_bound_of_compact_support hCd (sobolevIdentityCap_support 0).deriv
  let B₁ := max B 1
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (le_max_right _ _)
  have hDF (j : ℕ) : VolumeHOne (fun x => P j (v x)) (fun x => deriv (P j) (v x) • dv x) :=
    volumeHOne_comp_smooth_compact h (hP j) (hSupport j)
  have hZm : Measurable Z := measurable_const.ite (measurableSet_eq_fun hm measurable_const) measurable_const
  have hZb (x : Amb n) : |Z x| ≤ B₁ := by
    by_cases hx : v x = 0
    · simp [Z,hx,B₁]
    · simpa [Z,hx] using hB₁
  have hd : MemLp d 2 area :=
    memLp_round_bdd_smul hZm.aestronglyMeasurable h.2.1 (ae_of_all _ hZb)
  have he (j : ℕ) (x : Amb n) : |deriv (P j) (v x)| ≤ B₁ :=
    (by rw [nearZeroCap_deriv (hr j)]; exact (hBbd _).trans (le_max_left _ _))
  have hZ (x : Amb n) : Tendsto (fun j => deriv (P j) (v x)) atTop (𝓝 (Z x)) := by
    by_cases hx : v x = 0
    · have hh (j : ℕ) : deriv (P j) (v x) = 1 := by
        rw [nearZeroCap_deriv (hr j),hx,zero_div]
        exact (sobolevIdentityCap_agree (by simp : |(0:ℝ)| ≤ 0)).2
      have heq : (fun j => deriv (P j) (v x)) = fun _ : ℕ => (1:ℝ) := funext hh
      rw [heq,show Z x = 1 by simp [Z,hx]]
      exact tendsto_const_nhds
    · have hL := (hrL.const_mul (2:ℝ))
      rw [mul_zero] at hL
      have hNear := hL.eventually_lt_const (abs_pos.mpr hx)
      have hEq : (fun j => deriv (P j) (v x)) =ᶠ[atTop] (fun _ => 0) :=
        hNear.mono fun j hj => nearZeroCap_deriv_zero (hr j) hj
      simpa only [Z,hx,ite_false] using (tendsto_const_nhds (x := (0:ℝ))).congr' hEq.symm
  have hGrad := strongLTwo_smul_convergence
    (fun j => (hPb j).comp_aestronglyMeasurable h.1.aestronglyMeasurable)
    hZm.aestronglyMeasurable hB₁ (fun j => ae_of_all _ (he j)) (ae_of_all _ hZb) (ae_of_all _ hZ)
    (fun _ => h.2.1) h.2.1 (by simp)
  have hVal : Tendsto (fun j => ∫ x,(P j (v x)-(0:ℝ))^2 ∂area) atTop (𝓝 0) := by
    have hLim := (hrL.mul_const M).pow 2
    simp only [zero_mul,zero_pow (by decide : 2 ≠ 0)] at hLim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
    rw [show (r j*M)^2 = (∫ _ : Amb n,(r j*M)^2 ∂area) by simp]
    simp only [sub_zero]
    apply integral_mono ((hDF j).1.integrable_sq) (integrable_const _)
    intro x
    have hh : |P j (v x)| ≤ r j*M := by
      change |r j*C (v x/r j)| ≤ _
      rw [abs_mul,abs_of_pos (hr j)]
      exact mul_le_mul_of_nonneg_left (hMbd _) (hr j).le
    simpa only [sub_zero,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hZero : VolumeHOne (0:Amb n → ℝ) d :=
    volumeHOne_of_strong_weak_pairs hDF (memLp_const (0:ℝ)) hd hVal hGrad
  filter_upwards [volumeHOne_zero_gradient hn hZero] with x hx hv
  change d x = 0 at hx
  simpa only [d,Z,hv,ite_true,one_smul] using hx

end YauGap.Recovery
