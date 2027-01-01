module

public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Recovery.RoundPrimitiveGraphMap
public import Gap.Recovery.AnnulusWeakConvergence

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection Recovery
open scoped ENNReal Topology ContDiff InnerProductSpace

/-- The literal common-test half-defect transfer for a sequence of
weak physical H¹ test functions. Smooth approximants are chosen for
each input after its weak test is fixed. Only their errors use
fixed-input equivalence of the volume and stress norms. -/
theorem selected_weak_defect_pair_vanishes (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C)
    (v : ∀ i, Amb (I i).dim → ℝ) (dv : ∀ i, Amb (I i).dim → Amb (I i).dim)
    (hV : ∀ i, VolumeHOne (v i) (dv i)) {M : ℝ}
    (hE : ∀ i, (∫ x,⟪(I i).A x (dv i x),dv i x⟫_ℝ ∂weighted (I i).ρ) ≤ M)
    (hMass : Tendsto (fun i => massSq (weighted (I i).ρ) (v i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x,⟪(I i).A x (gradS (r.a i) x),dv i x⟫_ℝ ∂weighted (I i).ρ)
      atTop (𝓝 0) := by
  let E i := ∫ x,⟪(I i).A x (gradS (r.a i) x),dv i x⟫_ℝ ∂weighted (I i).ρ
  let ε (i : ℕ) := 1/((i:ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hExists (i : ℕ) : ∃ f : Amb (I i).dim → ℝ, ContDiff ℝ ∞ f ∧
      energy (weighted (I i).ρ) (I i).A f ≤ M+1 ∧
      |massSq (weighted (I i).ρ) f-massSq (weighted (I i).ρ) (v i)| < ε i ∧
      |mixedEnergy (weighted (I i).ρ) (I i).A (r.a i) f-E i| < ε i := by
    let n := (I i).dim
    let h := (I i).pair
    let τ := weighted (I i).ρ
    obtain ⟨D⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
    obtain ⟨hv,hd,f,hf,hM,hG⟩ := hV i
    have hfm (k : ℕ) : MemLp (f k) 2 (round n) :=
      memLp_roundSupport (round_support n) (hf k).continuous
    have hfd (k : ℕ) : MemLp (gradS (f k)) 2 (round n) :=
      memLp_roundSupport (round_support n) (contDiff_gradS (hf k)).continuous
    have hfτ (k : ℕ) : MemLp (f k) 2 τ := (hfm k).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
    have hvτ : MemLp (v i) 2 τ := hv.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
    have hMl := sq_integral_tendsto_weighted D hfm hv (by simpa only [Real.norm_eq_abs,sq_abs] using hM)
    have hLp := tendsto_toLp_of_norm_sq_difference hfτ hvτ hMl
    have hmass (k : ℕ) :
        ‖(hfτ k).toLp (f k)‖^2 = massSq τ (f k) := by
      simpa only [massSq,Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ _ (hfτ k).coeFn_toLp
    have hmV : ‖hvτ.toLp (v i)‖^2 = massSq τ (v i) := by
      simpa only [massSq,Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ _ hvτ.coeFn_toLp
    have hmLim : Tendsto (fun k => massSq τ (f k)) atTop (𝓝 (massSq τ (v i))) := by
      simpa only [hmass,hmV] using hLp.norm.pow 2
    have hEn := weak_stress_gradient_energy_convergence h D hfd hd hG
    have hEqEn (k : ℕ) :
        (∫ x,⟪(I i).A x (gradS (f k) x),gradS (f k) x⟫_ℝ ∂τ) =
          energy τ (I i).A (f k) := intrinsic_grad h _ _
    have hEL : ∀ᶠ k in atTop, energy τ (I i).A (f k) < M+1 := by
      exact ((hEn.congr hEqEn).eventually_lt_const ((hE i).trans_lt (by linarith))).mono fun _ hx => hx
    have haLp : MemLp (gradS (r.a i)) 2 (round n) :=
      memLp_roundSupport (round_support n) (contDiff_gradS (r.smooth i).2.1).continuous
    have hZero : Tendsto (fun _ : ℕ => ∫ x,‖gradS (r.a i) x-gradS (r.a i) x‖^2 ∂round n) atTop (𝓝 0) := by
      simp
    have heLim := weak_stress_gradient_pair_convergence h D (fun _ => haLp) haLp hfd hd hZero hG
    have hEq (k : ℕ) :
        (∫ x,⟪(I i).A x (gradS (r.a i) x),gradS (f k) x⟫_ℝ ∂τ) =
          mixedEnergy τ (I i).A (r.a i) (f k) := intrinsic_grad h _ _
    have hClose := ((Metric.tendsto_nhds.mp hmLim) _ (hε i)).and
      ((Metric.tendsto_nhds.mp (heLim.congr hEq)) _ (hε i))
    obtain ⟨k,hk,hk₁,hk₂⟩ := (hEL.and hClose).exists
    exact ⟨f k,hf k,hk.le,by simpa only [Real.dist_eq] using hk₁,
      by simpa only [Real.dist_eq,E] using hk₂⟩
  choose f hf hFE hFM hFP using hExists
  have hMass' : Tendsto (fun i => massSq (weighted (I i).ρ) (f i)) atTop (𝓝 0) := by
    have hDiff : Tendsto (fun i => massSq (weighted (I i).ρ) (f i)-massSq (weighted (I i).ρ) (v i))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => by simpa only [Real.norm_eq_abs] using (hFM i).le) hεlim)
    simpa only [sub_add_cancel,zero_add] using hDiff.add hMass
  have hD (i : ℕ) : defectFormValue (weighted (I i).ρ) (I i).A (r.a i) =
      energy (weighted (I i).ρ) (I i).A (r.a i)-variance (weighted (I i).ρ) (r.a i)/2 := by
    unfold defectFormValue
    ring
  have hDL := (selected_response_defects_tendsto I r).2.1.congr hD
  have hDim (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
  have hMd (i : ℕ) : massSq (weighted (I i).ρ) (r.a i) ≤ (1:ℝ)^2 := by
    rw [r.unit_mass,one_pow]
  have hPair := mixed_energy_vanishes_for_small_test_mass (fun i => (I i).dim) hDim
    (fun i => (I i).ρ) (fun i => (I i).A) (fun i => (I i).pair) r.a f
    (fun i => (r.smooth i).2.1) hf zero_le_one hDL hFE hMd hMass'
  have hDiff : Tendsto (fun i => mixedEnergy (weighted (I i).ρ) (I i).A (r.a i) (f i)-E i)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => by simpa only [Real.norm_eq_abs] using (hFP i).le) hεlim)
  have hRes := hPair.sub hDiff
  have hEq (i : ℕ) : mixedEnergy (weighted (I i).ρ) (I i).A (r.a i) (f i)-
      (mixedEnergy (weighted (I i).ρ) (I i).A (r.a i) (f i)-E i)=E i := by ring
  simpa only [hEq,sub_zero] using hRes

end YauGap.Endpoint
