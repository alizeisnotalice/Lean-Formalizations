module

public import Gap.Recovery.WeakRoundDivergence
public import Gap.Recovery.WeakDetectorGraph
public import Gap.Recovery.RadialDetectorHilbert

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

private theorem round_integral_inner_of_lp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Lp H 2 (round n)} {f g : Amb n → H}
    (hf : U =ᵐ[round n] f) (hg : V =ᵐ[round n] g) :
    ⟪U,V⟫_ℝ = ∫ x,⟪f x,g x⟫_ℝ ∂round n := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.and hg |>.mono fun x hx => by
    change ⟪U x,V x⟫_ℝ = ⟪f x,g x⟫_ℝ
    rw [hx.1,hx.2])

/-- Weak integration by parts for the actual radial detector in the
closed covariant tangent graph, with a closed scalar test. -/
theorem round_weak_radial_divergence_pair (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {ψ : Amb n → ℝ} {dψ Y : Amb n → Amb n} {Z : Amb n → TensorCoordinates n}
    (hψ : VolumeHOne ψ dψ) (hY : VolumeTangentVectorHOne Y Z) :
    (∫ x,ψ x*⟪Z x,Geometry.tensorCoordinates (fderiv ℝ (radialDetector a) (Y x))⟫_ℝ ∂round n) =
      -(∫ x,⟪dψ x,radialDetector a (Y x)⟫_ℝ ∂round n) := by
  obtain ⟨hY₂,hZ₂,U,hU,hTan,hMass,hGrad⟩ := hY
  let μ := round n
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let D := fun w : Amb n => J (fderiv ℝ (radialDetector a) w)
  let K := ‖J (ContinuousLinearMap.id ℝ (Amb n))‖+1
  let C := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (TensorCoordinates n)) (ContinuousLinearMap.id ℝ ℝ)
  let M := ‖C‖*K
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg C) hK
  have hDc : Continuous D := J.continuous.comp ((radialDetector_contDiff ha).continuous_fderiv (by simp))
  have hRad : Continuous (radialDetector a : Amb n → Amb n) := (radialDetector_contDiff ha).continuous
  have hU₂ (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  have hUL := tendsto_toLp_of_norm_sq_difference hU₂ hY₂ hMass
  obtain ⟨k,hk,hPoint⟩ := ((tendstoInMeasure_of_tendsto_Lp hUL).congr
    (fun j => (hU₂ j).coeFn_toLp) hY₂.coeFn_toLp).exists_seq_tendsto_ae
  let X := fun j x => U (k j) x
  let W := fun j x => J (covD (U (k j)) x)
  let A := fun j x => C (D (X j x))
  let B := fun x => C (D (Y x))
  have hW₂ (j : ℕ) : MemLp (W j) 2 μ :=
    memLp_roundSupport (round_support n) (J.continuous.comp (contDiff_covD (hU (k j))).continuous)
  have hWL := tendsto_toLp_of_norm_sq_difference hW₂ hZ₂ (hGrad.comp hk.tendsto_atTop)
  have hA (j : ℕ) : AEStronglyMeasurable (A j) μ :=
    (C.continuous.comp (hDc.comp (hU (k j)).continuous)).aestronglyMeasurable
  have hB : AEStronglyMeasurable B μ := (C.continuous.comp hDc).comp_aestronglyMeasurable hY₂.aestronglyMeasurable
  have hN (w : Amb n) : ‖C (D w)‖ ≤ M :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (radialDetector_fderiv_hilbert_bound ha w) (norm_nonneg _))
  have hAb (j : ℕ) : ∀ᵐ x ∂μ, ‖A j x‖ ≤ M := ae_of_all _ fun x => hN (X j x)
  have hBb : ∀ᵐ x ∂μ, ‖B x‖ ≤ M := ae_of_all _ fun x => hN (Y x)
  have hAB : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (B x)) :=
    hPoint.mono fun x hx => (C.continuous.comp hDc).continuousAt.tendsto.comp hx
  let P := hψ.1.toLp ψ
  let DP := hψ.2.1.toLp dψ
  let L j := lpFiber (A j) (hA j) M (hAb j) P
  let L₀ := lpFiber B hB M hBb P
  have hL : Tendsto L atTop (𝓝 L₀) :=
    tendsto_lpFiber A B hA hB hM hAb hBb hAB (fun _ => P) P tendsto_const_nhds
  have hLa (j : ℕ) : L j =ᵐ[μ] fun x => ψ x • D (X j x) := by
    filter_upwards [lpFiber_ae (A j) (hA j) M (hAb j) P,hψ.1.coeFn_toLp] with x hx hy
    change L j x = _
    rw [show L j x = A j x (P x) from hx,show P x = ψ x from hy]
    rfl
  have hLb : L₀ =ᵐ[μ] fun x => ψ x • D (Y x) := by
    filter_upwards [lpFiber_ae B hB M hBb P,hψ.1.coeFn_toLp] with x hx hy
    change L₀ x = _
    rw [show L₀ x = B x (P x) from hx,show P x = ψ x from hy]
    rfl
  let Q := fun j x => radialDetector a (X j x)
  let Q₀ := fun x => radialDetector a (Y x)
  have hQm (j : ℕ) : AEStronglyMeasurable (Q j) μ :=
    (hRad.comp (hU (k j)).continuous).aestronglyMeasurable
  have hQ₀m : AEStronglyMeasurable Q₀ μ := hRad.comp_aestronglyMeasurable hY₂.aestronglyMeasurable
  have hQ₂ (j : ℕ) : MemLp (Q j) 2 μ :=
    MemLp.of_bound (hQm j) (2*a) (ae_of_all _ fun x => radialDetector_norm_le ha (X j x))
  have hQ₀₂ : MemLp Q₀ 2 μ :=
    MemLp.of_bound hQ₀m (2*a) (ae_of_all _ fun x => radialDetector_norm_le ha (Y x))
  have hQDiff : Tendsto (fun j => ∫ x,‖Q j x-Q₀ x‖^2 ∂μ) atTop (𝓝 0) := by
    have hZero : (∫ _ : Amb n, (0:ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hZero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n => (4*a)^2)
      (Eventually.of_forall fun j => ((hQm j).sub hQ₀m).norm.pow 2) ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun j => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by
          have h₁ := radialDetector_norm_le ha (X j x)
          have h₂ := radialDetector_norm_le ha (Y x)
          linarith only [h₁,h₂])
    · exact hPoint.mono fun x hx => by
        have he := ((hRad.continuousAt.tendsto.comp hx).sub_const (Q₀ x)).norm.pow 2
        simpa only [Q,Q₀,Function.comp_def,X,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] using he
  have hQL := tendsto_toLp_of_norm_sq_difference hQ₂ hQ₀₂ hQDiff
  let E := fun j => ∫ x,ψ x*⟪W j x,D (X j x)⟫_ℝ ∂μ
  let E₀ := ∫ x,ψ x*⟪Z x,D (Y x)⟫_ℝ ∂μ
  let F := fun j => -(∫ x,⟪dψ x,Q j x⟫_ℝ ∂μ)
  let F₀ := -(∫ x,⟪dψ x,Q₀ x⟫_ℝ ∂μ)
  have hE : Tendsto E atTop (𝓝 E₀) := by
    have he := hWL.inner (𝕜 := ℝ) hL
    have hEq : (fun j => ⟪(hW₂ j).toLp (W j),L j⟫_ℝ) = E := funext fun j => by
      rw [round_integral_inner_of_lp (hW₂ j).coeFn_toLp (hLa j)]
      simp only [E,real_inner_smul_right,μ]
    rw [hEq,round_integral_inner_of_lp hZ₂.coeFn_toLp hLb] at he
    simpa only [E₀,real_inner_smul_right,μ] using he
  have hF : Tendsto F atTop (𝓝 F₀) := by
    have he := ((tendsto_const_nhds (x := DP)).inner (𝕜 := ℝ) hQL).neg
    have hEq : (fun j => -⟪DP,(hQ₂ j).toLp (Q j)⟫_ℝ) = F := funext fun j => by
      rw [round_integral_inner_of_lp hψ.2.1.coeFn_toLp (hQ₂ j).coeFn_toLp]
    rw [hEq,round_integral_inner_of_lp hψ.2.1.coeFn_toLp hQ₀₂.coeFn_toLp] at he
    exact he
  have hEq (j : ℕ) : E j = F j := by
    have hQT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪Q j x,x⟫_ℝ = 0 := by
      change ⟪(stoppedLength a ‖X j x‖/‖X j x‖) • X j x,x⟫_ℝ = 0
      rw [real_inner_smul_left,hTan (k j) x hx,mul_zero]
    have hQ := (radialDetector_contDiff ha).comp (hU (k j))
    have he := round_weak_divergence_pair hn hψ hQ hQT
    refine (integral_congr_ae ((round_support n).mono fun x hx => ?_)).trans he
    change ψ x*⟪J (covD (U (k j)) x),D (U (k j) x)⟫_ℝ = ψ x*divS (Q j) x
    rw [show ⟪J (covD (U (k j)) x),D (U (k j) x)⟫_ℝ = _ from radialDetector_trace_pair ha _ _]
    rw [show Q j = radialDetector a ∘ U (k j) from rfl]
    unfold divS
    rw [covD_radialDetector (hU (k j)) ha (hTan (k j) x hx)]
  exact tendsto_nhds_unique hE (hF.congr fun j => (hEq j).symm)

end YauGap.Recovery
