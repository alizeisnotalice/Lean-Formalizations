module

public import Gap.Recovery.WeakHilbertJetMultipliers
public import Gap.Angular.BoundedSobolevApprox

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry Selection Moving InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

set_option maxHeartbeats 800000 in
/-- The product with a bounded weak cutoff preserves the genuine
Hilbert-valued sphere jet after a smooth bounded map with bounded
derivative. Each weak derivative is the actual two-term product rule. -/
theorem volumeFixedHilbertHOne_cutoff_comp
    {F : Amb n → H} {D : Amb n → Fin (n+2) → H} (hF : VolumeFixedHilbertHOne F D)
    {β : Amb n → ℝ} {dβ : Amb n → Amb n} (hβ : VolumeHOne β dβ)
    {M : ℝ} (hM : 0 ≤ M) (hMβ : ∀ᵐ x ∂round n,|β x| ≤ M)
    {Q : H → G} (hQ : ContDiff ℝ ∞ Q) {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ u,‖Q u‖ ≤ C) (hder : ∀ u,‖fderiv ℝ Q u‖ ≤ C) :
    VolumeFixedHilbertHOne (fun x => β x • Q (F x))
      (fun x i => β x • fderiv ℝ Q (F x) (D x i)+
        ⟪dβ x,EuclideanSpace.basisFun (Fin (n+2)) ℝ i⟫_ℝ • Q (F x)) := by
  obtain ⟨U,hU,hUF,_,hGrad⟩ := volumeFixedHilbertHOne_ae_smooth_jet hF
  obtain ⟨B,hBM,b,hb,hbB,hbβ,_,hbGrad⟩ := volumeHOne_bounded_approx hβ hM hMβ
  let μ := round n
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let V := fun j x => b j x • Q (U j x)
  let V₀ := fun x => β x • Q (F x)
  have hB : 0 ≤ B := hM.trans hBM
  have hV (j : ℕ) : ContDiff ℝ ∞ (V j) := (hb j).smul (hQ.comp (hU j))
  have hQ' : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv (by simp)
  have hV₀m : AEStronglyMeasurable V₀ μ :=
    hβ.1.aestronglyMeasurable.smul (hQ.continuous.comp_aestronglyMeasurable hF.1.aestronglyMeasurable)
  have hV₀b : ∀ᵐ x ∂μ,‖V₀ x‖ ≤ B*C := hMβ.mono fun x hx => by
    change ‖β x • Q (F x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hx.trans hBM) (hval _) (norm_nonneg _) hB
  have hVb (j : ℕ) (x : Amb n) : ‖V j x‖ ≤ B*C := by
    change ‖b j x • Q (U j x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hbB _ _) (hval _) (norm_nonneg _) hB
  have hV₀₂ : MemLp V₀ 2 μ := MemLp.of_bound hV₀m (B*C) hV₀b
  have hMass : Tendsto (fun j => ∫ x,‖V j x-V₀ x‖^2 ∂μ) atTop (𝓝 0) := by
    have hzero : (∫ _ : Amb n,(0:ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n => (2*B*C)^2)
      (Eventually.of_forall fun j => ((hV j).continuous.aestronglyMeasurable.sub hV₀m).norm.pow 2)
      (Eventually.of_forall fun j => hV₀b.mono fun x hx => ?_) (integrable_const _) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      linarith only [hVb j x,hx]
    · filter_upwards [hUF,hbβ] with x hx hbx
      have he : Tendsto (fun j => V j x) atTop (𝓝 (V₀ x)) :=
        hbx.smul (hQ.continuous.continuousAt.tendsto.comp hx)
      simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] using
        (he.sub_const (V₀ x)).norm.pow 2
  let A := fun j x => b j x • fderiv ℝ Q (U j x)
  let A₀ := fun x => β x • fderiv ℝ Q (F x)
  let J := ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := G)
  let N := fun j x => ContinuousLinearMap.toSpanSingleton ℝ (Q (U j x))
  let N₀ := fun x => ContinuousLinearMap.toSpanSingleton ℝ (Q (F x))
  have hA (j : ℕ) : AEStronglyMeasurable (A j) μ :=
    ((hb j).continuous.smul (hQ'.comp (hU j).continuous)).aestronglyMeasurable
  have hA₀ : AEStronglyMeasurable A₀ μ :=
    hβ.1.aestronglyMeasurable.smul (hQ'.comp_aestronglyMeasurable hF.1.aestronglyMeasurable)
  have hAb (j : ℕ) (x : Amb n) : ‖A j x‖ ≤ B*C := by
    change ‖b j x • fderiv ℝ Q (U j x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hbB _ _) (hder _) (norm_nonneg _) hB
  have hA₀b : ∀ᵐ x ∂μ,‖A₀ x‖ ≤ B*C := hMβ.mono fun x hx => by
    change ‖β x • fderiv ℝ Q (F x)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hx.trans hBM) (hder _) (norm_nonneg _) hB
  have hAc : ∀ᵐ x ∂μ,Tendsto (fun j => A j x) atTop (𝓝 (A₀ x)) := by
    filter_upwards [hbβ,hUF] with x hx hy
    exact hx.smul (hQ'.continuousAt.tendsto.comp hy)
  have hN (j : ℕ) : AEStronglyMeasurable (N j) μ :=
    (J.continuous.comp (hQ.continuous.comp (hU j).continuous)).aestronglyMeasurable
  have hN₀ : AEStronglyMeasurable N₀ μ :=
    (J.continuous.comp hQ.continuous).comp_aestronglyMeasurable hF.1.aestronglyMeasurable
  have hNb (j : ℕ) (x : Amb n) : ‖N j x‖ ≤ C := by
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (Q (U j x))‖ ≤ C
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact hval _
  have hN₀b (x : Amb n) : ‖N₀ x‖ ≤ C := by
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (Q (F x))‖ ≤ C
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact hval _
  have hNc : ∀ᵐ x ∂μ,Tendsto (fun j => N j x) atTop (𝓝 (N₀ x)) :=
    hUF.mono fun x hx => (J.continuous.comp hQ.continuous).continuousAt.tendsto.comp hx
  let vi := fun (i : Fin (n+2)) j x => fderiv ℝ (U j) x (proj x (e i))
  have hv (i : Fin (n+2)) (j : ℕ) : MemLp (vi i j) 2 μ :=
    memLp_roundSupport (round_support n) (((hU j).continuous_fderiv (by simp)).clm_apply
      (contDiff_proj.continuous.clm_apply continuous_const))
  have hdβj (j : ℕ) : MemLp (gradS (b j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hb j)).continuous
  have hdβlim := tendsto_toLp_of_norm_sq_difference hdβj hβ.2.1 hbGrad
  let dV := fun x i => A₀ x (D x i)+N₀ x ⟪dβ x,e i⟫_ℝ
  have hCols (i : Fin (n+2)) :
      MemLp (fun x => dV x i) 2 μ ∧
      Tendsto (fun j => ∫ x,‖fderiv ℝ (V j) x (proj x (e i))-dV x i‖^2 ∂μ) atTop (𝓝 0) := by
    let L : Amb n →L[ℝ] ℝ := innerSL ℝ (e i)
    let M₀ := L.compLpL 2 μ
    let w := fun j x => ⟪gradS (b j) x,e i⟫_ℝ
    let w₀ := fun x => ⟪dβ x,e i⟫_ℝ
    have hw (j : ℕ) : M₀ ((hdβj j).toLp (gradS (b j))) =ᵐ[μ] w j := by
      refine (L.coeFn_compLpL _).trans ((hdβj j).coeFn_toLp.mono fun x hx => ?_)
      simp only [hx,L,w,innerSL_apply_apply,real_inner_comm]
    have hw₀ : M₀ (hβ.2.1.toLp dβ) =ᵐ[μ] w₀ := by
      refine (L.coeFn_compLpL _).trans (hβ.2.1.coeFn_toLp.mono fun x hx => ?_)
      simp only [hx,L,w₀,innerSL_apply_apply,real_inner_comm]
    have hwl := roundLp_sq_error_of_limit (M₀.continuous.continuousAt.tendsto.comp hdβlim) hw hw₀
    obtain ⟨P,p,hPl,hP,hp⟩ := round_bounded_fiber_L2_limit A A₀ hA hA₀ (mul_nonneg hB hC)
      (fun j => ae_of_all _ (hAb j)) hA₀b hAc (hv i) (hF.2.1 i) (hGrad i)
    obtain ⟨R,r,hRl,hR,hr⟩ := round_bounded_fiber_L2_limit N N₀ hN hN₀ hC
      (fun j => ae_of_all _ (hNb j)) (ae_of_all _ hN₀b) hNc
      (fun j => (Lp.memLp _).ae_eq (hw j)) ((Lp.memLp _).ae_eq hw₀) hwl
    have hJ : p+r =ᵐ[μ] fun x => dV x i := by
      filter_upwards [Lp.coeFn_add p r,hp,hr] with x h₁ h₂ h₃
      rw [h₁,Pi.add_apply,h₂,h₃]
    have hJ' (j : ℕ) : P j+R j =ᵐ[μ] fun x => fderiv ℝ (V j) x (proj x (e i)) := by
      filter_upwards [Lp.coeFn_add (P j) (R j),hP j,hR j] with x h₁ h₂ h₃
      rw [h₁,Pi.add_apply,h₂,h₃]
      have he : fderiv ℝ (b j) x (proj x (e i)) = w j x := by
        change _ = ⟪gradS (b j) x,e i⟫_ℝ
        rw [gradS,proj_inner_swap,inner_gradient_left]
      have hDu := (((hQ.differentiable (by simp) (U j x)).hasFDerivAt).comp x
        ((hU j).differentiable (by simp) x).hasFDerivAt)
      have hDv := (((hb j).differentiable (by simp) x).hasFDerivAt.smul hDu).fderiv
      change _ = fderiv ℝ (b j • (Q ∘ U j)) x (proj x (e i))
      rw [hDv]
      change b j x • fderiv ℝ Q (U j x) (vi i j x)+w j x • Q (U j x) =
        b j x • fderiv ℝ Q (U j x) (vi i j x)+fderiv ℝ (b j) x (proj x (e i)) • Q (U j x)
      rw [he]
    exact ⟨(Lp.memLp _).ae_eq hJ,roundLp_sq_error_of_limit (hPl.add hRl) hJ' hJ⟩
  exact ⟨hV₀₂,fun i => (hCols i).1,V,hV,hMass,fun i => (hCols i).2⟩

end YauGap.Recovery
