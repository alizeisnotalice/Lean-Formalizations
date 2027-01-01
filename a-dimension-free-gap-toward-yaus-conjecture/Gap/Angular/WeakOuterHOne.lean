module

public import Gap.Angular.RoundFirstWeakChain
public import Gap.Moving.LpFiberConvergence
public import Gap.Selection.SelectionTargets

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Limit

variable {n : ℕ}

private theorem varying_lipschitz_tendsto {φ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {L : NNReal}
    (hLip : ∀ j, LipschitzWith L (φ j)) {a : ℕ → ℝ} {b : ℝ}
    (ha : Tendsto a atTop (𝓝 b)) (hφ : Tendsto (fun j ↦ φ j b) atTop (𝓝 (f b))) :
    Tendsto (fun j ↦ φ j (a j)) atTop (𝓝 (f b)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha hφ ⊢
  have hU := (ha.const_mul (L : ℝ)).add hφ
  simp only [mul_zero,zero_add] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ ↦ dist_nonneg) ?_
  intro j
  exact (dist_triangle _ (φ j b) _).trans
    (add_le_add_left ((hLip j).dist_le_mul (a j) b) _)

private theorem sq_integral_error_from_Lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℕ → Lp E 2 (round n)} {G : Lp E 2 (round n)}
    {f : ℕ → Amb n → E} {g : Amb n → E}
    (hF : Tendsto F atTop (𝓝 G)) (hf : ∀ j, F j =ᵐ[round n] f j) (hg : G =ᵐ[round n] g) :
    Tendsto (fun j ↦ ∫ x, ‖f j x-g x‖^2 ∂round n) atTop (𝓝 0) := by
  have he (j : ℕ) : F j-G =ᵐ[round n] fun x ↦ f j x-g x := by
    filter_upwards [Lp.coeFn_sub (F j) G,hf j,hg] with x hx hx₁ hx₂
    simp only [hx,Pi.sub_apply,hx₁,hx₂]
  have hEq (j : ℕ) : ‖F j-G‖^2 = ∫ x, ‖f j x-g x‖^2 ∂round n :=
    lp_norm_sq_eq_of_ae _ _ (he j)
  simpa only [hEq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    ((hF.sub (tendsto_const_nhds (x := G))).norm.pow 2)

/-- A bounded C² scalar composition of the actual round H² graph
has genuine strongly approximable volume Sobolev value and gradient. -/
theorem roundVolumeHOne_capped_comp (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    VolumeHOne (fun x ↦ φ (roundH2Value u x))
      (fun x ↦ deriv φ (roundH2Value u x) • roundH2Gradient u x) := by
  let μ := round n
  let U : RoundDomain n →L[ℝ] Lp ℝ 2 μ := roundH2Value
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 μ := roundH2Gradient
  let lift (f : SmoothSphereTests n) := smoothRoundH2 μ (round_support n) f.val (SmoothSphereTests.smooth f)
  obtain ⟨z,hz,hZ⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hz
  have hLift : Tendsto (lift ∘ f) atTop (𝓝 u) := hZ.congr fun j ↦ (hf j).symm
  have hData := U.continuous.continuousAt.tendsto.comp hLift
  obtain ⟨k,hk,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hData).exists_seq_tendsto_ae
  let f' := f ∘ k
  let z' := lift ∘ f'
  have hSeq : Tendsto z' atTop (𝓝 u) := hLift.comp hk.tendsto_atTop
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun j ↦ U (z' j) x) atTop (𝓝 (U u x)) := hPoint
  have hGrad := G.continuous.continuousAt.tendsto.comp hSeq
  have hφd : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B₀,hb₀,hbφ₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hφC
  obtain ⟨B₁,_,hbφ₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφC.deriv
  obtain ⟨B₂,_,hbφ₂⟩ := exists_abs_bound_of_compact_support hφd.continuous_deriv_one hφC.deriv.deriv
  let M := max B₀ (max B₁ B₂)
  have hM : 0 ≤ M := hb₀.trans (le_max_left _ _)
  let L : NNReal := ⟨M,hM⟩
  have hM₀ (a : ℝ) : |φ a| ≤ M := (hbφ₀ a).trans (le_max_left _ _)
  have hM₁ (a : ℝ) : |deriv φ a| ≤ M := (hbφ₁ a).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨φs,hS,hB,hLim⟩ := exists_smooth_scalar_twojet_approx hφC hφ hM₀ hM₁
    (fun a ↦ (hbφ₂ a).trans ((le_max_right _ _).trans (le_max_right B₀ (max B₁ B₂))))
  have hSd (j : ℕ) : ContDiff ℝ ∞ (deriv (φs j)) :=
    (show ContDiff ℝ ((∞ : ℕ∞ω)+1) (φs j) by simpa using hS j).deriv'
  have hLip (j : ℕ) : LipschitzWith L (φs j) :=
    lipschitzWith_of_nnNorm_deriv_le ((hS j).differentiable (by simp)) (fun a ↦ (hB j a).2.1)
  have hLipD (j : ℕ) : LipschitzWith L (deriv (φs j)) :=
    lipschitzWith_of_nnNorm_deriv_le ((hSd j).differentiable (by simp)) (fun a ↦ (hB j a).2.2)
  have hVal (j : ℕ) : U (z' j) =ᵐ[μ] (f' j).val :=
    (memLp_roundSupport (round_support n) (SmoothSphereTests.smooth (f' j)).continuous).coeFn_toLp
  have hDer (j : ℕ) : G (z' j) =ᵐ[μ] gradS (f' j).val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS (SmoothSphereTests.smooth (f' j))).continuous).coeFn_toLp
  have hConv0 : ∀ᵐ x ∂μ, Tendsto (fun j ↦ φs j (U (z' j) x)) atTop (𝓝 (φ (U u x))) :=
    hAE.mono fun x hx ↦ varying_lipschitz_tendsto hLip hx (hLim (U u x)).1
  have hConv1 : ∀ᵐ x ∂μ, Tendsto (fun j ↦ deriv (φs j) (U (z' j) x)) atTop (𝓝 (deriv φ (U u x))) :=
    hAE.mono fun x hx ↦ varying_lipschitz_tendsto hLipD hx (hLim (U u x)).2.1
  let w x := φ (U u x)
  let dw x := deriv φ (U u x) • G u x
  let F j := φs j ∘ (f' j).val
  have hF (j : ℕ) : ContDiff ℝ ∞ (F j) := (hS j).comp (SmoothSphereTests.smooth (f' j))
  have hW : MemLp w 2 μ := MemLp.of_bound (hφ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U u)))
    M (Eventually.of_forall fun x ↦ hM₀ (U u x))
  have hWF (j : ℕ) : MemLp (F j) 2 μ := memLp_roundSupport (round_support n) (hF j).continuous
  let wL := hW.toLp w
  let fL j := (hWF j).toLp (F j)
  have hwLp : wL =ᵐ[μ] w := hW.coeFn_toLp
  have hfLp (j : ℕ) : fL j =ᵐ[μ] F j := (hWF j).coeFn_toLp
  have hDom : MemLp (fun _ : Amb n ↦ M) 2 μ := memLp_const M
  let mL := hDom.toLp (fun _ ↦ M)
  have hmLp : mL =ᵐ[μ] fun _ ↦ M := hDom.coeFn_toLp
  have hFLim : Tendsto fL atTop (𝓝 wL) := by
    apply tendsto_Lp2_of_ae_domination (d := mL)
    · intro j
      filter_upwards [hfLp j,hmLp] with x hx hy
      change ‖fL j x‖ ≤ ‖mL x‖
      rw [hx,hy,Real.norm_of_nonneg hM,Real.norm_eq_abs]
      exact (hB j ((f' j).val x)).1
    · have hAEall : ∀ᵐ x ∂μ, ∀ j, fL j x = φs j (U (z' j) x) :=
        ae_all_iff.mpr fun j ↦ by
          filter_upwards [hfLp j,hVal j] with x hx hy
          change fL j x = φs j (U (z' j) x)
          rw [hx,hy]
          rfl
      filter_upwards [hConv0,hwLp,hAEall] with x hx hW hS'
      simpa only [hS',hW] using hx
  let B := ContinuousLinearMap.id ℝ (Amb n)
  let A j x := (deriv (φs j) (U (z' j) x)) • B
  let A₀ x := (deriv φ (U u x)) • B
  have hAm (j : ℕ) : AEStronglyMeasurable (A j) μ :=
    ((hSd j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U (z' j)))).smul
      aestronglyMeasurable_const
  have hAm₀ : AEStronglyMeasurable A₀ μ :=
    (hφd.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U u))).smul aestronglyMeasurable_const
  have hBound (j : ℕ) : ∀ᵐ x ∂μ, ‖A j x‖ ≤ M := Eventually.of_forall fun x ↦ by
    simp only [A,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      ((mul_one _).le.trans (hB j _).2.1)
  have hBound₀ : ∀ᵐ x ∂μ, ‖A₀ x‖ ≤ M := Eventually.of_forall fun x ↦ by
    simp only [A₀,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      ((mul_one _).le.trans (hM₁ _))
  have hConvA : ∀ᵐ x ∂μ, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)) :=
    hConv1.mono fun x hx ↦ hx.smul tendsto_const_nhds
  let dF j := lpFiber (A j) (hAm j) M (hBound j) (G (z' j))
  let dG := lpFiber A₀ hAm₀ M hBound₀ (G u)
  have hdFLim : Tendsto dF atTop (𝓝 dG) :=
    tendsto_lpFiber A A₀ hAm hAm₀ hM hBound hBound₀ hConvA _ _ hGrad
  have hdF (j : ℕ) : dF j =ᵐ[μ] gradS (F j) := by
    filter_upwards [lpFiber_ae (A j) (hAm j) M (hBound j) (G (z' j)),hVal j,hDer j] with x hx hy hz
    have hChain := congrFun (round_gradient_chain ((SmoothSphereTests.smooth (f' j)).differentiable (by simp))
      ((hS j).differentiable (by simp))) x
    rw [hx]
    change (deriv (φs j) (U (z' j) x)) • G (z' j) x = _
    rw [hy,hz]
    exact hChain.symm
  have hdG : dG =ᵐ[μ] dw := lpFiber_ae A₀ hAm₀ M hBound₀ (G u)
  refine ⟨hW,(memLp_congr_ae hdG).mp (Lp.memLp dG),F,hF,?_,sq_integral_error_from_Lp hdFLim hdF hdG⟩
  simpa only [Real.norm_eq_abs,sq_abs] using sq_integral_error_from_Lp hFLim hfLp hwLp

end YauGap.Geometry
