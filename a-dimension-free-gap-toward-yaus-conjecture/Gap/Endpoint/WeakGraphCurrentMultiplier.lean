module

public import Gap.Endpoint.WeakGraphCurrent
public import Gap.Endpoint.ProjectionPairing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ}

def jetRankOne (b : Amb n) : Amb n →L[ℝ] TensorCoordinates n :=
  (tensorCoordinatesCLM n).comp
    (((StrongDual.smulRightL ℝ (Amb n) (Amb n)).flip b).comp (innerSL ℝ))

theorem continuous_jetRankOne : Continuous (jetRankOne (n := n)) := by
  apply continuous_clm_apply.mpr
  intro a
  exact (tensorCoordinatesCLM n).continuous.comp
    (StrongDual.smulRightL ℝ (Amb n) (Amb n) (innerSL ℝ a)).continuous

/-- Testing the actual weak corrected current with a bounded
first-order multiplier gives the exact differentiated product in
the tensor term. Both first jets retain the same stress. -/
theorem weak_graph_current_multiplier {ρ e m : Amb n → ℝ} {A : Amb n → End n}
    {de dm : Amb n → Amb n} (hn : 0 < n) (h : SmoothPair ρ A)
    (s : ℝ) (y : RoundDomain n) (he : VolumeHOne e de)
    (heq : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x)
    (hm : VolumeHOne m dm) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, m x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂round n) =
      (∫ x, ⟪roundGraphCorrectedTensor A h.2.1.continuous s y x,
        Geometry.tensorCoordinates
          ((innerSL ℝ (dm x)).smulRight (Y x)+m x • covD Y x)⟫_ℝ ∂round n)+
      s*(∫ x, m x*⟪roundH2Gradient y x,Y x⟫_ℝ ∂round n) := by
  let μ := round n
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
  let P x := proj x (Y x)
  let R x := jetRankOne (P x)
  let T x := ContinuousLinearMap.toSpanSingleton ℝ (Geometry.tensorCoordinates (covD Y x))
  let J x := ContinuousLinearMap.toSpanSingleton ℝ (Y x)
  let D x := ((innerSL ℝ (Y x)).comp (ρ x • A x))
  have hR : Continuous R := continuous_jetRankOne.comp (continuous_proj.clm_apply hY.continuous)
  have hT : Continuous T :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
      ((tensorCoordinatesCLM n).continuous.comp (contDiff_covD hY).continuous)
  have hJ : Continuous J := (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := Amb n)).continuous.comp hY.continuous
  have hD : Continuous D := (((innerSL ℝ).continuous.comp hY.continuous).clm_comp
    (h.1.continuous.smul h.2.1.continuous))
  let R₁ := roundContinuousFiber R hR
  let T₁ := roundContinuousFiber T hT
  let J₁ := roundContinuousFiber J hJ
  let A₁ := roundContinuousFiber D hD (he.2.1.toLp de)
  let G := roundH2Gradient y
  have hA₁ : A₁ =ᵐ[μ] fun x => ⟪ρ x • A x (de x),Y x⟫_ℝ := by
    filter_upwards [roundContinuousFiber_ae D hD (he.2.1.toLp de),he.2.1.coeFn_toLp]
      with x hx hdx
    change A₁ x = _
    rw [hx,show (he.2.1.toLp de) x=de x from hdx]
    change ⟪Y x,ρ x • A x (de x)⟫_ℝ = _
    exact real_inner_comm _ _
  have hP (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : P x=Y x := by
    unfold P
    rw [proj_apply,real_inner_comm (Y x) x,hTan x hx,zero_smul,smul_zero,sub_zero]
  have hTest {u : Amb n → ℝ} {du : Amb n → Amb n}
      {a : Lp ℝ 2 μ} {d : Lp (Amb n) 2 μ} (hu : a =ᵐ[μ] u) (hd : d =ᵐ[μ] du) :
      (⟪A₁,a⟫_ℝ = ∫ x,u x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂μ) ∧
      (⟪Z,R₁ d+T₁ a⟫_ℝ =
        ∫ x,⟪Z x,Geometry.tensorCoordinates ((innerSL ℝ (du x)).smulRight (Y x)+u x • covD Y x)⟫_ℝ ∂μ) ∧
      (⟪G,J₁ a⟫_ℝ = ∫ x,u x*⟪G x,Y x⟫_ℝ ∂μ) := by
    refine ⟨?_,?_,?_⟩
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hA₁,hu] with x hx hy
      change a x*A₁ x = _
      rw [hx,hy]
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add (R₁ d) (T₁ a),roundContinuousFiber_ae R hR d,
        roundContinuousFiber_ae T hT a,hu,hd,round_support n] with x hx hR₁ hT₁ ha hd hxS
      rw [hx,Pi.add_apply,show R₁ d x = _ from hR₁,show T₁ a x = _ from hT₁,ha,hd,map_add,map_smul]
      change ⟪Z x,Geometry.tensorCoordinates ((innerSL ℝ (du x)).smulRight (P x))+
        u x • Geometry.tensorCoordinates (covD Y x)⟫_ℝ = _
      rw [hP x hxS]
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [roundContinuousFiber_ae J hJ a,hu] with x hx ha
      change ⟪G x,J₁ a x⟫_ℝ = _
      rw [hx,ha]
      exact real_inner_smul_right _ _ _
  obtain ⟨hML,hDML,u,hu,huL,huD⟩ := hm
  let mL := hML.toLp m
  let dmL := hDML.toLp dm
  have hU₂ (j : ℕ) : MemLp (u j) 2 μ := memLp_roundSupport (round_support n) (hu j).continuous
  have hDU₂ (j : ℕ) : MemLp (gradS (u j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hu j)).continuous
  let U j := (hU₂ j).toLp (u j)
  let DU j := (hDU₂ j).toLp (gradS (u j))
  have hU : Tendsto U atTop (𝓝 mL) := tendsto_toLp_of_norm_sq_difference hU₂ hML
    (by simpa only [Real.norm_eq_abs,sq_abs] using huL)
  have hDU : Tendsto DU atTop (𝓝 dmL) := tendsto_toLp_of_norm_sq_difference hDU₂ hDML huD
  have hLeft := (tendsto_const_nhds (x := A₁)).inner (𝕜 := ℝ) hU
  have hTlim := (R₁.continuous.continuousAt.tendsto.comp hDU).add
    (T₁.continuous.continuousAt.tendsto.comp hU)
  have hJlim := J₁.continuous.continuousAt.tendsto.comp hU
  have hRight := ((tendsto_const_nhds (x := Z)).inner (𝕜 := ℝ) hTlim).add
    (((tendsto_const_nhds (x := G)).inner (𝕜 := ℝ) hJlim).const_mul s)
  have hLocal (j : ℕ) : ⟪A₁,U j⟫_ℝ =
      ⟪Z,R₁ (DU j)+T₁ (U j)⟫_ℝ+s*⟪G,J₁ (U j)⟫_ℝ := by
    obtain ⟨hA',hT',hG'⟩ := hTest (hU₂ j).coeFn_toLp (hDU₂ j).coeFn_toLp
    rw [hA',hT',hG']
    let V x := u j x • Y x
    have hV : ContDiff ℝ ∞ V := (hu j).smul hY
    have hVT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪V x,x⟫_ℝ = 0 := by
      unfold V
      rw [real_inner_smul_left,hTan x hx,mul_zero]
    have hh := weak_round_graph_current hn h s y he heq hV hVT
    have hCv : ∀ᵐ x ∂μ, covD V x =
        (innerSL ℝ (gradS (u j) x)).smulRight (Y x)+u j x • covD Y x := by
      filter_upwards [round_support n] with x hx
      unfold V
      rw [round_covariant_derivative_multiplier (hu j) hY,show proj x (Y x)=Y x from hP x hx]
    rw [integral_congr_ae (Eventually.of_forall fun _ => real_inner_smul_right _ _ _),
      integral_congr_ae (hCv.mono fun x hx =>
        congrArg (fun c : End n => ⟪Z x,Geometry.tensorCoordinates c⟫_ℝ) hx),
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_smul_right _ _ _)] at hh
    exact hh
  have heq' := tendsto_nhds_unique hLeft (hRight.congr fun j => (hLocal j).symm)
  obtain ⟨hA',hT',hG'⟩ := hTest hML.coeFn_toLp hDML.coeFn_toLp
  rwa [hA',hT',hG'] at heq'

end YauGap.Endpoint
