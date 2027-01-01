module

public import Gap.Geometry.WeakAngularVolumeJet
public import Gap.Moving.UniformJetProduct

/-! # Representatives of the actual angular sources on the weak volume graph -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint YauGap.Moving
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem fiber_rep {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Amb n → E →L[ℝ] F} (hK : Continuous K) {U : Lp E 2 (round n)} {u : Amb n → E}
    (hu : U =ᵐ[round n] u) : roundContinuousFiber K hK U =ᵐ[round n] fun x => K x (u x) :=
  (roundContinuousFiber_ae K hK U).trans (hu.mono fun x hx => congrArg (K x) hx)

def angularWeakGradient (ρ g : Amb n → ℝ) (d : Amb n → Amb n) (x : Amb n) : Amb n :=
  ρ x • d x+g x • gradS ρ x

def angularWeakCurl (ρ g : Amb n → ℝ) (A : Amb n → End n) (d : Amb n → Amb n) (x : Amb n) : RankThree n :=
  (ρ x*g x) • roundCurlRankThree (complement A) x+
    wedgeRankThree (angularWeakGradient ρ g d x) (complement A x)

set_option maxHeartbeats 800000 in
theorem angularVolumeJet_representatives (h : SmoothPair ρ A) {j : AngularVolumeJet n}
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : j.1 =ᵐ[round n] g) (hd : j.2 =ᵐ[round n] d) :
    (angularScalarSource h j =ᵐ[round n] ρ*g) ∧
    (angularGradientSource h j =ᵐ[round n] angularWeakGradient ρ g d) ∧
    (angularTensorSource h j =ᵐ[round n] fun x => tensorCoordinates (normalChargeTensor ρ A g x)) ∧
    (angularCurrentSource h j =ᵐ[round n] fun x => ρ x • A x (d x)) ∧
    (angularCurlSource h j =ᵐ[round n] angularWeakCurl ρ g A d) := by
  have hS₀ : Continuous (angularScalarFiber ρ) :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := ℝ)).continuous.comp h.1.continuous
  have hD₀ : Continuous (angularGradientFiber ρ) := h.1.continuous.smul continuous_const
  have hV₀ : Continuous (angularValueFiber ρ) :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := Amb n)).continuous.comp (contDiff_gradS h.1).continuous
  have hT₀ : Continuous (angularTensorFiber ρ A) :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
      (h.1.continuous.smul ((tensorCoordinatesCLM n).continuous.comp (continuous_complement h.2.1.continuous)))
  have hR₀ : Continuous (angularCurrentFiber ρ A) := h.1.continuous.smul h.2.1.continuous
  have hC₀ : Continuous (angularCurlValueFiber A) :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := RankThree n)).continuous.comp
      (roundCurlRankThree_contDiff (contDiff_proj.sub h.2.1)).continuous
  have hW₀ : Continuous (fun x => wedgeFirstCLM (complement A x)) :=
    wedgeFirstCLM_continuous.comp (continuous_complement h.2.1.continuous)
  have hG : angularScalarSource h j =ᵐ[round n] ρ*g := by
    unfold angularScalarSource
    refine (fiber_rep hS₀ hg).mono fun x hx => ?_
    rw [hx]
    change g x*ρ x = ρ x*g x
    exact mul_comm _ _
  have hD : angularGradientSource h j =ᵐ[round n] angularWeakGradient ρ g d := by
    unfold angularGradientSource
    let U := roundContinuousFiber (angularGradientFiber ρ) (h.1.continuous.smul continuous_const) j.2
    let W := roundContinuousFiber (angularValueFiber ρ)
      ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := Amb n)).continuous.comp
        (contDiff_gradS h.1).continuous) j.1
    change (U+W : Lp (Amb n) 2 (round n)) =ᵐ[round n] _
    filter_upwards [Lp.coeFn_add U W,show U =ᵐ[round n] _ from fiber_rep hD₀ hd,
      show W =ᵐ[round n] _ from fiber_rep hV₀ hg] with x hx hy hz
    exact hx.trans (congrArg₂ (·+·) hy hz)
  refine ⟨hG,hD,?_,?_,?_⟩
  · unfold angularTensorSource
    refine (fiber_rep hT₀ hg).mono fun x hx => ?_
    rw [hx]
    change g x • (ρ x • tensorCoordinates (complement A x)) = tensorCoordinates ((ρ x*g x) • complement A x)
    rw [smul_smul,mul_comm, map_smul]
  · unfold angularCurrentSource
    exact fiber_rep hR₀ hd
  · unfold angularCurlSource
    let U := roundContinuousFiber (angularCurlValueFiber A)
      ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := RankThree n)).continuous.comp
        (roundCurlRankThree_contDiff (contDiff_proj.sub h.2.1)).continuous) (angularScalarSource h j)
    let W := roundContinuousFiber (fun x => wedgeFirstCLM (complement A x))
      (wedgeFirstCLM_continuous.comp (continuous_complement h.2.1.continuous)) (angularGradientSource h j)
    change (U+W : Lp (RankThree n) 2 (round n)) =ᵐ[round n] _
    filter_upwards [Lp.coeFn_add U W,show U =ᵐ[round n] _ from fiber_rep hC₀ hG,
      show W =ᵐ[round n] _ from fiber_rep hW₀ hD] with x hx hy hz
    exact hx.trans (congrArg₂ (·+·) hy hz)

theorem angularWeakGradient_smooth (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) (x : Amb n) :
    angularWeakGradient ρ g (gradS g) x = gradS (ρ*g) x := by
  exact (congrFun (gradS_mul_differentiable (h.1.differentiable (by simp)) (hg.differentiable (by simp))) x).symm

theorem angularWeakCurl_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    angularWeakCurl ρ g A (gradS g) x = roundCurlRankThree (normalChargeTensor ρ A g) x := by
  let B := complement A
  have hT : TangentRoundTensor B := by
    intro y hy
    have hA := (h.2.2.2 y hy).2.1
    constructor
    · change proj y y-A y y = 0
      rw [proj_position_zero hn hy,hA.1,sub_zero]
    · intro u
      change ⟪proj y u-A y u,y⟫_ℝ = 0
      rw [inner_sub_left,proj_tangent hn hy,hA.2.1 u y,hA.1,inner_zero_right,sub_self]
  let T : SmoothSymTangentTensorFields n := ⟨B,contDiff_proj.sub h.2.1,hT,
    fun y hy u v => (real_inner_comm _ _).trans (complement_symmetric (h.2.2.2 y hy).2.1 v u)⟩
  have hf : ContDiff ℝ ∞ (ρ*g) := h.1.mul hg
  have hp := roundCurlRankThree_smooth_product hn hf T hx
  change roundCurlRankThree (normalChargeTensor ρ A g) x =
    (ρ x*g x) • roundCurlRankThree B x+wedgeRankThree (gradS (ρ*g) x) (B x) at hp
  unfold angularWeakCurl
  rw [angularWeakGradient_smooth h hg]
  exact hp.symm

end YauGap.Geometry
