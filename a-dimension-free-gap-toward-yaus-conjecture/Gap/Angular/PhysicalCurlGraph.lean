module

public import Gap.Angular.WeakCurlProductClosed
public import Gap.Recovery.HessianCurl

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def wedgeFirstCLM (T : End n) : Amb n →L[ℝ] RankThree n :=
  (wedgeTensorFirstLinear T).toContinuousLinearMap

theorem wedgeFirstCLM_continuous : Continuous (wedgeFirstCLM (n := n)) := by
  apply continuous_clm_apply.mpr
  intro u
  exact continuous_wedgeRankThree.comp (continuous_const.prodMk continuous_id)

theorem round_hessS_rankThreeCurl (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundCurlRankThree (hessS f) x = (-(n:ℝ)⁻¹) • wedgeRankThree (gradS f x) (proj x) := by
  ext ⟨i,j,k⟩
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a := e i
  let b := e j
  let c := e k
  have he : (wedgeRankThree (gradS f x) (proj x)).ofLp (i,j,k) =
      wedgeTensor (gradS f x) (proj x) a b c := rfl
  change (roundCurlRankThree (hessS f) x).ofLp (i,j,k) =
    (-(n:ℝ)⁻¹)* (wedgeRankThree (gradS f x) (proj x)).ofLp (i,j,k)
  rw [← rankThreePair_e,roundCurlRankThree_pair,he]
  have h := round_hessS_curl_apply hn hf hx a b c
  have hab (u : Amb n) : ⟪c,proj x u⟫_ℝ = ⟪u,proj x c⟫_ℝ :=
    (proj_inner_swap x c u).symm.trans (real_inner_comm _ _)
  rw [hab b,hab a] at h
  unfold wedgeTensor
  linarith only [h]

def roundHessianCurlLp (y : RoundDomain n) : Lp (RankThree n) 2 (round n) :=
  (-(n:ℝ)⁻¹) • roundContinuousFiber (fun x : Amb n ↦ wedgeFirstCLM (proj x))
    (wedgeFirstCLM_continuous.comp continuous_proj) (roundH2Gradient y)

theorem roundHessianCurlLp_ae (y : RoundDomain n) :
    roundHessianCurlLp y =ᵐ[round n]
      fun x ↦ (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x) := by
  let C (x : Amb n) := wedgeFirstCLM (proj x)
  let hC := wedgeFirstCLM_continuous.comp (continuous_proj (n := n))
  let V := roundContinuousFiber C hC (roundH2Gradient y)
  filter_upwards [Lp.coeFn_smul (-(n:ℝ)⁻¹) V,roundContinuousFiber_ae C hC (roundH2Gradient y)] with x hx hy
  change ((-(n:ℝ)⁻¹) • V) x = _
  rw [hx,Pi.smul_apply,hy]
  rfl

theorem roundHessianCurlLp_continuous : Continuous (roundHessianCurlLp (n := n)) := by
  let C := roundContinuousFiber (fun x : Amb n ↦ wedgeFirstCLM (proj x))
    (wedgeFirstCLM_continuous.comp continuous_proj)
  change Continuous (fun y : RoundDomain n ↦ (-(n:ℝ)⁻¹) • C (roundH2Gradient y))
  exact ((C.continuous.comp roundH2Gradient.continuous).const_smul (-(n:ℝ)⁻¹))

theorem roundHessianCurlLp_smooth_eq (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundHessianCurlLp (smoothRoundH2 (round n) (round_support n) f hf) =
      smoothTensorCurlToLp (smoothHessTensor hn hf) := by
  let y := smoothRoundH2 (round n) (round_support n) f hf
  have hGrad : roundH2Gradient y =ᵐ[round n] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  apply Lp.ext
  filter_upwards [roundHessianCurlLp_ae y,smoothTensorCurlToLp_ae (smoothHessTensor hn hf),hGrad,
    round_support n] with x hx hy hz hr
  change roundHessianCurlLp y x = smoothTensorCurlToLp (smoothHessTensor hn hf) x
  rw [hx,hy,hz]
  exact (round_hessS_rankThreeCurl hn hf hr).symm

def roundScalarCurlColumn (T : SmoothSymTangentTensorFields n) (x : Amb n) :
    ℝ →L[ℝ] RankThree n :=
  ContinuousLinearMap.toSpanSingleton ℝ (roundCurlRankThree T.val x)

theorem roundScalarCurlColumn_continuous (T : SmoothSymTangentTensorFields n) :
    Continuous (roundScalarCurlColumn T) :=
  (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := RankThree n)).continuous.comp
    (roundCurlRankThree_contDiff (smoothSymTangent T).1).continuous

def roundProductCurlLp (T : SmoothSymTangentTensorFields n)
    (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) : Lp (RankThree n) 2 (round n) :=
  roundContinuousFiber (roundScalarCurlColumn T) (roundScalarCurlColumn_continuous T) u +
    roundContinuousFiber (fun x ↦ wedgeFirstCLM (T.val x))
      (wedgeFirstCLM_continuous.comp (smoothSymTangent T).1.continuous) du

theorem roundProductCurlLp_ae (T : SmoothSymTangentTensorFields n)
    (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) :
    roundProductCurlLp T u du =ᵐ[round n] fun x ↦
      u x • roundCurlRankThree T.val x+wedgeRankThree (du x) (T.val x) := by
  let A := roundScalarCurlColumn T
  let hA := roundScalarCurlColumn_continuous T
  let B x := wedgeFirstCLM (T.val x)
  let hB := wedgeFirstCLM_continuous.comp (smoothSymTangent T).1.continuous
  filter_upwards [Lp.coeFn_add (roundContinuousFiber A hA u) (roundContinuousFiber B hB du),
    roundContinuousFiber_ae A hA u,roundContinuousFiber_ae B hB du] with x hx hy hz
  change (roundContinuousFiber A hA u+roundContinuousFiber B hB du) x = _
  rw [hx,Pi.add_apply,hy,hz]
  rfl

theorem roundProductCurlLp_smooth_eq (hn : 0 < n) (T : SmoothSymTangentTensorFields n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundProductCurlLp T ((memLp_roundSupport (round_support n) hf.continuous).toLp f)
      ((memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).toLp (gradS f)) =
        smoothTensorCurlToLp (smoothTensorScalarMul hf T) := by
  have hV : MemLp f 2 (round n) := memLp_roundSupport (round_support n) hf.continuous
  have hG : MemLp (gradS f) 2 (round n) := memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous
  let V := hV.toLp f
  let G := hG.toLp (gradS f)
  apply Lp.ext
  filter_upwards [roundProductCurlLp_ae T V G,hV.coeFn_toLp,hG.coeFn_toLp,
    smoothTensorCurlToLp_ae (smoothTensorScalarMul hf T),round_support n] with x hx hy hz hw hS
  change roundProductCurlLp T V G x = smoothTensorCurlToLp (smoothTensorScalarMul hf T) x
  rw [hx,hw,show V x=f x from hy,show G x=gradS f x from hz]
  exact (roundCurlRankThree_smooth_product hn hf T hS).symm

end YauGap.Geometry
