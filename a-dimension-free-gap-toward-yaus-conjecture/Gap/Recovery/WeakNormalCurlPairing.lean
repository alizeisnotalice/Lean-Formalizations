module

public import Gap.Recovery.WeakNormalCurlApproximation
public import Gap.Geometry.CommonWeakCurlLoad
public import Gap.Angular.WeakWedgePairConvergence

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The strong rank-three curl representative used at a single time is
the very same distribution as the original weak normal charge in the
localized tensor estimates. -/
theorem weakAnnulusNormalCurl_pair (hn : 0 < n) {ρ g : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) {dg : Amb n → Amb n}
    (hg : VolumeHOne g dg) (Y : Amb n → RankThree n) :
    let K := weakAnnulusNormalCurl hn h (hg.1.toLp g) (hg.2.1.toLp dg)
    roundRankThreePair n K Y = ∫ x,normalTensorSobolevPair ρ g A dg Y x ∂round n := by
  intro K
  let T₀ := smoothComplementTensor hn h
  let T := smoothTensorScalarMul h.1 T₀
  let G := hg.1.toLp g
  let D := hg.2.1.toLp dg
  have hK : K =ᵐ[round n] fun x => G x • roundCurlRankThree T.val x+wedgeRankThree (D x) (T.val x) :=
    roundProductCurlLp_ae T G D
  unfold roundRankThreePair
  apply integral_congr_ae
  filter_upwards [hK,hg.1.coeFn_toLp,hg.2.1.coeFn_toLp,round_support n] with x hx hgx hdx hxS
  change ⟪K x,Y x⟫_ℝ = _
  rw [hx,show G x=g x from hgx,show D x=dg x from hdx]
  have hC := roundCurlRankThree_smooth_product hn h.1 T₀ hxS
  change roundCurlRankThree T.val x = ρ x • roundCurlRankThree (complement A) x+
    wedgeRankThree (gradS ρ x) (complement A x) at hC
  have hw : wedgeRankThree (dg x) (T.val x) = ρ x • wedgeRankThree (dg x) (complement A x) :=
    (wedgeTensorSecondLinear (dg x)).map_smul (ρ x) (complement A x)
  rw [hC,hw]
  unfold normalTensorSobolevPair
  rw [real_inner_comm _ (Y x),wedgeTestVector_pair]
  change _ = _ + ⟪Y x,(wedgeTensorFirstLinear (complement A x)) (ρ x • dg x+g x • gradS ρ x)⟫_ℝ
  rw [map_add,map_smul,map_smul]
  have he (p : Amb n) : wedgeTensorFirstLinear (complement A x) p = wedgeRankThree p (complement A x) := rfl
  simp only [he,real_inner_smul_right,real_inner_smul_left,inner_add_right,inner_add_left]
  rw [real_inner_comm (wedgeRankThree (gradS ρ x) (complement A x)) (Y x),
    real_inner_comm (wedgeRankThree (dg x) (complement A x)) (Y x)]
  ring

end YauGap.Recovery
