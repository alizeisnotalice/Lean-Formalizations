module

public import Gap.Endpoint.ActualResidualJet
public import Gap.Endpoint.WeakGraphCurrentCost
public import Gap.Endpoint.ResidualCurrentProductCost
public import Gap.Recovery.AnnulusWeakDual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

set_option maxHeartbeats 700000 in
/-- The actual residual part of the current in (P:26). The two
derivatives have separate costs: the corrected graph tensor for
the derivative of the residual, and the positive heat budget
for the derivative of the multiplier. -/
theorem actual_second_marker_residual_current_bound {n : ℕ} (hn : 0 < n)
    {ρ w m : Amb n → ℝ} {A : Amb n → End n} {dw dm : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ B C t U : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hU : 0 ≤ U)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1)
    (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
    (hE : Integrable (fun x => ⟪A x (dm x),dm x⟫_ℝ) (weighted ρ))
    (hHeat : let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
      ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y-w y)^2) x ≤
        ENNReal.ofReal U)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hMul : (∫ x,‖dm x‖^2*‖Y x‖^2 ∂round n) ≤ C*roundFieldCost n t Y) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
    let y := (-δ) • F
    let e := roundH2Value F-w
    let de := roundH2Gradient F-dw
    let dp x := e x • dm x+m x • de x
    |Recovery.roundVectorPair n (Recovery.weakChargeCurrent ρ A dp) Y| ≤
      (Real.sqrt (2*(C+B^2))*‖roundGraphCorrectedTensor A h.2.1.continuous s y‖+
        s*B*Real.sqrt t*‖roundH2Gradient y‖+
        Real.sqrt (∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)*
          Real.sqrt (3*U/(1-Real.exp (-1))))*Real.sqrt (roundFieldCost n t Y) := by
  let μ := round n
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let de := roundH2Gradient F-dw
  let dp x := e x • dm x+m x • de x
  obtain ⟨he,heB,heq⟩ := actual_second_marker_residual_jet hn p h hs hδ W hW hw hwB
  have hWeighted : MemLp e 2 (weighted ρ) :=
    (he.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hD := weak_graph_current_multiplier_cost hn h hs.le ht hB hC y he heq hm hmB hY hTan hMul
  have hR := residual_current_product_cost hn p h hWeighted hm hE ht ht₁ hU hHeat hY hTan
  have hBound {v : Amb n → ℝ} {d : Amb n → Amb n} {K : ℝ}
      (hv : AEStronglyMeasurable v μ) (hd : MemLp d 2 μ)
      (hvK : ∀ᵐ x ∂μ, |v x| ≤ K) :
      Integrable (fun x => v x*⟪ρ x • A x (d x),Y x⟫_ℝ) μ := by
    have hdρ := Recovery.weak_current_memLp h p hd
    have hdd := memLp_round_bdd_smul hv hdρ hvK
    have hyy : MemLp Y 2 μ := memLp_roundSupport (round_support n) hY.continuous
    refine (L2.integrable_inner (𝕜 := ℝ)
      (hdd.toLp _) (hyy.toLp _)).congr ?_
    filter_upwards [hdd.coeFn_toLp,hyy.coeFn_toLp] with x hx hy
    rw [hx,hy]
    change ⟪v x • (ρ x • A x (d x)),Y x⟫_ℝ = _
    rw [real_inner_smul_left]
  have hIntR := hBound he.1.aestronglyMeasurable hm.2.1 heB
  have hIntD := hBound hm.1.aestronglyMeasurable he.2.1 hmB
  change |∫ x,⟪ρ x • A x (dp x),Y x⟫_ℝ ∂μ| ≤ _
  have hAdd : (∫ x,⟪ρ x • A x (dp x),Y x⟫_ℝ ∂μ) =
      (∫ x,e x*⟪ρ x • A x (dm x),Y x⟫_ℝ ∂μ) +
        ∫ x,m x*⟪ρ x • A x (de x),Y x⟫_ℝ ∂μ := by
    rw [← integral_add hIntR hIntD]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [dp,map_add,map_smul,smul_add,real_inner_smul_left,inner_add_left]
      ring
  have hR' : |∫ x,e x*⟪ρ x • A x (dm x),Y x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x,⟪A x (dm x),dm x⟫_ℝ ∂weighted ρ)*
        Real.sqrt ((3*U/(1-Real.exp (-1)))*roundFieldCost n t Y) := by
    have heq : (∫ x,e x*⟪ρ x • A x (dm x),Y x⟫_ℝ ∂μ) =
        ∫ x,(ρ x*e x)*⟪A x (dm x),Y x⟫_ℝ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change e x*⟪ρ x • A x (dm x),Y x⟫_ℝ = _
        rw [real_inner_smul_left]
        ring
    rw [heq]
    exact hR
  rw [hAdd]
  apply (abs_add_le _ _).trans
  refine (add_le_add hR' hD).trans_eq ?_
  have hβ : 0 ≤ 1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  rw [Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) hU) hβ)]
  ring

end YauGap.Endpoint
