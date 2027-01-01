module

public import Gap.Recovery.PerturbationWedge
public import Gap.Recovery.PositiveRankThreeTrace
public import Gap.Recovery.PerturbationCurrentExtraDual

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem wedgeRankThree_field_contDiff {d : Amb n → Amb n} {T : Amb n → End n}
    (hd : ContDiff ℝ ∞ d) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x => wedgeRankThree (d x) (T x)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  change ContDiff ℝ ∞ (fun x => wedgeTensor (d x) (T x) (e i) (e j) (e k))
  unfold wedgeTensor
  exact ((hd.inner ℝ contDiff_const).mul (contDiff_const.inner ℝ (hT.clm_apply contDiff_const))).sub
    ((hd.inner ℝ contDiff_const).mul (contDiff_const.inner ℝ (hT.clm_apply contDiff_const)))

/-- The extra curl term of the positive perturbation has the claimed
squared dual budget with the same single-time positive heat potential. -/
theorem actual_perturbation_curl_extra_dual (hn : 0 < n)
    {ρ V U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hU : ContDiff ℝ ∞ U) {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y)
    {s l q κ : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q) :
    let W := fun x => wedgeRankThree (gradS U x) (complement A x)
    let N := fun x => ⟪A x (gradS U x),gradS U x⟫_ℝ
    (∫ x, ⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ ∂round n)^2 ≤
      2*κ^2*(s*q/(1-Real.exp (-1)))*(∫ x,V x*N x ∂weighted ρ)*
        (∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n) := by
  let W := fun x => wedgeRankThree (gradS U x) (complement A x)
  let N := fun x => ⟪A x (gradS U x),gradS U x⟫_ℝ
  let τ := weighted ρ
  let E := ∫ x, V x*N x ∂τ
  let T := ∫ x, V x*‖Y x‖^2 ∂τ
  let Q := ∫ x,l⁻¹*‖Y x‖^2+rankThreeLieEnergy Y x ∂round n
  let D := s*q/(1-Real.exp (-1))
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  have hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n := h.2.2.1.2.1
  have hu := contDiff_gradS hU
  have hN : Continuous N := (h.2.1.continuous.clm_apply hu.continuous).inner hu.continuous
  have hW : ContDiff ℝ ∞ W := wedgeRankThree_field_contDiff hu (contDiff_proj.sub h.2.1)
  have hN₀ : ∀ᵐ x ∂τ, 0 ≤ N x := hτ.mono fun x hx => (h.2.2.2 x hx).2.1.2.2.1 _
  have hCS := weighted_positive_extra_pair_sq τ hτ hV hN hW.continuous hY.continuous
    (hτ.mono hVpos) hN₀ (m := 2) (by norm_num) hκ (hτ.mono fun x hx =>
      wedgeRankThree_complement_normSq_le hn hx (proj_tangent hn hx (gradient U x)) (h.2.2.2 x hx).2.1)
  change (∫ x, κ*V x*⟪W x,Y x⟫_ℝ ∂τ)^2 ≤ 2*κ^2*E*T at hCS
  rw [weighted_integral_eq_mul h (fun x => κ*V x*⟪W x,Y x⟫_ℝ)] at hCS
  have hEq : (∫ x,⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ ∂round n) =
      ∫ x,ρ x*(κ*V x*⟪W x,Y x⟫_ℝ) ∂round n := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪(ρ x*κ*V x) • W x,Y x⟫_ℝ = _
      rw [real_inner_smul_left]
      ring
  have hρPos := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hTrace := actual_round_weighted_positive_trace_rankThree hn h.1.continuous hV hY hl
    (mul_nonneg hs.le hq) hρPos ((round_support n).mono hVpos) hFirst
  have hTrace' : T ≤ D*Q := by simpa only [T,D,Q,mul_comm (V _)] using hTrace
  have hE : 0 ≤ E := integral_nonneg_of_ae ((hτ.and hN₀).mono fun x hx => mul_nonneg (hVpos x hx.1) hx.2)
  change _ ≤ 2*κ^2*D*E*Q
  rw [hEq]
  exact hCS.trans ((mul_le_mul_of_nonneg_left hTrace' (show 0 ≤ 2*κ^2*E by positivity)).trans_eq (by ring))

end YauGap.Recovery
