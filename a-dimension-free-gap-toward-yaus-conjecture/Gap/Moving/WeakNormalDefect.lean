module

public import Gap.Moving.WeightedGraphIdentities
public import Gap.Moving.ObstacleVolumeGreen
public import Gap.Geometry.HalfGraphTools

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit

set_option maxHeartbeats 1400000 in
/-- The exact nonnegative defect density from corrected Hessian remains
controlled in the full physical H² graph, with the original factor (2s). -/
theorem weighted_normal_defect_le {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) (y : RoundDomain n) :
    normalDefect ρ A (weightedH2X p h.1.continuous s y) ≤
      2*s*⟪weightedH2L p A h.2.1.continuous y,weightedH2X p h.1.continuous s y⟫_ℝ := by
  let τ := weighted ρ
  let X := weightedH2X p h.1.continuous s
  let L := weightedH2L p A h.2.1.continuous
  let η := fun x : Amb n => Real.sqrt (ρ x*(1-hsSq (complement A x)))
  have hηc : Continuous η := by
    have hC : Continuous (complement A) := continuous_proj.sub h.2.1.continuous
    have hH : Continuous (fun x => hsSq (complement A x)) :=
      ((LinearMap.continuous_of_finiteDimensional tensorCoordinates).comp hC).norm.pow 2
    exact Real.continuous_sqrt.comp (h.1.continuous.mul (continuous_const.sub hH))
  let D := roundMul h.2.2.1.2.1 η hηc
  have hMul (q : Lp ℝ 2 τ) : ‖D q‖^2 = normalDefect ρ A q := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,normalDefect,weighted_integral_eq_mul h]
    apply integral_congr_ae
    have hq := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (roundMul_ae h.2.2.1.2.1 hηc q)
    filter_upwards [hq,round_support n] with x hx hx₀
    change ρ x*(D q x*D q x) = _
    have hk : 0 ≤ ρ x*(1-hsSq (complement A x)) :=
      mul_nonneg (h.2.2.2 x hx₀).1.le
        (sub_nonneg.mpr (complement_hsSq_le_one hn hx₀ (h.2.2.2 x hx₀).2.1))
    rw [show D q x = η x*q x from hx]
    have he : (η x)^2 = ρ x*(1-hsSq (complement A x)) := Real.sq_sqrt hk
    calc
      _ = ρ x*q x^2*(η x)^2 := by ring
      _ = _ := by rw [he]; ring
  rw [← hMul]
  let K : Set (RoundDomain n) := {u | ‖D (X u)‖^2 ≤ 2*s*⟪L u,X u⟫_ℝ}
  change y ∈ K
  have hK : IsClosed K := isClosed_le ((D.continuous.comp X.continuous).norm.pow 2)
    ((L.continuous.inner X.continuous).const_mul (2*s))
  apply closure_minimal _ hK (smoothRoundH2_denseRange (round_support n) y)
  rintro _ ⟨f,rfl⟩
  have hf := SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  obtain ⟨g,hg,hG⟩ := exists_smooth_charge h s hf
  have he : X z =ᵐ[τ] g := by
    filter_upwards [weightedH2X_smooth_ae p h.1.continuous s hf,h.2.2.1.2.1] with x hx hx₀
    rw [show X z x = Xop s ρ f.val x from hx]
    unfold Xop
    rw [← neg_mul,← hG x hx₀,mul_comm (ρ x),mul_div_cancel_right₀ _ (h.2.2.2 x hx₀).1.ne']
  have hLX : ⟪L z,X z⟫_ℝ = mixedEnergy τ A f.val g := by
    rw [L2.inner_def,mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hg]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,he] with x h₁ h₂
    change X z x*L z x = _
    rw [show L z x = Lop A f.val x from h₁,h₂]
  have hDef : normalDefect ρ A (X z) = normalDefect ρ A g := by
    unfold normalDefect
    apply integral_congr_ae
    have he₀ : X z =ᵐ[round n] g := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) he
    exact he₀.mono fun x hx => by
      change (ρ x*X z x)^2*(1-hsSq (complement A x)) = (ρ x*g x)^2*(1-hsSq (complement A x))
      rw [hx]
  change ‖D (X z)‖^2 ≤ 2*s*⟪L z,X z⟫_ℝ
  rw [hMul,hDef,hLX]
  have hG₁ := corrected_square hn h hs hf hg hG
  have hG₂ := chargeCovariance_eq_gradient hn h hf hg hG
  have hG₃ : 0 ≤ ∫ x, hsSq (correctedTensor ρ A s f.val g x) ∂round n :=
    integral_nonneg fun _ => sq_nonneg _
  have hG₄ : 0 ≤ ∫ x, ‖gradS f.val x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  rw [hG₂] at hG₁
  nlinarith only [hG₁,hG₃,mul_nonneg (sq_nonneg s) hG₄]

/-- The correction charge entering the initial angle costs at most the
two original stress energies multiplied by the single scale (s). -/
theorem weighted_normal_defect_charge_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s K : ℝ} (hs : 0 < s) (y q : RoundDomain n)
    (hq : weightedH2Value p q = weightedH2X p h.1.continuous s y)
    (hK : ⟪weightedH2Value p y,weightedH2L p A h.2.1.continuous y⟫_ℝ +
      ⟪weightedH2Value p q,weightedH2L p A h.2.1.continuous q⟫_ℝ ≤ K) :
    normalDefect ρ A (weightedH2Value p q) ≤ s*K := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  have hP := (weighted_value_pair_nonneg hn p h hs.le (y-q)).1
  change 0 ≤ ⟪V (y-q), L (y-q)⟫_ℝ at hP
  rw [map_sub,map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at hP
  have hSym : ⟪L y,V q⟫_ℝ = ⟪L q,V y⟫_ℝ := weighted_graph_L_symm hn h p y q
  have hCross₁ : ⟪V y,L q⟫_ℝ = ⟪L y,V q⟫_ℝ :=
    (real_inner_comm (L q) (V y)).trans hSym.symm
  have hCross₂ : ⟪V q,L y⟫_ℝ = ⟪L y,V q⟫_ℝ := real_inner_comm (L y) (V q)
  change ⟪V y,L y⟫_ℝ+⟪V q,L q⟫_ℝ ≤ K at hK
  have hK' : 2*⟪L y,V q⟫_ℝ ≤ K := by
    linarith only [hP,hK,hCross₁,hCross₂]
  rw [hq]
  apply (weighted_normal_defect_le hn p h hs y).trans
  rw [← hq]
  calc
    _ = s*(2*⟪L y,V q⟫_ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK' hs.le

end YauGap.Moving
