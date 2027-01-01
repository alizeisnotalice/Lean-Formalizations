module
public import GapChallenge.Shards.Part03
public import Gap.Geometry.VolumeDualExtension
public import Gap.Selection.LocalizedHeatEnergyODE
public import Gap.Core.Smoothing.Parameters
public import Gap.Selection.RankThreeHeatJet
public import Gap.Selection.HeatPrimitiveMixedDerivative
public import Gap.Geometry.RankThreeHeatAdjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Gap.Selection.RotationTensorHeatJet
public import Gap.Selection.LocalizedHeatPlateau
public import Gap.Selection.LocalizedHeatOptimize
public import Gap.Selection.RankThreePrimitiveGreen
public import Gap.Selection.LocalizedActualScale
public import Gap.Selection.ActualBandSmoothMask
public import Gap.Selection.HeatBandGaussian
public import Gap.Selection.ActualMovingScaleMeasurable
public import Gap.Selection.ActualDyadicPartition
public import Gap.Selection.LocalizedHeatBandSum
public import Gap.Selection.MovingHeatLevel
public import Gap.Selection.DenseHilbertDual


/- Original independently audited shadow block: GapChallenge.Geometry.WeakLocalTensorSum -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

def RoundSymmetric (W : Amb n → End n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ

abbrev SmoothSymTangentTensorFields (n : ℕ) : Submodule ℝ (Amb n → End n) where
  carrier := {V | ContDiff ℝ ∞ V ∧ TangentRoundTensor V ∧ RoundSymmetric V}
  add_mem' := by
    intro U V hU hV
    rcases hU with ⟨hUc,hUt,hUs⟩
    rcases hV with ⟨hVc,hVt,hVs⟩
    refine ⟨hUc.add hVc,?_,?_⟩
    · intro x hx
      refine ⟨?_,?_⟩
      · change U x x+V x x = 0
        rw [(hUt x hx).1,(hVt x hx).1,zero_add]
      · intro y
        change ⟪U x y+V x y,x⟫_ℝ = 0
        rw [inner_add_left,(hUt x hx).2 y,(hVt x hx).2 y,zero_add]
    · intro x hx u v
      change ⟪u,U x v+V x v⟫_ℝ = ⟪v,U x u+V x u⟫_ℝ
      rw [inner_add_right,inner_add_right,hUs x hx u v,hVs x hx u v]
  zero_mem' := by
    refine ⟨contDiff_const,?_,?_⟩
    · intro x hx
      exact ⟨rfl,fun _ => inner_zero_left _⟩
    · intro x hx u v
      change ⟪u,0⟫_ℝ = ⟪v,0⟫_ℝ
      simp only [inner_zero_right]
  smul_mem' := by
    intro a V hV
    rcases hV with ⟨hVc,hVt,hVs⟩
    refine ⟨hVc.const_smul a,?_,?_⟩
    · intro x hx
      refine ⟨?_,?_⟩
      · change a • V x x = 0
        rw [(hVt x hx).1,smul_zero]
      · intro y
        change ⟪a • V x y,x⟫_ℝ = 0
        rw [real_inner_smul_left,(hVt x hx).2 y,mul_zero]
    · intro x hx u v
      change ⟪u,a • V x v⟫_ℝ = ⟪v,a • V x u⟫_ℝ
      rw [real_inner_smul_right,real_inner_smul_right,hVs x hx u v]

theorem smoothSymTangent (W : SmoothSymTangentTensorFields n) :
    ContDiff ℝ ∞ W.val ∧ TangentRoundTensor W.val ∧ RoundSymmetric W.val := W.property

theorem smoothSymTangent_memLp (W : SmoothSymTangentTensorFields n) :
    MemLp (fun x => tensorCoordinates (W.val x)) 2 (round n) := by
  let T : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  exact memLp_roundSupport (round_support n) (T.continuous.comp (smoothSymTangent W).1.continuous)

def smoothSymTangentToLp (W : SmoothSymTangentTensorFields n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  (smoothSymTangent_memLp W).toLp (fun x => tensorCoordinates (W.val x))

theorem smoothSymTangentToLp_ae (W : SmoothSymTangentTensorFields n) :
    smoothSymTangentToLp W =ᵐ[round n] fun x => tensorCoordinates (W.val x) :=
  MemLp.coeFn_toLp (smoothSymTangent_memLp W)

def smoothSymTangentToLpLinear (n : ℕ) : SmoothSymTangentTensorFields n →ₗ[ℝ] Lp (TensorCoordinates n) 2 (round n) where
  toFun := smoothSymTangentToLp
  map_add' := by
    intro U W
    apply Lp.ext
    filter_upwards [smoothSymTangentToLp_ae U,smoothSymTangentToLp_ae W,
      smoothSymTangentToLp_ae (U+W),Lp.coeFn_add (smoothSymTangentToLp U) (smoothSymTangentToLp W)]
      with x hu hw hsum hcoe
    change smoothSymTangentToLp (U+W) x = (smoothSymTangentToLp U+smoothSymTangentToLp W) x
    rw [hsum,hcoe]
    change tensorCoordinates (U.val x+W.val x) = smoothSymTangentToLp U x+smoothSymTangentToLp W x
    rw [map_add,hu,hw]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [smoothSymTangentToLp_ae U,smoothSymTangentToLp_ae (a • U),
      Lp.coeFn_smul a (smoothSymTangentToLp U)] with x hu hAu hc
    change smoothSymTangentToLp (a • U) x = (a • smoothSymTangentToLp U) x
    rw [hAu,hc]
    change tensorCoordinates (a • U.val x) = a • smoothSymTangentToLp U x
    rw [map_smul,hu]

theorem smoothSymTangentToLp_normSq (W : SmoothSymTangentTensorFields n) :
    ‖smoothSymTangentToLp W‖^2 = ∫ x, hsSq (W.val x) ∂round n := by
  rw [hilbert_Lp_normSq]
  exact integral_congr_ae ((smoothSymTangentToLp_ae W).mono fun x hx => by
    change ‖smoothSymTangentToLp W x‖^2 = hsSq (W.val x)
    rw [hx]
    rfl)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Selection.LocalizedHeatWeightedJets -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {n : ℕ}
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem round_normSq_derivative {F G : ℝ → Amb n → V}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    {t : ℝ} (ht : 0 < t)
    (hD : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => F s x) (G r x) r) :
    HasDerivAt (fun r => ∫ x, ‖F r x‖^2 ∂round n)
      (2*(∫ x, ⟪F t x,G t x⟫_ℝ ∂round n)) t := by
  let Z r x := 2 * ⟪F r x,G r x⟫_ℝ
  let I := Icc (t/2) (2*t)
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht]) (by linarith only [ht])
  have hS : IsCompact S := by
    simpa only [S,Metric.sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hc : Continuous (Function.uncurry Z) := (hF.inner hG).const_mul _
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hc.continuousOn
  have hFs (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hGs : Continuous (Z t) := hc.comp (continuous_const.prodMk continuous_id)
  have hTune : ∀ᵐ x ∂round n, ∀ r ∈ I, HasDerivAt (fun s => ‖F s x‖^2) (Z r x) r := by
    filter_upwards [round_support n] with x hx
    intro r hr
    have hr0 : 0 < r := (half_pos ht).trans_le hr.1
    simpa only [Z,real_inner_comm] using (hD r hr0 x hx).norm_sq
  have hBd : ∀ᵐ x ∂round n, ∀ r ∈ I, ‖Z r x‖ ≤ B :=
    (round_support n).mono fun x hx r hr => hB (r,x) ⟨hr,hx⟩
  have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.of_forall fun r => ((hFs r).norm.pow 2).aestronglyMeasurable)
    ((Smoothing.round_param n).integrable ((hFs t).norm.pow 2)) hGs.aestronglyMeasurable
    hBd (integrable_const B) hTune
  exact hDiff.2.congr_deriv (integral_const_mul 2 _)

theorem round_weight_cross_bound {F : Amb n → V} {G B : Amb n → W}
    (hF : Continuous F) (hG : Continuous G) (hB : Continuous B) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hBnd : ∀ x, ‖x‖ = Real.sqrt n → ‖B x‖ ≤ Λ*‖F x‖) :
    |∫ x, ⟪G x,B x⟫_ℝ ∂round n| ≤
      Λ * Real.sqrt (∫ x, ‖F x‖^2 ∂round n) * Real.sqrt (∫ x, ‖G x‖^2 ∂round n) := by
  let aux := Smoothing.round_param n
  have hGx := aux.integrable (hG.norm.pow 2)
  have hBx := aux.integrable (hB.norm.pow 2)
  have hFx := aux.integrable (hF.norm.pow 2)
  have hComp : (∫ x,‖B x‖^2 ∂round n) ≤ Λ^2*(∫ x,‖F x‖^2 ∂round n) := by
    refine (integral_mono_ae hBx (hFx.const_mul (Λ^2)) ?_).trans_eq (integral_const_mul _ _)
    filter_upwards [round_support n] with x hx
    exact (pow_le_pow_left₀ (norm_nonneg _) (hBnd x hx) 2).trans_eq (mul_pow _ _ _)
  have h' := Real.sqrt_le_sqrt hComp
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hΛ] at h'
  exact (integral_inner_abs_le_norm_factors hGx hBx).trans
    ((mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- The two weighted integration by parts identities imply a first-order
bound. Inputs are weighted values, weighted first jets, their derivatives,
and the two Leibniz corrections. -/
theorem round_weighted_heat_jet_bound
    {U P : ℝ → Amb n → V} {V₁ Q B₀ B₁ : ℝ → Amb n → W}
    (hU : Continuous (Function.uncurry U)) (hP : Continuous (Function.uncurry P))
    (hV : Continuous (Function.uncurry V₁)) (hQ : Continuous (Function.uncurry Q))
    (hB₀ : ∀ r, Continuous (B₀ r)) (hB₁ : ∀ r, Continuous (B₁ r))
    (hDu : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => U s x) (-P r x) r)
    (hDv : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => V₁ s x) (-Q r x) r)
    {Λ L : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hBnd₀ : ∀ r x, ‖x‖ = Real.sqrt n → ‖B₀ r x‖ ≤ Λ*‖U r x‖)
    (hBnd₁ : ∀ r x, ‖x‖ = Real.sqrt n → ‖B₁ r x‖ ≤ Λ*‖P r x‖)
    (hGreen₀ : ∀ r > 0, (∫ x, ⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x, ‖V₁ r x‖^2 ∂round n) + 2*(∫ x, ⟪V₁ r x,B₀ r x⟫_ℝ ∂round n))
    (hGreen₁ : ∀ r > 0, (∫ x, ⟪V₁ r x,Q r x⟫_ℝ ∂round n) =
      (∫ x, ‖P r x‖^2 ∂round n) - 2*(∫ x, ⟪V₁ r x,B₁ r x⟫_ℝ ∂round n)) :
    (∫ x,‖U L x‖^2 ∂round n)+L*(∫ x,‖V₁ L x‖^2 ∂round n) ≤
      Real.exp (4*Λ^2*L)*(∫ x,‖U 0 x‖^2 ∂round n) := by
  let E₀ r := ∫ x, ‖U r x‖^2 ∂round n
  let E₁ r := ∫ x, ‖V₁ r x‖^2 ∂round n
  let F₀ r := -2*(∫ x, ⟪U r x,P r x⟫_ℝ ∂round n)
  let F₁ r := -2*(∫ x, ⟪V₁ r x,Q r x⟫_ℝ ∂round n)
  have hE₀ : Continuous E₀ := (Smoothing.round_param n).continuous_integral (hU.norm.pow 2)
  have hE₁ : Continuous E₁ := (Smoothing.round_param n).continuous_integral (hV.norm.pow 2)
  have hE₀p (r : ℝ) : 0 ≤ E₀ r := integral_nonneg fun _ => sq_nonneg _
  have hE₁p (r : ℝ) : 0 ≤ E₁ r := integral_nonneg fun _ => sq_nonneg _
  apply heat_value_gradient_bound (F₀ := F₀) (F₁ := F₁) hL hE₀.continuousOn hE₁.continuousOn
  · intro r hr
    have h := round_normSq_derivative (G := fun t x => -P t x) hU hP.neg hr.1 hDu
    convert h using 1
    simp only [F₀,inner_neg_right,integral_neg]
    ring
  · intro r hr
    have h := round_normSq_derivative (G := fun t x => -Q t x) hV hQ.neg hr.1 hDv
    convert h using 1
    simp only [F₁,inner_neg_right,integral_neg]
    ring
  · intro r hr
    have hC₁ := round_weight_cross_bound (F := U r) (G := V₁ r) (hU.comp (continuous_const.prodMk continuous_id))
      (hV.comp (continuous_const.prodMk continuous_id)) (hB₀ r) hΛ (hBnd₀ r)
    have h := heat_value_gradient_F0_bound (hE₀p r) (hE₁p r) hC₁
    unfold F₀
    rw [hGreen₀ r hr.1]
    linarith only [h]
  · intro r hr
    have hC₁ := round_weight_cross_bound (F := P r) (G := V₁ r) (hP.comp (continuous_const.prodMk continuous_id))
      (hV.comp (continuous_const.prodMk continuous_id)) (hB₁ r) hΛ (hBnd₁ r)
    have hC₂ : |-(∫ x,⟪V₁ r x,B₁ r x⟫_ℝ ∂round n)| ≤
        Λ*Real.sqrt (E₁ r)*Real.sqrt (∫ x,‖P r x‖^2 ∂round n) := by
      rw [abs_neg]
      exact hC₁.trans_eq (by unfold E₁; ring)
    have h := heat_value_gradient_F1_bound (hE₁p r) (integral_nonneg fun _ => sq_nonneg _) hC₂
    unfold F₁
    rw [hGreen₁ r hr.1]
    linarith only [h]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RankThreeLocalizedJetBound -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → RankThree n) (x : Amb n) :
    WithLp 2 (RankThree n × RankThreeLieJetSpace n) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • U x,χ x • rankThreeJet U x)

theorem rankThreeScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U) :
    Continuous (rankThreeScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).comp
  exact ((hχ.const_mul _).smul hU.continuous).prodMk (hχ.smul (rankThreeJet_continuous hU))

theorem rankThreeScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → RankThree n) (x : Amb n) :
    ⟪rankThreeScaledCutJet t χ U x,rankThreeScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪rankThreeJet U x,rankThreeJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • U x,(Real.sqrt t⁻¹*χ x) • V x⟫_ℝ +
    ⟪χ x • rankThreeJet U x,χ x • rankThreeJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪U x,V x⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪U x,V x⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem rankThreeScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → RankThree n) (x : Amb n) :
    ‖rankThreeScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖rankThreeJet U x‖^2 + t⁻¹*‖U x‖^2) := by
  have h := rankThreeScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CurlJetFunctional -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

abbrev SmoothRankThreeFields (n : ℕ) : Submodule ℝ (Amb n → RankThree n) where
  carrier := {V | ContDiff ℝ ∞ V}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    change ContDiff ℝ ∞ (fun x => V x+W x)
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0 : RankThree n))
    exact contDiff_const
  smul_mem' := by
    intro a V hV
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ (fun x => a • V x)
    exact hV.const_smul a

theorem smoothRankThree (V : SmoothRankThreeFields n) : ContDiff ℝ ∞ V.val := V.property

def rankThreeFullJet (V : Amb n → RankThree n) (x : Amb n) :
    WithLp 2 (RankThree n × RankThreeLieJetSpace n) :=
  rankThreeScaledCutJet 1 (fun _ => 1) V x

theorem rankThreeLieDerivative_add_fields (K : End n) {V W : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    rankThreeLieDerivative K (V+W) x = rankThreeLieDerivative K V x+rankThreeLieDerivative K W x := by
  have he : fderiv ℝ (V+W) x = fderiv ℝ V x + fderiv ℝ W x :=
    fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)
  unfold rankThreeLieDerivative
  rw [he]
  let L := rankThreeSlotCLM K
  change fderiv ℝ V x (K x)+fderiv ℝ W x (K x) + L (V x+W x) =
    fderiv ℝ V x (K x)+L (V x) + (fderiv ℝ W x (K x)+L (W x))
  rw [map_add]
  abel

theorem rankThreeLieDerivative_smul_field (a : ℝ) (K : End n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeLieDerivative K (a • V) x = a • rankThreeLieDerivative K V x := by
  unfold rankThreeLieDerivative
  rw [fderiv_const_smul (hV.differentiable (by simp) x) a]
  let L := rankThreeSlotCLM K
  change a • fderiv ℝ V x (K x)+L (a • V x) = a • (fderiv ℝ V x (K x)+L (V x))
  rw [map_smul,smul_add]

theorem rankThreeFullJet_add {V W : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    rankThreeFullJet (V+W) x = rankThreeFullJet V x+rankThreeFullJet W x := by
  have hJ : rankThreeJet (V+W) x = rankThreeJet V x+rankThreeJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) (V+W) x = _
    rw [rankThreeLieDerivative_add_fields _ hV hW,smul_add]
    rfl
  unfold rankThreeFullJet rankThreeScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt (1 : ℝ)⁻¹ * 1) • (V x+W x),(1 : ℝ) • (rankThreeJet V x+rankThreeJet W x)) =
    (((Real.sqrt (1 : ℝ)⁻¹ * 1) • V x + (Real.sqrt (1 : ℝ)⁻¹ * 1) • W x),
      (1 : ℝ) • rankThreeJet V x + (1 : ℝ) • rankThreeJet W x)
  simp only [smul_add]

theorem rankThreeFullJet_smul (a : ℝ) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeFullJet (a • V) x = a • rankThreeFullJet V x := by
  have hJ : rankThreeJet (a • V) x = a • rankThreeJet V x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) (a • V) x = _
    rw [rankThreeLieDerivative_smul_field a _ hV]
    exact smul_comm _ _ _
  unfold rankThreeFullJet rankThreeScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt (1 : ℝ)⁻¹ * 1) • (a • V x),(1 : ℝ) • (a • rankThreeJet V x)) =
    (a • ((Real.sqrt (1 : ℝ)⁻¹ * 1) • V x),a • ((1 : ℝ) • rankThreeJet V x))
  rw [smul_comm (Real.sqrt (1 : ℝ)⁻¹ * 1) a,smul_comm (1 : ℝ) a]

theorem rankThreeFullJet_memLp {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    MemLp (rankThreeFullJet V) 2 (round n) :=
  memLp_roundSupport (round_support n) (rankThreeScaledCutJet_continuous 1 continuous_const hV)

def rankThreeFullJetLp (V : SmoothRankThreeFields n) :
    Lp (WithLp 2 (RankThree n × RankThreeLieJetSpace n)) 2 (round n) :=
  (rankThreeFullJet_memLp (smoothRankThree V)).toLp (rankThreeFullJet V)

theorem rankThreeFullJetLp_ae (V : SmoothRankThreeFields n) :
    rankThreeFullJetLp V =ᵐ[round n] rankThreeFullJet V :=
  MemLp.coeFn_toLp _

def rankThreeFullJetLpLinear (n : ℕ) :
    SmoothRankThreeFields n →ₗ[ℝ] Lp (WithLp 2 (RankThree n × RankThreeLieJetSpace n)) 2 (round n) where
  toFun := rankThreeFullJetLp
  map_add' := by
    intro U V
    apply Lp.ext
    filter_upwards [rankThreeFullJetLp_ae U,rankThreeFullJetLp_ae V,rankThreeFullJetLp_ae (U+V),
      Lp.coeFn_add (rankThreeFullJetLp U) (rankThreeFullJetLp V)] with x hu hv hUV hs
    change rankThreeFullJetLp (U+V) x = (rankThreeFullJetLp U+rankThreeFullJetLp V) x
    rw [hUV,hs]
    change rankThreeFullJet (U.val+V.val) x =
      rankThreeFullJetLp U x+rankThreeFullJetLp V x
    rw [rankThreeFullJet_add (smoothRankThree U) (smoothRankThree V),hu,hv]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [rankThreeFullJetLp_ae U,rankThreeFullJetLp_ae (a • U),
      Lp.coeFn_smul a (rankThreeFullJetLp U)] with x hu hAu hs
    change rankThreeFullJetLp (a • U) x = (a • rankThreeFullJetLp U) x
    rw [hAu,hs]
    change rankThreeFullJet (a • (↑U : Amb n → RankThree n)) x = a • rankThreeFullJetLp U x
    rw [rankThreeFullJet_smul a (smoothRankThree U),hu]

theorem rankThreeFullJetLp_normSq (V : SmoothRankThreeFields n) :
    ‖rankThreeFullJetLp V‖^2 =
      (∫ x, ‖V.val x‖^2 ∂round n) + (∫ x, rankThreeLieEnergy V x ∂round n) := by
  rw [hilbert_Lp_normSq,integral_congr_ae ((rankThreeFullJetLp_ae V).mono fun _ hx => by rw [hx])]
  have he (x : Amb n) : ‖rankThreeFullJet V x‖^2 = ‖V.val x‖^2+rankThreeLieEnergy V x := by
    unfold rankThreeFullJet
    rw [rankThreeScaledCutJet_normSq zero_le_one,rankThreeJet_normSq]
    norm_num
    ring
  simp_rw [he]
  have hV : Integrable (fun x => ‖V.val x‖^2) (round n) :=
    round_integrable_of_continuous ((smoothRankThree V).continuous.norm.pow 2)
  have hE : Integrable (rankThreeLieEnergy V) (round n) := by
    change Integrable (fun x => rankThreeLieEnergy V.val x) (round n)
    simp_rw [← rankThreeJet_normSq]
    exact round_integrable_of_continuous ((rankThreeJet_continuous (smoothRankThree V)).norm.pow 2)
  exact integral_add hV hE

def rankThreeCurlPairLinear {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) : SmoothRankThreeFields n →ₗ[ℝ] ℝ where
  toFun F := roundRankThreePair n F (roundCurlRankThree W)
  map_add' := by
    intro F G
    unfold roundRankThreePair
    have hF : ContDiff ℝ ∞ (↑F : Amb n → RankThree n) := smoothRankThree F
    have hG : ContDiff ℝ ∞ (↑G : Amb n → RankThree n) := smoothRankThree G
    have hC := (roundCurlRankThree_contDiff hW).continuous
    have hFi : Integrable (fun x => ⟪F.val x,roundCurlRankThree W x⟫_ℝ) (round n) :=
        round_integrable_of_continuous (hF.continuous.inner hC)
    have hGi : Integrable (fun x => ⟪G.val x,roundCurlRankThree W x⟫_ℝ) (round n) :=
        round_integrable_of_continuous (hG.continuous.inner hC)
    change (∫ x, ⟪F.val x+G.val x,roundCurlRankThree W x⟫_ℝ ∂round n) = _
    simp only [inner_add_left,integral_add hFi hGi]
  map_smul' := by
    intro a F
    unfold roundRankThreePair
    change (∫ x,⟪a • F.val x,roundCurlRankThree W x⟫_ℝ ∂round n) = a • _
    simp only [real_inner_smul_left,integral_const_mul,smul_eq_mul]

set_option maxHeartbeats 500000 in
theorem round_curl_fixed_valueJet_test (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hT : TangentRoundTensor W)
    (hS : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    ∃ J : Lp (WithLp 2 (RankThree n × RankThreeLieJetSpace n)) 2 (round n),
      ‖J‖ ≤ 3*Real.sqrt (∫ x, hsSq (W x) ∂round n) ∧
      ∀ F : Amb n → RankThree n, ContDiff ℝ ∞ F →
        (∫ x, ⟪rankThreeFullJet F x,J x⟫_ℝ ∂round n) =
          roundRankThreePair n F (roundCurlRankThree W) := by
  let B := Real.sqrt (∫ x, hsSq (W x) ∂round n)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBound (F : SmoothRankThreeFields n) :
      |rankThreeCurlPairLinear hW F| ≤ (3*B)*‖rankThreeFullJetLpLinear n F‖ := by
    let V := ∫ x, ‖F.val x‖^2 ∂round n
    let E := ∫ x, rankThreeLieEnergy F x ∂round n
    have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    have hE : 0 ≤ E := integral_nonneg fun x => by unfold rankThreeLieEnergy; positivity
    have he : ‖rankThreeFullJetLp F‖^2 = V+E := rankThreeFullJetLp_normSq F
    have hVb : Real.sqrt V ≤ ‖rankThreeFullJetLp F‖ := by
      have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right hE : V ≤ V+E)
      rwa [← he,Real.sqrt_sq (norm_nonneg _)] at h
    have hEb : Real.sqrt E ≤ ‖rankThreeFullJetLp F‖ := by
      have h := Real.sqrt_le_sqrt (le_add_of_nonneg_left hV : E ≤ V+E)
      rwa [← he,Real.sqrt_sq (norm_nonneg _)] at h
    change |roundRankThreePair n F (roundCurlRankThree W)| ≤ (3*B)*‖rankThreeFullJetLp F‖
    have h := round_curl_pair_volume_bound hn (smoothRankThree F) hW hT hS
    change |roundRankThreePair n F (roundCurlRankThree W)| ≤ (Real.sqrt V+2*Real.sqrt E)*B at h
    have hL : Real.sqrt V+2*Real.sqrt E ≤ 3*‖rankThreeFullJetLp F‖ := by linarith only [hVb,hEb]
    exact h.trans ((mul_le_mul_of_nonneg_right hL hB).trans_eq (by ring))
  obtain ⟨J,hJ,hRep⟩ := exists_hilbert_test_of_linear_bound (rankThreeFullJetLpLinear n)
    (rankThreeCurlPairLinear hW) (by positivity : 0 ≤ 3*B) hBound
  refine ⟨J,hJ,?_⟩
  intro F hF
  let FS : SmoothRankThreeFields n := ⟨F,hF⟩
  have he := hRep FS
  change ⟪rankThreeFullJetLp FS,J⟫_ℝ = roundRankThreePair n F (roundCurlRankThree W) at he
  rw [L2.inner_def] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [rankThreeFullJetLp_ae FS] with x hx
  rw [hx]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorDavies -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}


set_option backward.isDefEq.respectTransparency false in
theorem tensorHeat_weighted_davies (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {Λ l : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 ≤ l)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    let W := tensorRotationHeat hn (Real.toNNReal l) V
    (∫ x,‖Real.exp (φ x) • Geometry.tensorCoordinates (W x)‖^2 ∂round n) +
      l*(∫ x,‖Real.exp (φ x) • rotationTensorJet W x‖^2 ∂round n) ≤
        Real.exp (4*Λ^2*l)*(∫ x,‖Real.exp (φ x) • Geometry.tensorCoordinates (V x)‖^2 ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let W r := tensorRotationHeat hn (Real.toNNReal r) V
  let D r := tensorHeatD (W r)
  let U r x := a x • J (W r x)
  let P r x := a x • J (D r x)
  let U₁ r x := a x • rotationTensorJet (W r) x
  let P₁ r x := a x • rotationTensorJet (D r) x
  let C₀ r x := a x • rotationTensorWeightJet φ (W r x) x
  let C₁ r x := a x • rotationTensorWeightJet φ (D r x) x
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have ha' := ha.comp (continuous_snd : Continuous (Prod.snd : ℝ × Amb n → Amb n))
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := tensorRotationHeat_contDiff hn _ hV
  have hD (r : ℝ) : ContDiff ℝ ∞ (D r) := (tensorCasimirField_contDiff (hW r)).neg
  have hWc : Continuous (Function.uncurry W) := tensorRotationHeat_joint_continuous hn hV.continuous
  have hDc : Continuous (Function.uncurry D) := (tensorCasimirField_heat_joint_continuous hn hV).neg
  have hWj := YauGap.Geometry.tensorRotationHeat_fderiv_joint_continuous hn hV
  let G r := tensorCasimirField (W r)
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    tensorCasimirHeat_fderiv_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := ha'.smul (J.continuous.comp hWc)
  have hPc : Continuous (Function.uncurry P) := ha'.smul (J.continuous.comp hDc)
  have hU₁c : Continuous (Function.uncurry U₁) :=
    ha'.smul (rotationTensorJet_joint_continuous hWc hWj)
  have hP₁c : Continuous (Function.uncurry P₁) := by
    have he : Function.uncurry P₁ = fun p : ℝ × Amb n => -(a p.2 • rotationTensorJet (G p.1) p.2) := by
      funext p
      change a p.2 • rotationTensorJet (fun y => -G p.1 y) p.2 = _
      rw [rotationTensorJet_neg,smul_neg]
    rw [he]
    exact (ha'.smul (rotationTensorJet_joint_continuous hGc hGj)).neg
  have hC₀ (r : ℝ) : Continuous (C₀ r) :=
    ha.smul (rotationTensorWeightJet_continuous (hW r).continuous hφ)
  have hC₁ (r : ℝ) : Continuous (C₁ r) :=
    ha.smul (rotationTensorWeightJet_continuous (hD r).continuous hφ)
  have hUD (r : ℝ) (hr : 0 < r) (x : Amb n) : HasDerivAt (fun s => U s x) (-P r x) r := by
    have h := J.hasFDerivAt.comp_hasDerivAt r (tensor_heat_casimir_derivative hn hV hr x)
    change HasDerivAt (fun s => a x • J (W s x))
      (-(a x • J (-(tensorCasimirField (W r) x)))) r
    rw [map_neg,smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hJD (r : ℝ) (hr : 0 < r) (x : Amb n) :
      HasDerivAt (fun s => U₁ s x) (-P₁ r x) r := by
    have hg (r : ℝ) : Differentiable ℝ (G r) := (tensorCasimirField_contDiff (hW r)).differentiable (by simp)
    let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
    have hFlip : Continuous flip := continuous_swap
    have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
      Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
    have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
      Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
    have hFd := hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
      hg hG hGd (fun r hr => tensor_heat_casimir_primitive hn hV hr) hr x
    have h := rotationTensorJet_time_derivative (tensor_heat_casimir_derivative hn hV hr x) hFd
    change HasDerivAt (fun s => a x • rotationTensorJet (W s) x)
      (-(a x • rotationTensorJet (fun y => -G r y) x)) r
    rw [rotationTensorJet_neg,smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hBound (F : Amb n → End n) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖a x • rotationTensorWeightJet φ (F x) x‖ ≤ Λ*‖a x • J (F x)‖ := by
    simp only [norm_smul,rotationTensorWeightJet_norm hn φ (F x) hx]
    change ‖a x‖ * (‖gradS φ x‖*‖Geometry.tensorCoordinates (F x)‖) ≤
      Λ*(‖a x‖*‖Geometry.tensorCoordinates (F x)‖)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφG x hx) (norm_nonneg (Geometry.tensorCoordinates (F x)))) (norm_nonneg (a x))
    exact h.trans_eq (by ring)
  have hGreen₀ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x,‖U₁ r x‖^2 ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) := by
    have hEq : (∫ x,⟪P r x,U r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) :=
      round_rotationTensorJet_weighted_green hn (hW r) (hW r) hφ
    simpa only [real_inner_comm (P r _) (U r _),real_inner_self_eq_norm_sq] using hEq
  have hGreen₁ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n) =
      (∫ x,‖P r x‖^2 ∂round n)-2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) := by
    have he : (∫ x,⟪P r x,P r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) :=
      round_rotationTensorJet_weighted_green hn (hW r) (hD r) hφ
    simpa only [real_inner_self_eq_norm_sq] using eq_sub_of_add_eq he.symm
  have h := round_weighted_heat_jet_bound (U := U) (P := P) (V₁ := U₁) (Q := P₁)
    (B₀ := C₀) (B₁ := C₁) hUc hPc hU₁c hP₁c hC₀ hC₁
    (fun r hr x _ => hUD r hr x) (fun r hr x _ => hJD r hr x) hΛ hl
    (fun r x hx => hBound (W r) x hx) (fun r x hx => hBound (D r) x hx) hGreen₀ hGreen₁
  change (∫ x,‖U l x‖^2 ∂round n)+l*(∫ x,‖U₁ l x‖^2 ∂round n) ≤
    Real.exp (4*Λ^2*l)*(∫ x,‖a x • J (V x)‖^2 ∂round n)
  simpa only [U,W,Real.toNNReal_zero,tensorRotationHeat_zero] using h

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorDaviesNorm -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def tensorRoundL2 (V : Amb n → End n) : ℝ :=
  Real.sqrt (∫ x,hsSq (V x) ∂round n)

def tensorRoundH1 (t : ℝ) (V : Amb n → End n) : ℝ :=
  Real.sqrt ((∫ x, ‖rotationTensorJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,hsSq (V x) ∂round n))

def exponentialTensor (φ : Amb n → ℝ) (V : Amb n → End n) : Amb n → End n :=
  fun x => Real.exp (φ x) • V x

theorem exponentialTensor_smooth {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (exponentialTensor φ V) :=
  (Real.contDiff_exp.comp hφ).smul hV

theorem tensorRoundL2_nonneg (V : Amb n → End n) : 0 ≤ tensorRoundL2 V := Real.sqrt_nonneg _

theorem tensorRoundH1_nonneg (t : ℝ) (V : Amb n → End n) : 0 ≤ tensorRoundH1 t V := Real.sqrt_nonneg _

theorem exponentialTensor_value (φ : Amb n → ℝ) (V : Amb n → End n) (x : Amb n) :
    Geometry.tensorCoordinates (exponentialTensor φ V x) =
      Real.exp (φ x) • Geometry.tensorCoordinates (V x) := map_smul _ _ _

private theorem norm_add_sq_le (E : Type*) [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem exponentialTensor_jet_sq_le (hn : 0 < n)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hB : ‖gradS φ x‖ ≤ Λ) :
    ‖rotationTensorJet (exponentialTensor φ V) x‖^2 ≤
      2*‖Real.exp (φ x) • rotationTensorJet V x‖^2 +
      2*Λ^2*hsSq (exponentialTensor φ V x) := by
  have he : rotationTensorJet (exponentialTensor φ V) x =
      (Real.exp (φ x) • rotationTensorJet V x) +
        (Real.exp (φ x) • rotationTensorWeightJet φ (V x) x) :=
    (rotationTensorJet_exp_mul hφ hV x).trans (smul_add _ _ _)
  have hJ : ‖Real.exp (φ x) • rotationTensorWeightJet φ (V x) x‖ ≤
      Λ*‖Geometry.tensorCoordinates (exponentialTensor φ V x)‖ := by
    rw [exponentialTensor_value,norm_smul,norm_smul,rotationTensorWeightJet_norm hn φ (V x) hx]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg (Geometry.tensorCoordinates (V x)))) (norm_nonneg (Real.exp (φ x)))
    exact hh.trans_eq (by ring)
  have h := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rw [mul_pow] at h
  change _ ≤ Λ^2*hsSq (exponentialTensor φ V x) at h
  rw [he]
  exact (norm_add_sq_le _ _ _).trans (by linarith only [h])

theorem tensorRoundH1_weighted_heat (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    tensorRoundH1 t (exponentialTensor φ (tensorRotationHeat hn (Real.toNNReal l) V)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2) * Real.exp (2*Λ^2*l) * tensorRoundL2 (exponentialTensor φ V) := by
  let W := tensorRotationHeat hn (Real.toNNReal l) V
  let G := ∫ x,‖Real.exp (φ x) • rotationTensorJet W x‖^2 ∂round n
  let M := ∫ x,hsSq (exponentialTensor φ W x) ∂round n
  let Q := ∫ x,hsSq (exponentialTensor φ V x) ∂round n
  have hW := tensorRotationHeat_contDiff hn (Real.toNNReal l) hV
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hM₀ : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hD : M+l*G ≤ Real.exp (4*Λ^2*l)*Q := by
    simpa only [M,G,Q,W,hsSq,exponentialTensor_value] using tensorHeat_weighted_davies hn hV hφ hΛ hl.le hφG
  have hG : G ≤ Real.exp (4*Λ^2*l)*Q/l := (le_div_iff₀ hl).2 (by linarith only [hD,hM₀])
  have hM : M ≤ Real.exp (4*Λ^2*l)*Q := by nlinarith only [hD,hG₀,hl.le]
  have hNorm : (∫ x, ‖rotationTensorJet (exponentialTensor φ W) x‖^2 ∂round n) ≤ 2*G+2*Λ^2*M := by
    have hI := (Smoothing.round_param n).integrable
      ((rotationTensorJet_continuous (exponentialTensor_smooth hφ hW)).norm.pow 2)
    have hJ : Integrable (fun x => ‖Real.exp (φ x) • rotationTensorJet W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        (((Real.continuous_exp.comp hφ.continuous).smul (rotationTensorJet_continuous hW)).norm.pow 2)
    have hK : Integrable (fun x => hsSq (exponentialTensor φ W x)) (round n) :=
      (Smoothing.round_param n).integrable
        (continuous_hsSq.comp (exponentialTensor_smooth hφ hW).continuous)
    refine (integral_mono_ae hI ((hJ.const_mul (2:ℝ)).add (hK.const_mul (2*Λ^2))) ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      exact exponentialTensor_jet_sq_le hn hφ hW hΛ hx (hφG x hx)
    · change (∫ x,2*‖Real.exp (φ x) • rotationTensorJet W x‖^2+2*Λ^2*hsSq (exponentialTensor φ W x) ∂round n) = _
      rw [integral_add (hJ.const_mul (2:ℝ)) (hK.const_mul (2*Λ^2)),integral_const_mul,integral_const_mul]
  apply (sq_le_sq₀ (tensorRoundH1_nonneg t _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (tensorRoundL2_nonneg _))).1
  unfold tensorRoundH1 tensorRoundL2
  change (Real.sqrt ((∫ x,‖rotationTensorJet (exponentialTensor φ W) x‖^2 ∂round n)+t⁻¹*M))^2 ≤
    (Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.sqrt Q)^2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hQ₀,
    ← Real.exp_natCast_mul]
  rw [show (2:ℕ)*(2*Λ^2*l) = 4*Λ^2*l by push_cast; ring]
  have hB := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*Λ^2+t⁻¹ by positivity)
  linarith only [hNorm,hG,hB,show Real.exp (4*Λ^2*l)*Q/l*2 =
    (2/l)*Real.exp (4*Λ^2*l)*Q by ring]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorContract -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}


set_option backward.isDefEq.respectTransparency false in
theorem tensorRotationHeat_jet_time_derivative (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => tensorRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => rotationTensorJet (W l) x) (rotationTensorJet (tensorCasimirField (W r)) x) r := by
  let W l := tensorRotationHeat hn (Real.toNNReal l) V
  let G l := tensorCasimirField (W l)
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    tensorCasimirHeat_fderiv_joint_continuous hn hV
  have hg (l : ℝ) : Differentiable ℝ (G l) :=
    (tensorCasimirField_contDiff (tensorRotationHeat_contDiff hn _ hV)).differentiable (by simp)
  let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
  have hFlip : Continuous flip := continuous_swap
  have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
    Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
  have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
    Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
  have hFd := hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
    hg hG hGd (fun r hr => tensor_heat_casimir_primitive hn hV hr) hr x
  exact rotationTensorJet_time_derivative (tensor_heat_casimir_derivative hn hV hr x) hFd

theorem antitoneOn_heat_energy {E : ℝ → ℝ} (hc : Continuous E)
    (hd : ∀ r > 0, ∃ e ≤ (0:ℝ), HasDerivAt E e r) : AntitoneOn E (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hc.continuousOn
  · intro r hr
    rw [interior_Ici] at hr
    obtain ⟨_,_,h⟩ := hd r hr
    exact h.differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    obtain ⟨e,he,h⟩ := hd r hr
    rw [h.deriv]
    exact he

set_option backward.isDefEq.respectTransparency false in
theorem tensorRoundH1_heat_contract (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    tensorRoundH1 t (tensorRotationHeat hn (Real.toNNReal l) V) ≤ tensorRoundH1 t V := by
  let W l := tensorRotationHeat hn (Real.toNNReal l) V
  let G l := tensorCasimirField (W l)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let U l x := J (W l x)
  let P l x := J (G l x)
  let U₁ l := rotationTensorJet (W l)
  let P₁ l := rotationTensorJet (G l)
  let M l := ∫ x,‖U l x‖^2 ∂round n
  let K l := ∫ x,‖U₁ l x‖^2 ∂round n
  have hWc : Continuous (Function.uncurry W) := tensorRotationHeat_joint_continuous hn hV.continuous
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := J.continuous.comp hWc
  have hPc : Continuous (Function.uncurry P) := J.continuous.comp hGc
  have hU₁c : Continuous (Function.uncurry U₁) := rotationTensorJet_joint_continuous hWc
    (YauGap.Geometry.tensorRotationHeat_fderiv_joint_continuous hn hV)
  have hP₁c : Continuous (Function.uncurry P₁) := rotationTensorJet_joint_continuous hGc
    (tensorCasimirHeat_fderiv_joint_continuous hn hV)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := tensorRotationHeat_contDiff hn _ hV
  have hG (r : ℝ) : ContDiff ℝ ∞ (G r) := tensorCasimirField_contDiff (hW r)
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U p.1 p.2‖^2)
    exact hUc.norm.pow 2
  have hM : AntitoneOn M (Ici 0) := by
    apply antitoneOn_heat_energy hMc
    intro r hr
    have h := round_normSq_derivative hUc hPc hr (fun l hl x _ =>
      J.hasFDerivAt.comp_hasDerivAt l (tensor_heat_casimir_derivative hn hV hl x))
    refine ⟨_,?_,h⟩
    have he := round_rotationTensorJet_green hn (hW r) (hW r)
    change (∫ x,⟪J (-(G r x)),U r x⟫_ℝ ∂round n) = (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n) at he
    simp only [map_neg,inner_neg_left,integral_neg,real_inner_self_eq_norm_sq] at he
    change -(∫ x,⟪P r x,U r x⟫_ℝ ∂round n) = K r at he
    have hEq : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) = -(K r) := by
      rw [← he,neg_neg]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    rw [hEq]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have hKc : Continuous K := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U₁ l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U₁ p.1 p.2‖^2)
    exact hU₁c.norm.pow 2
  have hK : AntitoneOn K (Ici 0) := by
    apply antitoneOn_heat_energy hKc
    intro r hr
    have h := round_normSq_derivative hU₁c hP₁c hr (fun l hl x _ => tensorRotationHeat_jet_time_derivative hn hV hl x)
    refine ⟨_,?_,h⟩
    have he := round_rotationTensorJet_green hn (hW r) (hG r)
    change (∫ x,⟪J (-(G r x)),P r x⟫_ℝ ∂round n) = ∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n at he
    simp only [map_neg,inner_neg_left,integral_neg] at he
    change -(∫ x,⟪P r x,P r x⟫_ℝ ∂round n) = _ at he
    simp only [real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have h₀ : W 0 = V := by simp [W]
  have h := add_le_add (hK (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl)
    (mul_le_mul_of_nonneg_left (hM (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl) (inv_nonneg.mpr ht))
  unfold tensorRoundH1
  apply Real.sqrt_le_sqrt
  change K l+t⁻¹*M l ≤ (∫ x,‖rotationTensorJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖J (V x)‖^2 ∂round n)
  simpa only [K,M,U,U₁,h₀] using h

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RankThreeMovingJet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}


end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RankThreeSummedMovingHeat -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

abbrev RankThreeValueJet (n : ℕ) := WithLp 2 (RankThree n × RankThreeLieJetSpace n)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Selection.RankThreeSummedH1Jet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- The (L^2) closure of actual smooth value and Lie-derivative jets at
scale one, used for the weak sum. -/
def rankThreeRoundH1JetClosure (n : ℕ) : Submodule ℝ (Lp (RankThreeValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {f : Amb n → RankThree n // ContDiff ℝ ∞ f} =>
    let Z := rankThreeScaledCutJet 1 (fun _ => 1) U.val
    (memLp_roundSupport (round_support n)
      (rankThreeScaledCutJet_continuous 1 continuous_const U.property)).toLp Z))).topologicalClosure

theorem rankThreeRoundH1JetClosure_mem {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U) :
    let Z := rankThreeScaledCutJet 1 (fun _ => 1) U
    (memLp_roundSupport (round_support n)
      (rankThreeScaledCutJet_continuous 1 continuous_const hU)).toLp Z ∈ rankThreeRoundH1JetClosure n := by
  intro Z
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hU⟩,rfl⟩

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Angular.WeakRoundCurl -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

theorem roundCurlRankThree_add_fields {W Z : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) (x : Amb n) :
    roundCurlRankThree (W+Z) x = roundCurlRankThree W x+roundCurlRankThree Z x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_add]
  simp only [roundCurlRankThree_pair]
  exact roundTensorCurl_add hW hZ x a b c

theorem roundCurlRankThree_smul_field (a : ℝ) (W : Amb n → End n) (x : Amb n) :
    roundCurlRankThree (a • W) x = a • roundCurlRankThree W x := by
  apply rankThree_ext
  intro u v w
  rw [rankThreePair_smul]
  simp only [roundCurlRankThree_pair]
  exact roundTensorCurl_const_smul a W x u v w

def smoothTensorLTwoSpace (n : ℕ) : Submodule ℝ (Lp (TensorCoordinates n) 2 (round n)) :=
  (smoothSymTangentToLpLinear n).range.topologicalClosure

theorem smoothTensorLTwoSpace_closed (n : ℕ) : IsClosed (↑(smoothTensorLTwoSpace n) : Set (Lp (TensorCoordinates n) 2 (round n))) :=
  Submodule.isClosed_topologicalClosure _

def smoothTensorLTwo (n : ℕ) : SmoothSymTangentTensorFields n →ₗ[ℝ] smoothTensorLTwoSpace n :=
  (smoothSymTangentToLpLinear n).codRestrict _ (fun W ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ W))

theorem smoothTensorLTwo_dense (n : ℕ) : DenseRange (smoothTensorLTwo n) := by
  intro x
  rw [closure_subtype]
  have hR : Subtype.val '' Set.range (smoothTensorLTwo n) =
      Set.range (smoothSymTangentToLpLinear n) := by rw [← Set.range_comp]; rfl
  rw [hR]
  exact x.property

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Angular.WeakCorrectedCurlInput -/
section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def smoothHessTensor (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothSymTangentTensorFields n := by
  refine ⟨hessS f,contDiff_covD (contDiff_gradS hf),?_,?_⟩
  · intro x hx
    refine ⟨?_,fun _ ↦ proj_tangent hn hx _⟩
    change proj x (fderiv ℝ (gradS f) x (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  · intro x hx u v
    exact (real_inner_comm (hessS f x v) u).trans (hessS_symmetric hn hx hf v u)

def smoothComplementTensor (hn : 0 < n) (h : SmoothPair ρ A) :
    SmoothSymTangentTensorFields n := by
  refine ⟨complement A,contDiff_proj.sub h.2.1,?_,?_⟩
  · intro x hx
    have ha := (h.2.2.2 x hx).2.1
    refine ⟨?_,?_⟩
    · change proj x x-A x x=0
      rw [proj_position_zero hn hx,ha.1,sub_zero]
    · intro u
      change ⟪proj x u-A x u,x⟫_ℝ=0
      rw [inner_sub_left,proj_tangent hn hx,ha.2.1 u x,ha.1,inner_zero_right,sub_zero]
  · intro x hx u v
    exact (real_inner_comm _ _).trans (complement_symmetric (h.2.2.2 x hx).2.1 v u)

def smoothTensorScalarMul {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (W : SmoothSymTangentTensorFields n) : SmoothSymTangentTensorFields n := by
  obtain ⟨hs,ht,hA⟩ := smoothSymTangent W
  refine ⟨fun x ↦ f x • W.val x,hf.smul hs,?_,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · change f x • W.val x x = 0
      rw [(ht x hx).1,smul_zero]
    · intro u
      change ⟪f x • W.val x u,x⟫_ℝ = 0
      rw [real_inner_smul_left,(ht x hx).2 u,mul_zero]
  · intro x hx u v
    change ⟪u,f x • W.val x v⟫_ℝ = ⟪v,f x • W.val x u⟫_ℝ
    simp only [real_inner_smul_right,hA x hx u v]

end YauGap.Geometry

end
end
