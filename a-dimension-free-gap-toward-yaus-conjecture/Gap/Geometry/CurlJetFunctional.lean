module

public import Gap.Geometry.LocalCorrectedEnergy
public import Gap.Geometry.VolumeDualExtension
public import Gap.Selection.RankThreeLocalizedJetBound
public import Gap.Recovery.ObservedVectorLp

/-! # A fixed volume jet test representing the genuine curl pairing -/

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
