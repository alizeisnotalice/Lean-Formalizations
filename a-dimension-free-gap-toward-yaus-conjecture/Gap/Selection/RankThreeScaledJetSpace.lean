module

public import Gap.Geometry.CurlJetFunctional
public import Gap.Selection.RankThreeSummedH1Jet
public import Gap.Selection.DenseHilbertDual

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def rankThreeScaledFullJet (t : ℝ) (V : Amb n → RankThree n) : Amb n → RankThreeValueJet n :=
  rankThreeScaledCutJet t (fun _ => 1) V

theorem rankThreeScaledFullJet_add (t : ℝ) {V W : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    rankThreeScaledFullJet t (V+W) x = rankThreeScaledFullJet t V x+rankThreeScaledFullJet t W x := by
  have hJ : rankThreeJet (V+W) x = rankThreeJet V x+rankThreeJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) (V+W) x = _
    rw [rankThreeLieDerivative_add_fields _ hV hW,smul_add]
    rfl
  unfold rankThreeScaledFullJet rankThreeScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (V x+W x),(1 : ℝ) • (rankThreeJet V x+rankThreeJet W x)) =
    (((Real.sqrt t⁻¹ * 1) • V x + (Real.sqrt t⁻¹ * 1) • W x),
      (1 : ℝ) • rankThreeJet V x + (1 : ℝ) • rankThreeJet W x)
  simp only [smul_add]

theorem rankThreeScaledFullJet_smul (t a : ℝ) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeScaledFullJet t (a • V) x = a • rankThreeScaledFullJet t V x := by
  have hJ : rankThreeJet (a • V) x = a • rankThreeJet V x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (coordinateKilling p) (a • V) x = _
    rw [rankThreeLieDerivative_smul_field a _ hV]
    exact smul_comm _ _ _
  unfold rankThreeScaledFullJet rankThreeScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (a • V x),(1 : ℝ) • (a • rankThreeJet V x)) =
    (a • ((Real.sqrt t⁻¹ * 1) • V x),a • ((1 : ℝ) • rankThreeJet V x))
  rw [smul_comm (Real.sqrt t⁻¹ * 1) a,smul_comm (1 : ℝ) a]

theorem rankThreeScaledFullJet_memLp (t : ℝ) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    MemLp (rankThreeScaledFullJet t V) 2 (round n) :=
  memLp_roundSupport (round_support n) (rankThreeScaledCutJet_continuous t continuous_const hV)

def rankThreeScaledFullJetLp (t : ℝ) (V : SmoothRankThreeFields n) :
    Lp (WithLp 2 (RankThree n × RankThreeLieJetSpace n)) 2 (round n) :=
  (rankThreeScaledFullJet_memLp t (smoothRankThree V)).toLp (rankThreeScaledFullJet t V)

theorem rankThreeScaledFullJetLp_ae (t : ℝ) (V : SmoothRankThreeFields n) :
    rankThreeScaledFullJetLp t V =ᵐ[round n] rankThreeScaledFullJet t V :=
  MemLp.coeFn_toLp _

def rankThreeScaledFullJetLpLinear (n : ℕ) (t : ℝ) :
    SmoothRankThreeFields n →ₗ[ℝ] Lp (WithLp 2 (RankThree n × RankThreeLieJetSpace n)) 2 (round n) where
  toFun := rankThreeScaledFullJetLp t
  map_add' := by
    intro U V
    apply Lp.ext
    filter_upwards [rankThreeScaledFullJetLp_ae t U,rankThreeScaledFullJetLp_ae t V,rankThreeScaledFullJetLp_ae t (U+V),
      Lp.coeFn_add (rankThreeScaledFullJetLp t U) (rankThreeScaledFullJetLp t V)] with x hu hv hUV hs
    change rankThreeScaledFullJetLp t (U+V) x = (rankThreeScaledFullJetLp t U+rankThreeScaledFullJetLp t V) x
    rw [hUV,hs]
    change rankThreeScaledFullJet t (U.val+V.val) x =
      rankThreeScaledFullJetLp t U x+rankThreeScaledFullJetLp t V x
    rw [rankThreeScaledFullJet_add t (smoothRankThree U) (smoothRankThree V),hu,hv]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [rankThreeScaledFullJetLp_ae t U,rankThreeScaledFullJetLp_ae t (a • U),
      Lp.coeFn_smul a (rankThreeScaledFullJetLp t U)] with x hu hAu hs
    change rankThreeScaledFullJetLp t (a • U) x = (a • rankThreeScaledFullJetLp t U) x
    rw [hAu,hs]
    change rankThreeScaledFullJet t (a • (↑U : Amb n → RankThree n)) x = a • rankThreeScaledFullJetLp t U x
    rw [rankThreeScaledFullJet_smul t a (smoothRankThree U),hu]

def rankThreeSobolevSpace (n : ℕ) (t : ℝ) : Submodule ℝ (Lp (RankThreeValueJet n) 2 (round n)) :=
  (rankThreeScaledFullJetLpLinear n t).range.topologicalClosure

instance rankThreeSobolevSpace_complete (n : ℕ) (t : ℝ) : CompleteSpace (rankThreeSobolevSpace n t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def rankThreeSobolevJet (n : ℕ) (t : ℝ) :
    SmoothRankThreeFields n →ₗ[ℝ] rankThreeSobolevSpace n t :=
  (rankThreeScaledFullJetLpLinear n t).codRestrict _ (fun V =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ V))

theorem rankThreeSobolevJet_dense (n : ℕ) (t : ℝ) : DenseRange (rankThreeSobolevJet n t) := by
  intro x
  rw [closure_subtype]
  have hr : Subtype.val '' Set.range (rankThreeSobolevJet n t) =
      Set.range (rankThreeScaledFullJetLpLinear n t) := by
    rw [← Set.range_comp]
    rfl
  rw [hr]
  exact x.property

theorem rankThreeSobolevJet_norm {t : ℝ} (ht : 0 ≤ t) (V : SmoothRankThreeFields n) :
    ‖rankThreeSobolevJet n t V‖ = rankThreeRoundH1 t V.val := by
  change ‖rankThreeScaledFullJetLp t V‖ = _
  rw [← Real.sqrt_sq (norm_nonneg (rankThreeScaledFullJetLp t V)),hilbert_Lp_normSq]
  have he : (fun x => ‖rankThreeScaledFullJetLp t V x‖^2) =ᵐ[round n]
      (fun x => ‖rankThreeScaledFullJet t V x‖^2) :=
    (rankThreeScaledFullJetLp_ae t V).mono (fun _ hx => congrArg (fun z : RankThreeValueJet n => ‖z‖^2) hx)
  rw [integral_congr_ae he]
  have hj (x : Amb n) :
      ‖rankThreeScaledFullJet t V x‖^2 = ‖rankThreeJet V x‖^2+t⁻¹*‖V.val x‖^2 := by
    unfold rankThreeScaledFullJet
    rw [rankThreeScaledCutJet_normSq ht,one_pow,one_mul]
  simp_rw [hj]
  have hJ : Integrable (fun x => ‖rankThreeJet V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((rankThreeJet_continuous (smoothRankThree V)).norm.pow 2)
  have hV : Integrable (fun x => ‖V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((smoothRankThree V).continuous.norm.pow 2)
  rw [integral_add hJ (hV.const_mul _),integral_const_mul]
  rfl

theorem rankThreeSobolevJet_inner {t : ℝ} (_ht : 0 ≤ t) (U V : SmoothRankThreeFields n) :
    ⟪rankThreeSobolevJet n t U,rankThreeSobolevJet n t V⟫_ℝ =
      ∫ x,⟪rankThreeScaledFullJet t U x,rankThreeScaledFullJet t V x⟫_ℝ ∂round n := by
  change ⟪rankThreeScaledFullJetLp t U,rankThreeScaledFullJetLp t V⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rankThreeScaledFullJetLp_ae t U,rankThreeScaledFullJetLp_ae t V] with x hU hV
  change ⟪rankThreeScaledFullJetLp t U x,rankThreeScaledFullJetLp t V x⟫_ℝ = _
  rw [hU,hV]

theorem rankThreeSobolevJet_as_load (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U V : SmoothRankThreeFields n) :
    ⟪rankThreeSobolevJet n t U,rankThreeSobolevJet n t V⟫_ℝ =
      roundRankThreePair n (rankThreeJetTest t (fun _ => 1) U.val) V.val := by
  rw [rankThreeSobolevJet_inner ht,rankThreeJetTest_pair_cutJet hn ht contDiff_const (smoothRankThree U) (smoothRankThree V)]
  rfl

end YauGap.Selection
