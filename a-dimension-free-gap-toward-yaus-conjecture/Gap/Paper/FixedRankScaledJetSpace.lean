module

public import Gap.Paper.FixedRankSmoothJet

public import Gap.Selection.DenseHilbertDual

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

abbrev FixedRankValueJet (n rank:ℕ):=WithLp 2 (FixedRank n rank×FixedRankLieJetSpace n rank)

def fixedRankScaledFullJet (t : ℝ) (V : Amb n → FixedRank n rank) : Amb n → FixedRankValueJet n rank :=
  fixedRankScaledCutJet t (fun _ => 1) V

theorem fixedRankScaledFullJet_add (t : ℝ) {V W : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankScaledFullJet t (V+W) x = fixedRankScaledFullJet t V x+fixedRankScaledFullJet t W x := by
  have hJ : fixedRankJet (V+W) x = fixedRankJet V x+fixedRankJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) (V+W) x = _
    rw [fixedRankLieDerivative_add_fields _ hV hW,smul_add]
    rfl
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (V x+W x),(1 : ℝ) • (fixedRankJet V x+fixedRankJet W x)) =
    (((Real.sqrt t⁻¹ * 1) • V x + (Real.sqrt t⁻¹ * 1) • W x),
      (1 : ℝ) • fixedRankJet V x + (1 : ℝ) • fixedRankJet W x)
  simp only [smul_add]

theorem fixedRankScaledFullJet_smul (t a : ℝ) {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankScaledFullJet t (a • V) x = a • fixedRankScaledFullJet t V x := by
  have hJ : fixedRankJet (a • V) x = a • fixedRankJet V x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) (a • V) x = _
    rw [fixedRankLieDerivative_smul_field a _ hV]
    exact smul_comm _ _ _
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • (a • V x),(1 : ℝ) • (a • fixedRankJet V x)) =
    (a • ((Real.sqrt t⁻¹ * 1) • V x),a • ((1 : ℝ) • fixedRankJet V x))
  rw [smul_comm (Real.sqrt t⁻¹ * 1) a,smul_comm (1 : ℝ) a]

theorem fixedRankScaledFullJet_memLp (t : ℝ) {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) :
    MemLp (fixedRankScaledFullJet t V) 2 (round n) :=
  memLp_roundSupport (round_support n) (fixedRankScaledCutJet_continuous t continuous_const hV)

def fixedRankScaledFullJetLp (t : ℝ) (V : SmoothFixedRankFields n rank) :
    Lp (WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank)) 2 (round n) :=
  (fixedRankScaledFullJet_memLp t (smoothFixedRank V)).toLp (fixedRankScaledFullJet t V)

theorem fixedRankScaledFullJetLp_ae (t : ℝ) (V : SmoothFixedRankFields n rank) :
    fixedRankScaledFullJetLp t V =ᵐ[round n] fixedRankScaledFullJet t V :=
  MemLp.coeFn_toLp _

def fixedRankScaledFullJetLpLinear (n rank : ℕ) (t : ℝ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] Lp (WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank)) 2 (round n) where
  toFun := fixedRankScaledFullJetLp t
  map_add' := by
    intro U V
    apply Lp.ext
    filter_upwards [fixedRankScaledFullJetLp_ae t U,fixedRankScaledFullJetLp_ae t V,fixedRankScaledFullJetLp_ae t (U+V),
      Lp.coeFn_add (fixedRankScaledFullJetLp t U) (fixedRankScaledFullJetLp t V)] with x hu hv hUV hs
    change fixedRankScaledFullJetLp t (U+V) x = (fixedRankScaledFullJetLp t U+fixedRankScaledFullJetLp t V) x
    rw [hUV,hs]
    change fixedRankScaledFullJet t (U.val+V.val) x =
      fixedRankScaledFullJetLp t U x+fixedRankScaledFullJetLp t V x
    rw [fixedRankScaledFullJet_add t (smoothFixedRank U) (smoothFixedRank V),hu,hv]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [fixedRankScaledFullJetLp_ae t U,fixedRankScaledFullJetLp_ae t (a • U),
      Lp.coeFn_smul a (fixedRankScaledFullJetLp t U)] with x hu hAu hs
    change fixedRankScaledFullJetLp t (a • U) x = (a • fixedRankScaledFullJetLp t U) x
    rw [hAu,hs]
    change fixedRankScaledFullJet t (a • (↑U : Amb n → FixedRank n rank)) x = a • fixedRankScaledFullJetLp t U x
    rw [fixedRankScaledFullJet_smul t a (smoothFixedRank U),hu]

def fixedRankSobolevSpace (n rank : ℕ) (t : ℝ) : Submodule ℝ (Lp (FixedRankValueJet n rank) 2 (round n)) :=
  (fixedRankScaledFullJetLpLinear n rank t).range.topologicalClosure

instance fixedRankSobolevSpace_complete (n : ℕ) (t : ℝ) : CompleteSpace (fixedRankSobolevSpace n rank t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def fixedRankSobolevJet (n rank : ℕ) (t : ℝ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] fixedRankSobolevSpace n rank t :=
  (fixedRankScaledFullJetLpLinear n rank t).codRestrict _ (fun V =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ V))

theorem fixedRankSobolevJet_dense (n rank : ℕ) (t : ℝ) : DenseRange (fixedRankSobolevJet n rank t) := by
  intro x
  rw [closure_subtype]
  have hr : Subtype.val '' Set.range (fixedRankSobolevJet n rank t) =
      Set.range (fixedRankScaledFullJetLpLinear n rank t) := by
    rw [← Set.range_comp]
    rfl
  rw [hr]
  exact x.property

theorem fixedRankSobolevJet_norm {t : ℝ} (ht : 0 ≤ t) (V : SmoothFixedRankFields n rank) :
    ‖fixedRankSobolevJet n rank t V‖ = fixedRankRoundH1 t V.val := by
  change ‖fixedRankScaledFullJetLp t V‖ = _
  rw [← Real.sqrt_sq (norm_nonneg (fixedRankScaledFullJetLp t V)),hilbert_Lp_normSq]
  have he : (fun x => ‖fixedRankScaledFullJetLp t V x‖^2) =ᵐ[round n]
      (fun x => ‖fixedRankScaledFullJet t V.val x‖^2) :=
    (fixedRankScaledFullJetLp_ae t V).mono (fun _ hx => congrArg (fun z : FixedRankValueJet n rank => ‖z‖^2) hx)
  rw [integral_congr_ae he]
  have hj (x : Amb n) :
      ‖fixedRankScaledFullJet t V.val x‖^2 = ‖fixedRankJet V.val x‖^2+t⁻¹*‖V.val x‖^2 := by
    unfold fixedRankScaledFullJet
    rw [fixedRankScaledCutJet_normSq ht,one_pow,one_mul]
  simp_rw [hj]
  have hJ : Integrable (fun x => ‖fixedRankJet V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((fixedRankJet_continuous (smoothFixedRank V)).norm.pow 2)
  have hV : Integrable (fun x => ‖V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((smoothFixedRank V).continuous.norm.pow 2)
  rw [integral_add hJ (hV.const_mul _),integral_const_mul]
  rfl

theorem fixedRankSobolevJet_inner {t : ℝ} (_ht : 0 ≤ t) (U V : SmoothFixedRankFields n rank) :
    ⟪fixedRankSobolevJet n rank t U,fixedRankSobolevJet n rank t V⟫_ℝ =
      ∫ x,⟪fixedRankScaledFullJet t U.val x,fixedRankScaledFullJet t V.val x⟫_ℝ ∂round n := by
  change ⟪fixedRankScaledFullJetLp t U,fixedRankScaledFullJetLp t V⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fixedRankScaledFullJetLp_ae t U,fixedRankScaledFullJetLp_ae t V] with x hU hV
  change ⟪fixedRankScaledFullJetLp t U x,fixedRankScaledFullJetLp t V x⟫_ℝ = _
  rw [hU,hV]

theorem fixedRankSobolevJet_as_load (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U V : SmoothFixedRankFields n rank) :
    ⟪fixedRankSobolevJet n rank t U,fixedRankSobolevJet n rank t V⟫_ℝ =
      roundFixedRankPair n (fixedRankJetTest t (fun _ => 1) U.val) V.val := by
  rw [fixedRankSobolevJet_inner ht,fixedRankJetTest_pair_cutJet hn ht contDiff_const (smoothFixedRank U) (smoothFixedRank V)]
  rfl

/-- Same actual smooth graph closure, at scale one. -/
def fixedRankRoundH1JetClosure (n rank:ℕ):Submodule ℝ (Lp (FixedRankValueJet n rank) 2 (round n)):=
  fixedRankSobolevSpace n rank 1

theorem fixedRankRoundH1JetClosure_eq(n rank:ℕ):fixedRankRoundH1JetClosure n rank=fixedRankSobolevSpace n rank 1:=rfl

theorem fixedRankRoundH1JetClosure_mem {U:Amb n→FixedRank n rank}(hU:ContDiff ℝ ∞ U):
    let Z:=fixedRankScaledCutJet 1 (fun _=>1) U
    (memLp_roundSupport (round_support n)
      (fixedRankScaledCutJet_continuous 1 continuous_const hU)).toLp Z ∈ fixedRankRoundH1JetClosure n rank:=by
  intro Z
  exact (fixedRankSobolevJet n rank 1 ⟨U,hU⟩).property


end YauGap.Selection
