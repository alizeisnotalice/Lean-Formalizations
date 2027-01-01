module

public import Gap.Selection.DenseJetOperatorTo
public import Gap.Selection.RankOneWeakSource
public import Gap.Core.RankOne.Graph
public import Gap.Selection.LpFirstComponentScale

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.RankOne

open YauGap.Geometry YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem covD_add_fields {U V : Amb n → Amb n} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (x : Amb n) : covD (U+V) x = covD U x+covD V x := by
  unfold covD
  rw [fderiv_add (hU.differentiable (by simp) x) (hV.differentiable (by simp) x)]
  ext1 u
  change proj x (fderiv ℝ U x (proj x u)+fderiv ℝ V x (proj x u)) =
    proj x (fderiv ℝ U x (proj x u))+proj x (fderiv ℝ V x (proj x u))
  exact map_add _ _ _

theorem covD_smul_field (a : ℝ) {V : Amb n → Amb n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    covD (a • V) x = a • covD V x := by
  unfold covD
  rw [fderiv_const_smul (hV.differentiable (by simp) x) a]
  ext1 u
  change proj x (a • fderiv ℝ V x (proj x u)) = a • proj x (fderiv ℝ V x (proj x u))
  exact map_smul _ _ _

def nativeJet (t : ℝ) (V : Amb n → Amb n) (x : Amb n) : ValueJet n :=
  WithLp.toLp 2 (Real.sqrt t⁻¹ • V x,derivative V x)

theorem nativeJet_continuous (t : ℝ) {V : Amb n → Amb n} (hV : ContDiff ℝ ∞ V) :
    Continuous (nativeJet t V) :=
  (WithLp.prod_continuous_toLp 2 (Amb n) (TensorCoordinates n)).comp
    (((continuous_const (y := Real.sqrt t⁻¹)).smul hV.continuous).prodMk (derivative_continuous hV))

def nativeJetLp (t : ℝ) (V : SmoothTangent n) : Lp (ValueJet n) 2 (round n) :=
  (memLp_roundSupport (round_support n) (nativeJet_continuous t (smoothTangent V).1)).toLp
    (nativeJet t V.val)

theorem nativeJetLp_ae (t : ℝ) (V : SmoothTangent n) :
    nativeJetLp t V =ᵐ[round n] nativeJet t V.val := MemLp.coeFn_toLp _

def nativeJetLinear (n : ℕ) (t : ℝ) : SmoothTangent n →ₗ[ℝ] Lp (ValueJet n) 2 (round n) where
  toFun := nativeJetLp t
  map_add' U V := by
    apply Lp.ext
    filter_upwards [nativeJetLp_ae t (U+V),nativeJetLp_ae t U,nativeJetLp_ae t V,
      Lp.coeFn_add (nativeJetLp t U) (nativeJetLp t V)] with x huv hu hv hsum
    change nativeJetLp t (U+V) x = (nativeJetLp t U+nativeJetLp t V) x
    rw [huv,hsum]
    change nativeJet t (U.val+V.val) x = nativeJetLp t U x+nativeJetLp t V x
    rw [hu,hv]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹ • (U.val x+V.val x),Geometry.tensorCoordinates (covD (U.val+V.val) x)) =
      (Real.sqrt t⁻¹ • U.val x+Real.sqrt t⁻¹ • V.val x,
       Geometry.tensorCoordinates (covD U.val x)+Geometry.tensorCoordinates (covD V.val x))
    rw [covD_add_fields (smoothTangent U).1 (smoothTangent V).1,map_add,smul_add]
  map_smul' a V := by
    apply Lp.ext
    filter_upwards [nativeJetLp_ae t (a • V),nativeJetLp_ae t V,
      Lp.coeFn_smul a (nativeJetLp t V)] with x hav hv ha
    change nativeJetLp t (a • V) x = (a • nativeJetLp t V) x
    rw [hav,ha]
    change nativeJet t (a • V.val) x = a • nativeJetLp t V x
    rw [hv]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹ • (a • V.val x),Geometry.tensorCoordinates (covD (a • V.val) x)) =
      (a • (Real.sqrt t⁻¹ • V.val x),a • Geometry.tensorCoordinates (covD V.val x))
    rw [covD_smul_field a (smoothTangent V).1,map_smul,smul_comm (Real.sqrt t⁻¹) a]

theorem nativeJetLp_norm {t : ℝ} (ht : 0 ≤ t) (V : SmoothTangent n) :
    ‖nativeJetLp t V‖ = hOne t V.val := by
  rw [← Real.sqrt_sq (norm_nonneg (nativeJetLp t V)),hilbert_Lp_normSq]
  have he : (fun x => ‖nativeJetLp t V x‖^2) =ᵐ[round n] (fun x => ‖nativeJet t V.val x‖^2) :=
    (nativeJetLp_ae t V).mono (fun _ hx => congrArg (fun z : ValueJet n => ‖z‖^2) hx)
  rw [integral_congr_ae he]
  have h (x : Amb n) : ‖nativeJet t V.val x‖^2 = hsSq (covD V.val x)+t⁻¹*‖V.val x‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.sqrt t⁻¹ • V.val x‖^2+hsSq (covD V.val x) = _
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (inv_nonneg.mpr ht),add_comm]
  simp_rw [h]
  have hD : Integrable (fun x => hsSq (covD V.val x)) (round n) :=
    round_integrable_of_continuous (cont_hsSq (smoothTangent V).1)
  have hV : Integrable (fun x => ‖V.val x‖^2) (round n) :=
    round_integrable_of_continuous ((smoothTangent V).1.continuous.norm.pow 2)
  rw [integral_add hD (hV.const_mul _),integral_const_mul]
  rfl

theorem rankOneNativeJet_exists (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∃ P : rankThreeSobolevSpace n t →L[ℝ] Lp (ValueJet n) 2 (round n),
      ‖P‖ ≤ Real.sqrt 2 ∧ ∀ W : SmoothRankThreeFields n,
        P (rankThreeSobolevJet n t W) = nativeJetLp t (tangentReduce hn W) := by
  let J := rankThreeSobolevJet n t
  let K := (nativeJetLinear n t).comp (tangentReduce hn)
  have hBound (W : SmoothRankThreeFields n) : ‖K W‖ ≤ Real.sqrt 2*‖J W‖ := by
    change ‖nativeJetLp t (tangentReduce hn W)‖ ≤ _
    rw [nativeJetLp_norm ht.le,rankThreeSobolevJet_norm ht.le W]
    exact tangent_reduce_bound hn ht (smoothRankThree W)
  exact dense_jet_operator_extension_to J (rankThreeSobolevJet_dense n t) K (Real.sqrt_nonneg _) hBound

/-- Actual native covariant value and derivative of the vector component
of the rank-three jet, reduced to the tangent vector test graph. -/
def rankOneNativeJet (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    rankThreeSobolevSpace n t →L[ℝ] Lp (ValueJet n) 2 (round n) :=
  (rankOneNativeJet_exists hn ht).choose

theorem rankOneNativeJet_norm (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ‖rankOneNativeJet hn ht‖ ≤ Real.sqrt 2 := (rankOneNativeJet_exists hn ht).choose_spec.1

theorem rankOneNativeJet_eq (hn : 0 < n) {t : ℝ} (ht : 0 < t) (W : SmoothRankThreeFields n) :
    rankOneNativeJet hn ht (rankThreeSobolevJet n t W) = nativeJetLp t (tangentReduce hn W) :=
  (rankOneNativeJet_exists hn ht).choose_spec.2 W

theorem rankOneNativeJet_graph (hn : 0 < n) (Y : rankThreeSobolevSpace n 1) :
    rankOneNativeJet hn zero_lt_one Y ∈ graph n := by
  have hc : IsClosed {x : rankThreeSobolevSpace n 1 | rankOneNativeJet hn zero_lt_one x ∈ graph n} :=
    (Submodule.isClosed_topologicalClosure _).preimage (rankOneNativeJet hn zero_lt_one).continuous
  exact (rankThreeSobolevJet_dense n 1).induction_on Y hc (fun W => by
    change rankOneNativeJet hn zero_lt_one (rankThreeSobolevJet n 1 W) ∈ graph n
    rw [rankOneNativeJet_eq]
    let Z := tangentReduce hn W
    have h : nativeJet 1 Z.val = valueJet Z.val := by
      funext x
      unfold nativeJet valueJet
      rw [inv_one,Real.sqrt_one,one_smul]
    have h₁ : nativeJetLp 1 Z =
        (memLp_roundSupport (round_support n) (valueJet_cont (smoothTangent Z).1)).toLp (valueJet Z.val) := by
      apply Lp.ext
      exact (nativeJetLp_ae 1 Z).trans ((Filter.EventuallyEq.of_eq h).trans (MemLp.coeFn_toLp _).symm)
    change nativeJetLp 1 Z ∈ graph n
    rw [h₁]
    exact graph_mem (smoothTangent Z).1 (smoothTangent Z).2)

end YauGap.RankOne
