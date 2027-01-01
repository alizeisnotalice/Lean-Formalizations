module
public import Gap.Paper.FixedRankTangentDual
public import Gap.Selection.UniformRoundResolvent

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Recovery YauGap.Moving
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
variable {n rank : ℕ}

abbrev FixedRankCovJet (n rank : ℕ) :=
  WithLp 2 (FixedRank n rank × PiLp 2 (fun _ : Fin (n+2) => FixedRank n rank))

/-- Literal intrinsic covariant-gradient coordinates, with the same scaled value. -/
def fixedRankCovJetField (t : ℝ) (V : Amb n → FixedRank n rank) (x : Amb n) :
    FixedRankCovJet n rank :=
  WithLp.toLp 2 (Real.sqrt t⁻¹ • V x, WithLp.toLp 2 (fun i : Fin (n+2) =>
    covDFixedRank V x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)))

theorem fixedRankCovJetField_normSq {t : ℝ} (ht : 0 ≤ t)
    (V : Amb n → FixedRank n rank) (x : Amb n) :
    ‖fixedRankCovJetField t V x‖^2 = fixedRankGradientSq V x+t⁻¹*‖V x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt t⁻¹ • V x‖^2 +
    ‖(WithLp.toLp 2 (fun i : Fin (n+2) => covDFixedRank V x
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)))‖^2 = _
  have hD : ‖(WithLp.toLp 2 (fun i : Fin (n+2) => covDFixedRank V x
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)))‖^2 = fixedRankGradientSq V x := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hD,norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (inv_nonneg.mpr ht),add_comm]

theorem fixedRankCovJetField_continuous (t : ℝ) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) : Continuous (fixedRankCovJetField t V) := by
  apply (WithLp.prod_continuous_toLp 2 (FixedRank n rank)
    (PiLp 2 (fun _ : Fin (n+2) => FixedRank n rank))).comp
  have hVal : Continuous (fun x : Amb n => Real.sqrt t⁻¹ • V x) := by
    change Continuous (Real.sqrt t⁻¹ • V)
    exact hV.continuous.const_smul (Real.sqrt t⁻¹)
  apply hVal.prodMk
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2) => FixedRank n rank)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact (fixedRankPullback_smooth contDiff_proj
    ((hV.fderiv_right (by simp)).clm_apply (contDiff_proj.clm_apply contDiff_const))).continuous

theorem fixedRankCovJetField_add (t : ℝ) {V W : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankCovJetField t (V+W) x = fixedRankCovJetField t V x+fixedRankCovJetField t W x := by
  unfold fixedRankCovJetField
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact smul_add _ _ _
  · apply (WithLp.equiv 2 _).injective
    funext i
    change covDFixedRank (V+W) x _ = covDFixedRank V x _+covDFixedRank W x _
    unfold covDFixedRank
    rw [fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)]
    change fixedRankPullback (proj x) (fderiv ℝ V x _ + fderiv ℝ W x _) =
      fixedRankPullback (proj x) (fderiv ℝ V x _) + fixedRankPullback (proj x) (fderiv ℝ W x _)
    exact map_add _ _ _

theorem fixedRankCovJetField_smul (t a : ℝ) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankCovJetField t (a•V) x = a•fixedRankCovJetField t V x := by
  unfold fixedRankCovJetField
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change Real.sqrt t⁻¹ • (a • V x) = a • (Real.sqrt t⁻¹ • V x)
    exact smul_comm (Real.sqrt t⁻¹) a (V x)
  · apply (WithLp.equiv 2 _).injective
    funext i
    change covDFixedRank (a•V) x _ = a•covDFixedRank V x _
    unfold covDFixedRank
    rw [fderiv_const_smul (hV.differentiable (by simp) x) a]
    change fixedRankPullback (proj x) (a • fderiv ℝ V x _) = a • fixedRankPullback (proj x) (fderiv ℝ V x _)
    exact map_smul _ _ _

def fixedRankCovJetLp (t : ℝ) (V : SmoothFixedRankFields n rank) :
    Lp (FixedRankCovJet n rank) 2 (round n) :=
  (memLp_roundSupport (round_support n) (fixedRankCovJetField_continuous t (smoothFixedRank V))).toLp
    (fixedRankCovJetField t V.val)

theorem fixedRankCovJetLp_ae (t : ℝ) (V : SmoothFixedRankFields n rank) :
    fixedRankCovJetLp t V =ᵐ[round n] fixedRankCovJetField t V.val :=
  MemLp.coeFn_toLp _

def fixedRankCovJetLpLinear (n rank : ℕ) (t : ℝ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] Lp (FixedRankCovJet n rank) 2 (round n) where
  toFun := fixedRankCovJetLp t
  map_add' U V := by
    apply Lp.ext
    filter_upwards [fixedRankCovJetLp_ae t U,fixedRankCovJetLp_ae t V,
      fixedRankCovJetLp_ae t (U+V),Lp.coeFn_add (fixedRankCovJetLp t U) (fixedRankCovJetLp t V)] with x hU hV hUV hAdd
    change fixedRankCovJetLp t (U+V) x = (fixedRankCovJetLp t U+fixedRankCovJetLp t V) x
    rw [hUV,hAdd]
    change fixedRankCovJetField t (U.val+V.val) x = fixedRankCovJetLp t U x+fixedRankCovJetLp t V x
    rw [fixedRankCovJetField_add t (smoothFixedRank U) (smoothFixedRank V),hU,hV]
  map_smul' a U := by
    apply Lp.ext
    filter_upwards [fixedRankCovJetLp_ae t U,fixedRankCovJetLp_ae t (a•U),
      Lp.coeFn_smul a (fixedRankCovJetLp t U)] with x hU hAU hSmul
    change fixedRankCovJetLp t (a•U) x = (a•fixedRankCovJetLp t U) x
    rw [hAU,hSmul]
    change fixedRankCovJetField t (a • U.val) x = a • fixedRankCovJetLp t U x
    rw [fixedRankCovJetField_smul t a (smoothFixedRank U),hU]

theorem fixedRankCovJetLp_norm {t : ℝ} (ht : 0 < t) (V : SmoothFixedRankFields n rank) :
    ‖fixedRankCovJetLp t V‖ = fixedRankCovariantHOne t V.val := by
  rw [← Real.sqrt_sq (norm_nonneg (fixedRankCovJetLp t V)),hilbert_Lp_normSq,fixedRankCovariantHOne]
  congr 1
  apply integral_congr_ae
  filter_upwards [fixedRankCovJetLp_ae t V] with x hx
  rw [hx,fixedRankCovJetField_normSq ht.le]


end YauGap.Selection
