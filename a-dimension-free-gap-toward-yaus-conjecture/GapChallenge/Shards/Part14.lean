module
public import GapChallenge.Shards.Part13
public import Gap.Paper.FixedRankPairDerivative
public import Gap.Geometry.RankThreeHorizontal
public import Mathlib.Algebra.Order.Chebyshev
public import Gap.Selection.UniformRoundResolvent
public import Gap.Recovery.PositiveTraceTensor
public import Gap.Selection.RankThreeJet
public import Gap.Core.Half
public import Gap.Recovery.RecoveryBracket
public import Gap.Recovery.GradientSequence
public import Gap.Recovery.RecoveryBandError
public import Gap.Geometry.RoughHeatJointJets
public import Gap.Geometry.RoundScalarHeatGradientTime
public import Gap.Endpoint.WeakHeatPrimitiveBound
public import Gap.Recovery.RecoveryProbability
public import Gap.Recovery.ChargeClippedCancellation
public import Gap.Endpoint.TangentMultiplier
public import Gap.Recovery.ChargeDyadicSum


/- Original independently audited shadow block: GapChallenge.Paper.FixedRankDistributionEndpoint -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankHeatEndField (hn : 0 < n) (L : ℝ) (U : SmoothFixedRankFields n rank) :
    SmoothFixedRankFields n rank :=
  ⟨fun x => L • fixedRankRotationHeat hn (Real.toNNReal L) U.val x,
    (fixedRankRotationHeat_contDiff hn _ (smoothFixedRank U)).const_smul L⟩

theorem fixedRankHeatEndField_pair (hn : 0 < n) (L : ℝ) (U V : SmoothFixedRankFields n rank) :
    roundFixedRankPair n U.val (fixedRankHeatEndField hn L V).val =
      L*roundFixedRankPair n U.val (fixedRankRotationHeat hn (Real.toNNReal L) V.val) := by
  unfold roundFixedRankPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => real_inner_smul_right _ _ _

theorem fixedRankHeatEndField_pair_symm (hn : 0 < n) (L : ℝ) (U V : SmoothFixedRankFields n rank) :
    roundFixedRankPair n U.val (fixedRankHeatEndField hn L V).val =
      roundFixedRankPair n V.val (fixedRankHeatEndField hn L U).val := by
  rw [fixedRankHeatEndField_pair,fixedRankHeatEndField_pair]
  exact congrArg (L*·) ((roundFixedRankPair_heat_selfAdjoint hn _ (smoothFixedRank U) (smoothFixedRank V)).trans
    (roundFixedRankPair_comm _ _))

theorem fixedRank_endpoint_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ∃ K : fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t,
      ‖K‖ ≤ 4+L/t ∧ ∀ U : SmoothFixedRankFields n rank,
      K (fixedRankSobolevJet n rank t U) = fixedRankSobolevJet n rank t
        (fixedRankHeatEndField hn L (fixedRankShiftLoad t U)) := by
  let J := fixedRankSobolevJet n rank t
  let P (U : SmoothFixedRankFields n rank) := fixedRankHeatEndField hn L (fixedRankShiftLoad t U)
  have hSym (U V : SmoothFixedRankFields n rank) : ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ := by
    rw [real_inner_comm (J V) (J (P U)),fixedRankSobolevJet_as_load hn ht.le V (P U),
      fixedRankSobolevJet_as_load hn ht.le U (P V)]
    exact fixedRankHeatEndField_pair_symm hn L (fixedRankShiftLoad t V) (fixedRankShiftLoad t U)
  refine dense_symmetric_jet_operator_extension J (fixedRankSobolevJet_dense n rank t) (fun U => J (P U))
    (by positivity) ?_ hSym
  intro U
  have hPair (V : SmoothFixedRankFields n rank) :
      |⟪J (P U),J V⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖J V‖ := by
    rw [hSym,fixedRankSobolevJet_as_load hn ht.le U (P V)]
    change |roundFixedRankPair n (fixedRankShiftLoad t U).val
      (fixedRankHeatEndField hn L (fixedRankShiftLoad t V)).val| ≤ _
    rw [fixedRankHeatEndField_pair,abs_mul,abs_of_nonneg hL.le]
    exact fixedRankHeat_endpoint_dual_bound hn
      (smoothFixedRank (fixedRankShiftLoad t U)) (smoothFixedRank (fixedRankShiftLoad t V))
      hL ht (norm_nonneg _) (norm_nonneg _) (fixedRankShiftLoad_dual hn ht.le U)
      (fixedRankShiftLoad_dual hn ht.le V)
  have hAll (x : fixedRankSobolevSpace n rank t) : |⟪J (P U),x⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖x‖ :=
    (fixedRankSobolevJet_dense n rank t).induction_on x
      (isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)) hPair
  have h := hAll (J (P U))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases h₀ : ‖J (P U)‖ = 0
  · rw [h₀]; positivity
  · exact le_of_mul_le_mul_right ((pow_two _).symm.trans_le h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))

/-- The bounded heat endpoint (LQ_L) acting on the same genuine Sobolev dual. -/
def fixedRankDistributionEnd (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t :=
  (fixedRank_endpoint_distribution_exists (rank:=rank) hn ht hL).choose

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankDistributionRescale -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankRescaleJet_smooth {t : ℝ} (ht : 0 < t) (U : SmoothFixedRankFields n rank) :
    scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t U) = fixedRankScaledFullJetLp 1 U := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (fixedRankScaledFullJetLp t U),
      fixedRankScaledFullJetLp_ae t U,fixedRankScaledFullJetLp_ae 1 U] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t U) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • ((Real.sqrt t⁻¹ * 1) • U.val x), (1:ℝ) • fixedRankJet U.val x) =
    ((Real.sqrt (1:ℝ)⁻¹*1) • U.val x,(1:ℝ) • fixedRankJet U.val x)
  rw [smul_smul,mul_one,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,inv_one,mul_one]
  rw [Real.sqrt_one]

theorem fixedRankRescaleJet_mem {t : ℝ} (ht : 0 < t) (U : fixedRankSobolevSpace n rank t) :
    scaleFirstSquare (Real.sqrt t) U.val ∈ fixedRankRoundH1JetClosure n rank := by
  let K := fixedRankRoundH1JetClosure n rank
  have hClosed : IsClosed {x : fixedRankSobolevSpace n rank t | scaleFirstSquare (Real.sqrt t) x.val ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((scaleFirstSquare (H := FixedRank n rank) (E := FixedRankLieJetSpace n rank) (μ := round n) (Real.sqrt t)).continuous.comp
        continuous_subtypeVal)
  exact (fixedRankSobolevJet_dense n rank t).induction_on U hClosed (fun V => by
    change scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t V) ∈ K
    rw [fixedRankRescaleJet_smooth ht]
    exact fixedRankRoundH1JetClosure_mem (smoothFixedRank V))

def fixedRankRescale (n rank : ℕ) {t : ℝ} (ht : 0 < t) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank 1 :=
  ((scaleFirstSquare (Real.sqrt t)).comp (fixedRankSobolevSpace n rank t).subtypeL).codRestrict _
    (fun U => (fixedRankRoundH1JetClosure_eq n rank) ▸ fixedRankRescaleJet_mem ht U)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankHorizontal -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Classical
set_option maxHeartbeats 1600000
variable {n k:ℕ}


def covDFixedRank (V:Amb n→FixedRank n k)(x u:Amb n):FixedRank n k:=
  fixedRankPullback (proj x) (fderiv ℝ V x (proj x u))

def fixedRankGradientSq (V:Amb n→FixedRank n k)(x:Amb n):ℝ:=
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑i,‖covDFixedRank V x (e i)‖^2

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankTangentProjection -/
section
@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry
set_option maxHeartbeats 1800000
variable {n rank:ℕ}

def fixedRankTangentProject (V:Amb n→FixedRank n rank)(x:Amb n):FixedRank n rank:=
  fixedRankPullback (proj x) (V x)

theorem fixedRankTangentProject_smooth {V:Amb n→FixedRank n rank}(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fixedRankTangentProject V):=fixedRankPullback_smooth contDiff_proj hV

theorem fixedRankTangentProject_tangent (hn:0<n)(V:Amb n→FixedRank n rank):
    TangentFixedRank (fixedRankTangentProject V):=by
  intro x hx
  exact fixedRankProject_idempotent hn hx (V x)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankTangentDual -/
section
@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry YauGap.Recovery
set_option maxHeartbeats 2200000
variable {n rank:ℕ}

def SmoothTangentFixedRank (n rank:ℕ):Submodule ℝ (Amb n→FixedRank n rank) where
  carrier:={V|ContDiff ℝ ∞ V∧TangentFixedRank V}
  add_mem':=by
    intro U V hU hV
    refine ⟨hU.1.add hV.1,?_⟩
    intro x hx
    change fixedRankPullback (proj x) (U x+V x)=U x+V x
    rw [map_add,hU.2 x hx,hV.2 x hx]
  zero_mem':=by
    refine ⟨contDiff_const,?_⟩
    intro x hx
    exact map_zero _
  smul_mem':=by
    intro r V hV
    refine ⟨hV.1.const_smul r,?_⟩
    intro x hx
    change fixedRankPullback (proj x) (r•V x)=r•V x
    rw [map_smul,hV.2 x hx]

theorem smoothTangentFixedRank(V:SmoothTangentFixedRank n rank):ContDiff ℝ ∞ V.val∧TangentFixedRank V.val:=V.property

def tangentFixedRankForget (n rank:ℕ):SmoothTangentFixedRank n rank→ₗ[ℝ]SmoothFixedRankFields n rank where
  toFun V:=⟨V.val,(smoothTangentFixedRank V).1⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def smoothFixedRankTangentProject (hn:0<n):SmoothFixedRankFields n rank→ₗ[ℝ]SmoothTangentFixedRank n rank where
  toFun W:=⟨fixedRankTangentProject W.val,fixedRankTangentProject_smooth (smoothFixedRank W),
    fixedRankTangentProject_tangent hn W.val⟩
  map_add' U V:=Subtype.ext (funext fun x=>by
    change fixedRankPullback (proj x) (U.val x+V.val x)=_
    exact map_add _ _ _)
  map_smul' a V:=Subtype.ext (funext fun x=>by
    change fixedRankPullback (proj x) (a•V.val x)=_
    exact map_smul _ _ _)

/-- The sphere covariant derivative plus the actual scaled value term. -/
def fixedRankCovariantHOne (t : ℝ) (V : Amb n → FixedRank n rank) : ℝ :=
  Real.sqrt (∫ x, fixedRankGradientSq V x+t⁻¹*‖V x‖^2 ∂round n)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankIntrinsicJet -/
section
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

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankIntrinsicReadout -/
section
@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Recovery YauGap.Moving
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
variable {n rank : ℕ}

/-- The actual intrinsic weak target is the closure of smooth tangent jets. -/
def fixedRankIntrinsicSpace (n rank : ℕ) (hn : 0 < n) (t : ℝ) :
    Submodule ℝ (Lp (FixedRankCovJet n rank) 2 (round n)) :=
  ((fixedRankCovJetLpLinear n rank t).comp
    ((tangentFixedRankForget n rank).comp (smoothFixedRankTangentProject hn))).range.topologicalClosure

def fixedRankIntrinsicJetLinear (n rank : ℕ) (hn : 0 < n) (t : ℝ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] fixedRankIntrinsicSpace n rank hn t :=
  let f := (fixedRankCovJetLpLinear n rank t).comp
    ((tangentFixedRankForget n rank).comp (smoothFixedRankTangentProject hn))
  f.codRestrict _ (fun W => Submodule.le_topologicalClosure _ ⟨W,rfl⟩)

instance (hn : 0 < n) (t : ℝ) : CompleteSpace (fixedRankIntrinsicSpace n rank hn t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Canonical norm-nonincreasing physical readout on the full actual Lie H¹ graph. -/
def fixedRankIntrinsicReadout (n rank : ℕ) (hn : 0 < n) (t : ℝ) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankIntrinsicSpace n rank hn t :=
  (fixedRankIntrinsicJetLinear n rank hn t).extendOfNorm (fixedRankSobolevJet n rank t)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankWeakPositiveTrace -/
section
@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set InnerProductSpace Geometry Moving Selection Recovery Endpoint Heat
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n rank:ℕ}
set_option maxHeartbeats 3500000

/-- Genuine covariant derivative coordinates, for any fixed covariant tensor rank. -/
def fixedRankCovariantJet (V:Amb n→FixedRank n rank)(x:Amb n):
    PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank):=
  WithLp.toLp 2 (fun i=>covDFixedRank V x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))

/-- Weak tangent tensor data in the closure of the original actual smooth
covariant derivative (not the larger Lie derivative norm). -/
def VolumeFixedRankCovariantHOne (Y:Amb n→FixedRank n rank)
    (g:Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank)):Prop:=
  MemLp Y 2 (round n) ∧ MemLp g 2 (round n) ∧
  ∃ U:ℕ→Amb n→FixedRank n rank,
    (∀j,ContDiff ℝ ∞ (U j)) ∧ (∀j,TangentFixedRank (U j)) ∧
    Tendsto (fun j=>∫x,‖U j x-Y x‖^2∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j=>∫x,‖fixedRankCovariantJet (U j) x-g x‖^2∂round n) atTop (𝓝 0)

end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Paper.Potential -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace YauGap.Paper
open YauGap.Selection YauGap.Moving YauGap.Geometry

/-- The full [0,3/5] band of the self-adjoint intrinsic realization.
Each frequency is given by the inverse of the shifted-resolvent eigenvalue minus one. -/
def InIntrinsicBand {n : ℕ} (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (z : Lp ℝ 2 (weighted ρ)) : Prop :=
  ∃ p : RoundDensityBounds ρ,
    let T := intrinsicCompact (by omega : 0 < n) p h
    ∀ i : T.SpectralIndex, (3/5:ℝ) < i.1⁻¹-1 → T.spectralBasis.repr z i = 0


end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RecoveryMeasurablePair -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Endpoint
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- A time-dependent physical activation law relative to the stress
measure. The real-valued density may be a Borel representative. -/
def recoveryPatchLaw (τ : Measure (Amb n)) (a : ℝ × Amb n → ℝ) (t : ℝ) :
    Measure (Amb n) :=
  τ.withDensity fun y => ENNReal.ofReal (a (t,y))

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RecoveryGradientList -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*}


/-- The part of a finite physical list used in the gradient step of
Proposition 9.1. The starting measures have real Borel densities with
respect to the same physical stress measure. -/
structure RecoveryGradientList (n : ℕ) (ι : Type*) where
  indices : Finset ι
  weight : ι → ℝ≥0∞
  T : ℝ
  s : ℝ
  scale_pos : 0 < s
  ρ : Amb n → ℝ
  density_continuous : Continuous ρ
  f : ι → Amb n → ℝ
  f_smooth : ∀ i, ContDiff ℝ ∞ (f i)
  b : ι → Amb n → ℝ
  b_continuous : ∀ i, Continuous (b i)
  charge : ∀ i x, ‖x‖ = Real.sqrt n → ρ x*b i x = -s*lapS (f i) x
  a : ι → ℝ × Amb n → ℝ
  a_measurable : ∀ i, Measurable (a i)
  patch_finite : ∀ i t, IsFiniteMeasure (recoveryPatchLaw (weighted ρ) (a i) t)

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def patch (i : ι) (t : ℝ) : Measure (Amb n) := recoveryPatchLaw (weighted L.ρ) (L.a i) t

def mass : ℝ≥0∞ := recoveryBracket L.indices L.weight L.T (fun i t => L.patch i t univ)

def displacementRow (d : ℝ) (i : ι) (t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (observedDisplacementTail (L.patch i t) (L.f i) t d r)

def displacement (d r : ℝ) : ℝ≥0∞ := recoveryBracket L.indices L.weight L.T (fun i t => L.displacementRow d i t r)

end RecoveryGradientList

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RecoveryForwardBudgets -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- Common forward heat and charge budgets for the single-row local
potentials. The source law can be the restriction of the original
positive common weight to the chosen central band. -/
structure ForwardChargeData (L : RecoveryGradientList n ι) (g V : ι → ℝ → Amb n → ℝ)
    (D B : ℝ) : Prop where
  charge : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
    Integrable (V i t) (weighted L.ρ) ∧ (0 ≤ᵐ[weighted L.ρ] V i t) ∧
    (∀ᵐ y ∂weighted L.ρ, V i t y = 0 → g i t y = 0) ∧
    Integrable (fun y => g i t y^2/V i t y) (weighted L.ρ)
  budget : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (∫ y,g i t y^2/V i t y ∂weighted L.ρ)) ≤ ENNReal.ofReal B
  source : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
    ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l x y ∂((weighted L.ρ).withDensity fun y => ENNReal.ofReal (V i t y))) ≤
        (D*L.s/t)*(t/l)^(51/100 : ℝ)
  target : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ l ∈ Ioc 0 t,
    ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l x y ∂L.patch i t) ≤ (D*L.s/t)*(t/l)^(51/100 : ℝ)

end RecoveryGradientList

end YauGap.Recovery

end
end
