module
public import GapChallenge.Shards.Part12


/- Original independently audited shadow block: GapChallenge.Paper.FixedRankLocalizedJetTest -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- Smooth function representing the localized value and first jet
tested against the corresponding jet of another smooth field. -/
def fixedRankJetTest (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) (x : Amb n) : FixedRank n rank :=
  -((1/(2*(n : ℝ))) • ∑ p : RotationPlanes n, fixedRankLieDerivative (coordinateKilling p)
    (fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y) x) +
    (t⁻¹ * (χ x)^2) • U x

theorem fixedRankJetTest_smooth (t : ℝ) {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {U : Amb n → FixedRank n rank} (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (fixedRankJetTest t χ U) := by
  unfold fixedRankJetTest
  exact ((ContDiff.sum fun p _ => fixedRankLieDerivative_contDiff _
    ((hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU))).const_smul _).neg.add
    ((contDiff_const.mul (hχ.pow 2)).smul hU)

theorem fixedRankJetTest_pair (hn : 0 < n) (t : ℝ)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → FixedRank n rank}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundFixedRankPair n (fixedRankJetTest t χ U) V =
      (∫ x,(χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ ∂round n) +
      t⁻¹*(∫ x,(χ x)^2*⟪U x,V x⟫_ℝ ∂round n) := by
  let b := 1/(2*(n : ℝ))
  let P (p : RotationPlanes n) := fun y => (χ y)^2 • fixedRankLieDerivative (coordinateKilling p) U y
  let R (p : RotationPlanes n) x :=
    ⟪fixedRankLieDerivative (coordinateKilling p) (P p) x,V x⟫_ℝ
  let S (p : RotationPlanes n) x :=
    (χ x)^2*⟪fixedRankLieDerivative (coordinateKilling p) U x,
      fixedRankLieDerivative (coordinateKilling p) V x⟫_ℝ
  have hR (p : RotationPlanes n) : Integrable (R p) (round n) :=
    (Smoothing.round_param n).integrable
      ((fixedRankLieDerivative_contDiff _ ((hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU))).continuous.inner
        hV.continuous)
  have hS (p : RotationPlanes n) : Integrable (S p) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((fixedRankLieDerivative_contDiff (coordinateKilling p) hU).continuous.inner
        (fixedRankLieDerivative_contDiff (coordinateKilling p) hV).continuous))
  have hCalc (p : RotationPlanes n) : (∫ x,R p x ∂round n) = -(∫ x,S p x ∂round n) := by
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    have hp : ContDiff ℝ ∞ (P p) := (hχ.pow 2).smul (fixedRankLieDerivative_contDiff _ hU)
    have h := round_fixedRank_lie_green hn (e p.1) (e p.2) hp hV
    change (∫ x,R p x ∂round n) =
      -(∫ x,⟪P p x,fixedRankLieDerivative (coordinateKilling p) V x⟫_ℝ ∂round n) at h
    simpa only [P,real_inner_smul_left,S,smul_eq_mul] using h
  have hM : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  have hI : Integrable (fun x => -b*(∑ p : RotationPlanes n,R p x)) (round n) :=
    (integrable_finsetSum _ (fun p _ => hR p)).const_mul (-b)
  change (∫ x,⟪-(b • ∑ p : RotationPlanes n,fixedRankLieDerivative (coordinateKilling p) (P p) x)+
    (t⁻¹*(χ x)^2) • U x,V x⟫_ℝ ∂round n) = _
  simp only [inner_add_left,inner_neg_left,real_inner_smul_left,sum_inner]
  have hEq (x : Amb n) : (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ =
      b*∑ p : RotationPlanes n,S p x := by
    rw [fixedRankJet_inner]
    unfold S b
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLin (x : Amb n) :
      -(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪U x,V x⟫_ℝ =
        -b*(∑ p : RotationPlanes n,R p x)+t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by ring
  change (∫ x,-(b*(∑ p : RotationPlanes n,R p x))+t⁻¹*(χ x)^2*⟪U x,V x⟫_ℝ ∂round n) = _
  simp_rw [hLin]
  simp_rw [hEq]
  rw [integral_add hI (hM.const_mul t⁻¹),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun p _ => hR p),integral_finsetSum Finset.univ (fun p _ => hS p)]
  simp only [hCalc,Finset.sum_neg_distrib,mul_neg,neg_mul,neg_neg]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankLocalizedJetBound -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) (x : Amb n) :
    WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • U x,χ x • fixedRankJet U x)

theorem fixedRankScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → FixedRank n rank} (hU : ContDiff ℝ ∞ U) :
    Continuous (fixedRankScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (FixedRank n rank) (FixedRankLieJetSpace n rank)).comp
  exact ((hχ.const_mul _).smul hU.continuous).prodMk (hχ.smul (fixedRankJet_continuous hU))

theorem fixedRankScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → FixedRank n rank) (x : Amb n) :
    ⟪fixedRankScaledCutJet t χ U x,fixedRankScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • U x,(Real.sqrt t⁻¹*χ x) • V x⟫_ℝ +
    ⟪χ x • fixedRankJet U x,χ x • fixedRankJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪U x,V x⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪U x,V x⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem fixedRankScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → FixedRank n rank) (x : Amb n) :
    ‖fixedRankScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖fixedRankJet U x‖^2 + t⁻¹*‖U x‖^2) := by
  have h := fixedRankScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

theorem fixedRankJetTest_pair_cutJet (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → FixedRank n rank}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundFixedRankPair n (fixedRankJetTest t χ U) V =
      ∫ x,⟪fixedRankScaledCutJet t χ U x,fixedRankScaledCutJet t χ V x⟫_ℝ ∂round n := by
  have h₁ : Integrable (fun x => (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((fixedRankJet_continuous hU).inner (fixedRankJet_continuous hV)))
  have h₂ : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  rw [fixedRankJetTest_pair hn t hχ hU hV]
  simp_rw [fixedRankScaledCutJet_inner ht]
  rw [integral_add h₁ (h₂.const_mul t⁻¹),integral_const_mul]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankSmoothJet -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal
set_option maxHeartbeats 2400000
variable {n rank:ℕ}
abbrev SmoothFixedRankFields (n rank : ℕ) : Submodule ℝ (Amb n → FixedRank n rank) where
  carrier := {V | ContDiff ℝ ∞ V}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    change ContDiff ℝ ∞ (fun x => V x+W x)
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0 : FixedRank n rank))
    exact contDiff_const
  smul_mem' := by
    intro a V hV
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ (fun x => a • V x)
    exact hV.const_smul a

theorem smoothFixedRank (V : SmoothFixedRankFields n rank) : ContDiff ℝ ∞ V.val := V.property

theorem fixedRankLieDerivative_add_fields (K : End n) {V W : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankLieDerivative K (V+W) x = fixedRankLieDerivative K V x+fixedRankLieDerivative K W x := by
  have he : fderiv ℝ (V+W) x = fderiv ℝ V x + fderiv ℝ W x :=
    fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)
  have hAdd:ContDiff ℝ ∞ (V+W):=hV.add hW
  rw [fixedRankLieDerivative_decompose K hAdd x,fixedRankLieDerivative_decompose K hV x,fixedRankLieDerivative_decompose K hW x]
  rw [he]
  let L := fixedRankSlotCLM (k:=rank) K
  change fderiv ℝ V x (K x)+fderiv ℝ W x (K x) + L (V x+W x) =
    fderiv ℝ V x (K x)+L (V x) + (fderiv ℝ W x (K x)+L (W x))
  rw [map_add]
  abel

theorem fixedRankLieDerivative_smul_field (a : ℝ) (K : End n) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankLieDerivative K (a • V) x = a • fixedRankLieDerivative K V x := by
  have hMul:ContDiff ℝ ∞ (a•V):=hV.const_smul a
  rw [fixedRankLieDerivative_decompose K hMul x,fixedRankLieDerivative_decompose K hV x]
  rw [fderiv_const_smul (hV.differentiable (by simp) x) a]
  let L := fixedRankSlotCLM (k:=rank) K
  change a • fderiv ℝ V x (K x)+L (a • V x) = a • (fderiv ℝ V x (K x)+L (V x))
  rw [map_smul,smul_add]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankScaledJetSpace -/
section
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

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankWeightedPair -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankHeat_weighted_dual_pair (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N₁ N₂ : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDualF : FixedRankDualBound t (exponentialFixedRank (fun x => -φ x) F) N₁)
    (hDualG : FixedRankDualBound t (exponentialFixedRank φ G) N₂) :
    |roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)| ≤
      (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N₁*N₂ := by
  let r := l/2
  let U := fixedRankRotationHeat hn (Real.toNNReal r) F
  let V := fixedRankRotationHeat hn (Real.toNNReal r) G
  let X := exponentialFixedRank (fun x => -φ x) U
  let Y := exponentialFixedRank φ V
  let K := Real.sqrt (t⁻¹+2/r+2*Λ^2)*Real.exp (2*Λ^2*r)
  have hr : 0 < r := half_pos hl
  have hSmoothX : ContDiff ℝ ∞ X := exponentialFixedRank_smooth hφ.neg (fixedRankRotationHeat_contDiff hn _ hF)
  have hSmoothY : ContDiff ℝ ∞ Y := exponentialFixedRank_smooth hφ (fixedRankRotationHeat_contDiff hn _ hG)
  have hN₁ : fixedRankRoundL2 X ≤ K*N₁ :=
    fixedRankHeat_weighted_dual_to_mass hn hF hφ hΛ hr ht h₁ hφG hDualF
  have hNeg : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (fun y => -φ y) x‖ ≤ Λ := by
    intro x hx
    have hEq : gradS (fun y => -φ y) x = -gradS φ x := by
      have hD : fderiv ℝ (fun y => -φ y) x = -fderiv ℝ φ x := fderiv_neg (f := φ) (x := x)
      unfold gradS gradient
      rw [hD,map_neg,map_neg]
    rw [hEq,norm_neg]
    exact hφG x hx
  have hN₂ : fixedRankRoundL2 Y ≤ K*N₂ := by
    have he : (fun x : Amb n => -(-φ x)) = φ := funext fun x => neg_neg _
    simpa only [he] using fixedRankHeat_weighted_dual_to_mass hn hG hφ.neg hΛ hr ht h₂ hNeg
      (by simpa only [he] using hDualG)
  have hId : roundFixedRankPair n X Y = roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G) := by
    change roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) U) Y = _
    rw [roundFixedRankPair_exp_move,show exponentialFixedRank (fun x => -φ x) Y = V from exponentialFixedRank_cancel_neg φ V]
    have hSelf := roundFixedRankPair_heat_selfAdjoint hn (Real.toNNReal r) hF
      ((fixedRankRotationHeat_contDiff hn (Real.toNNReal r) hG))
    change _ = roundFixedRankPair n _ (fixedRankRotationHeat hn (Real.toNNReal l) _) 
    rw [← hSelf]
    have hSemi : fixedRankRotationHeat hn (Real.toNNReal r) V = fixedRankRotationHeat hn (Real.toNNReal l) G := by
      funext x
      have he := fixedRankRotationHeat_semigroup hn (Real.toNNReal r) (Real.toNNReal r) hG x
      rw [← Real.toNNReal_add hr.le hr.le,show r+r = l by unfold r; ring] at he
      exact he.symm
    rw [hSemi]
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hId]
  calc
    _ ≤ fixedRankRoundL2 X*fixedRankRoundL2 Y := roundFixedRankPair_abs_le X Y hSmoothX.continuous hSmoothY.continuous
    _ ≤ (K*N₁)*(K*N₂) := mul_le_mul hN₁ hN₂ (fixedRankRoundL2_nonneg Y) (mul_nonneg hK h₁)
    _ = _ := by
      have hK' : K^2 = (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l) := by
        unfold K
        rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_natCast_mul]
        have h₀ : (2:ℕ)*(2*Λ^2*r) = 2*Λ^2*l := by push_cast; unfold r; ring
        rw [h₀]
        have h₁' : 2/r = 4/l := by unfold r; ring
        rw [h₁']
      rw [show (K*N₁)*(K*N₂) = K^2*N₁*N₂ by ring,hK']

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankLocalizedPrimitive -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem roundFixedRankPair_heat_time_continuous (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hF : Continuous F) (hG : ContDiff ℝ ∞ G) :
    Continuous (fun r : ℝ => roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal r) G)) := by
  let T : ℝ → Amb n → ℝ := fun r x => ⟪F x,fixedRankRotationHeat hn (Real.toNNReal r) G x⟫_ℝ
  have hc : Continuous (Function.uncurry T) :=
    (hF.comp continuous_snd).inner (fixedRankRotationHeat_joint_continuous hn hG)
  exact (Smoothing.round_param n).continuous_integral hc

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankTimePair -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace Interval
set_option maxHeartbeats 2200000
variable {n rank:ℕ}
theorem fixedRankPair_timeIntegral {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → Amb n → FixedRank n rank} (hG : Continuous (Function.uncurry G))
    {W : Amb n → FixedRank n rank} (hW : Continuous W) :
    roundFixedRankPair n (fun x => ∫ r in 0..t,G r x) W =
      ∫ r in 0..t,roundFixedRankPair n (G r) W := by
  let P : Amb n × ℝ → ℝ := fun p => ⟪G p.2 p.1,W p.1⟫_ℝ
  have hP : Continuous P := (hG.comp continuous_swap).inner (hW.comp continuous_fst)
  change (∫ x, ⟪(∫ r in 0..t,G r x),W x⟫_ℝ ∂round n) = _
  simp only [intervalIntegral.integral_of_le ht]
  change _ = ∫ r,∫ x,P (x,r) ∂round n ∂volume.restrict (Ioc 0 t)
  let ν := volume.restrict (Ioc 0 t)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 t
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩))
  have hi := hP.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := innerSL ℝ (W x)
  let I : ℝ → ℝ × Amb n := fun r => (r,x)
  have hI : Continuous I := continuous_id.prodMk continuous_const
  have hC : Continuous (fun r => G r x) := Continuous.comp (g := Function.uncurry G) (f := I) hG hI
  calc
    _ = L (∫ r,G r x ∂ν) := real_inner_comm _ _
    _ = ∫ r,L (G r x) ∂ν := (L.integral_comp_comm (hC.intervalIntegrable 0 t).1).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change ⟪W x,G r x⟫_ℝ = ⟪G r x,W x⟫_ℝ
        exact real_inner_comm _ _

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankPrimitiveGreen -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankHeatPrimitiveSingle (hn : 0 < n) (L : ℝ) (V : Amb n → FixedRank n rank) : Amb n → FixedRank n rank :=
  fun x => ∫ l in 0..L,fixedRankRotationHeat hn (Real.toNNReal l) V x

theorem fixedRankHeatPrimitiveSingle_contDiff (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fixedRankHeatPrimitiveSingle hn L V) := by
  let W (x : Amb n) (A : End n) := fixedRankPullback A (V (A x))
  exact YauGap.Recovery.intervalIntegral_rotationHeat_contDiff (f := W) hn hL (fixedRankPullback_contDiff_param hV)

theorem fixedRankHeatPrimitive_green (hn : 0 < n) {L : ℝ} (hL₀ : 0 ≤ L)
    {F V : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V) :
    (∫ x,⟪fixedRankJet (fixedRankHeatPrimitiveSingle hn L F) x,fixedRankJet V x⟫_ℝ ∂round n) =
      roundFixedRankPair n F V -
        roundFixedRankPair n (fixedRankRotationHeat hn (Real.toNNReal L) F) V := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) F
  let G l := fixedRankCasimir (W l)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := fixedRankRotationHeat_contDiff hn _ hF
  have hWc : Continuous (Function.uncurry W) := fixedRankRotationHeat_joint_continuous hn hF
  have hG : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hF
  have hP := fixedRankHeatPrimitiveSingle_contDiff hn hL₀ hF
  change (∫ x,⟪fixedRankJet (fixedRankHeatPrimitiveSingle hn L F) x,fixedRankJet V x⟫_ℝ ∂round n) = _
  have he (Y Z : Amb n → FixedRank n rank) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
      roundFixedRankPair n Y (fixedRankHeatD Z) =
        ∫ x,⟪fixedRankJet Y x,fixedRankJet Z x⟫_ℝ ∂round n := by
    rw [roundFixedRankPair_comm]
    exact (round_fixedRankJet_green hn hZ hY).trans
      (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))
  rw [← he _ _ hP hV]
  change roundFixedRankPair n (fun x => ∫ l in 0..L,W l x) (fixedRankHeatD V) = _
  have hDv : Continuous (fixedRankHeatD V) := (fixedRankCasimir_contDiff hV).continuous.neg
  rw [fixedRankPair_timeIntegral hL₀ hWc hDv]
  have hx (l : ℝ) :
      roundFixedRankPair n (W l) (fixedRankHeatD V) = -roundFixedRankPair n (G l) V := by
    have hh := (he _ _ (hW l) hV).trans (round_fixedRankJet_green hn (hW l) hV).symm
    change _ = roundFixedRankPair n (fixedRankHeatD (W l)) V at hh
    rw [hh]
    unfold roundFixedRankPair fixedRankHeatD
    simp only [map_neg,inner_neg_left,integral_neg,G]
  simp_rw [hx]
  rw [intervalIntegral.integral_neg,← fixedRankPair_timeIntegral hL₀ hG hV.continuous]
  have hEq : (fun x => ∫ l in 0..L,G l x) = fun x => W L x - F x :=
    funext (fun y => fixedRankHeat_timeFTC hn hF y hL₀)
  rw [hEq]
  unfold roundFixedRankPair
  have h₁ : Integrable (fun x => ⟪W L x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hW L).continuous.inner hV.continuous)
  have h₂ : Integrable (fun x => ⟪F x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable (hF.continuous.inner hV.continuous)
  simp only [inner_sub_left]
  change -(∫ x, ⟪W L x,V x⟫_ℝ-⟪F x,V x⟫_ℝ ∂round n) =
    (∫ x,⟪F x,V x⟫_ℝ ∂round n) - ∫ x,⟪W L x,V x⟫_ℝ ∂round n
  rw [integral_sub h₁ h₂,neg_sub]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankPrimitiveDual -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- The nonlocalized primitive estimate has no singularity at zero time.
The generator part is tested against the heat difference, and the mass
part costs only the length divided by the norm scale. -/
theorem fixedRankPrimitive_dual_to_H1 (hn : 0 < n)
    {F : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F)
    {L t N : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hN : 0 ≤ N)
    (hDual : FixedRankDualBound t F N) :
    fixedRankRoundH1 t (fixedRankHeatPrimitiveSingle hn L F) ≤ (2+L/t)*N := by
  let X := fixedRankHeatPrimitiveSingle hn L F
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) X
  let P l := fixedRankRotationHeat hn (Real.toNNReal l) F
  let D := fixedRankRoundH1 t X
  have hX : ContDiff ℝ ∞ X := fixedRankHeatPrimitiveSingle_contDiff hn hL hF
  have hW (l : ℝ) : ContDiff ℝ ∞ (W l) := fixedRankRotationHeat_contDiff hn _ hX
  have hD : 0 ≤ D := fixedRankRoundH1_nonneg _ _
  have hWbound (l : ℝ) (hl : 0 ≤ l) : |roundFixedRankPair n F (W l)| ≤ N*D :=
    (hDual _ (hW l)).trans (mul_le_mul_of_nonneg_left (fixedRankRoundH1_heat_contract hn hX ht.le hl) hN)
  have hM : |roundFixedRankPair n X X| ≤ L*(N*D) := by
    change |roundFixedRankPair n (fun x => ∫ l in 0..L,P l x) X| ≤ _
    rw [fixedRankPair_timeIntegral hL (fixedRankRotationHeat_joint_continuous hn hF) hX.continuous]
    have he (l : ℝ) : roundFixedRankPair n (P l) X = roundFixedRankPair n F (W l) :=
      (roundFixedRankPair_heat_selfAdjoint hn _ hF hX).symm
    simp_rw [he,intervalIntegral.integral_of_le hL]
    have hI := (roundFixedRankPair_heat_time_continuous hn hF.continuous hX).intervalIntegrable (μ := volume) 0 L
    calc
      _ ≤ ∫ l in Ioc 0 L, |roundFixedRankPair n F (W l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 L)) (fun l => roundFixedRankPair n F (W l))
      _ ≤ ∫ _ : ℝ in Ioc 0 L, N*D :=
        integral_mono_ae hI.1.abs (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => hWbound l hl.1.le)
      _ = _ := by
        rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
          Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL),sub_zero,smul_eq_mul]
  have hK : (∫ x,⟪fixedRankJet X x,fixedRankJet X x⟫_ℝ ∂round n) ≤ 2*(N*D) := by
    rw [fixedRankHeatPrimitive_green hn hL hF hX,
      ← roundFixedRankPair_heat_selfAdjoint hn (Real.toNNReal L) hF hX]
    have h₁ := (le_abs_self (roundFixedRankPair n F X)).trans (hDual X hX)
    have h₂ := (neg_le_abs (roundFixedRankPair n F (W L))).trans (hWbound L hL)
    change roundFixedRankPair n F X-roundFixedRankPair n F (W L) ≤ _
    linarith only [h₁,h₂]
  have he : D^2 = (∫ x,⟪fixedRankJet X x,fixedRankJet X x⟫_ℝ ∂round n) +
      t⁻¹*roundFixedRankPair n X X := by
    unfold D fixedRankRoundH1 roundFixedRankPair
    simp only [real_inner_self_eq_norm_sq]
    exact Real.sq_sqrt (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg (fun _ => sq_nonneg _))))
  have hB : D^2 ≤ ((2+L/t)*N)*D := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM) (inv_nonneg.mpr ht.le)
    exact (add_le_add hK hh).trans_eq (by simp only [div_eq_mul_inv]; ring)
  change D ≤ (2+L/t)*N
  by_cases hD₀ : D = 0
  · rw [hD₀]
    positivity
  · exact le_of_mul_le_mul_right ((pow_two D).symm.trans_le hB) (lt_of_le_of_ne hD (Ne.symm hD₀))

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankMovingBand -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem exponentialFixedRank_zero (F : Amb n → FixedRank n rank) : exponentialFixedRank (fun _ => 0) F = F := by
  funext x
  change Real.exp 0 • F x = F x
  rw [Real.exp_zero,one_smul]

theorem fixedRankHeat_endpoint_dual_bound (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {L t N₁ N₂ : ℝ} (hL : 0 < L) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hD₁ : FixedRankDualBound t F N₁) (hD₂ : FixedRankDualBound t G N₂) :
    L*|roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal L) G)| ≤ (4+L/t)*N₁*N₂ := by
  have hGrad (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : ‖gradS (fun _ : Amb n => (0:ℝ)) x‖ ≤ 0 := by
    unfold gradS gradient
    rw [fderiv_const_apply,map_zero,map_zero,norm_zero]
  have h := fixedRankHeat_weighted_dual_pair hn hF hG (φ := fun _ => 0) contDiff_const
    (Λ := 0) (show 0 ≤ (0:ℝ) from le_rfl) hL ht h₁ h₂ hGrad
    (by simpa only [neg_zero,exponentialFixedRank_zero] using hD₁)
    (by simpa only [exponentialFixedRank_zero] using hD₂)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_mul,Real.exp_zero,mul_one] at h
  refine (mul_le_mul_of_nonneg_left h hL.le).trans_eq ?_
  field_simp [hL.ne',ht.ne']
  ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankMovingJet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankPrimitive_pair_integral (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → FixedRank n rank} (hF : Continuous F) (hG : ContDiff ℝ ∞ G) :
    roundFixedRankPair n F (fixedRankHeatPrimitiveSingle hn L G) =
      ∫ l in 0..L, roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G) := by
  rw [roundFixedRankPair_comm]
  unfold fixedRankHeatPrimitiveSingle
  rw [fixedRankPair_timeIntegral hL (fixedRankRotationHeat_joint_continuous hn hG) hF]
  exact intervalIntegral.integral_congr (fun l _ => roundFixedRankPair_comm _ _)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankHeatDistribution -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankShiftLoad (t : ℝ) (U : SmoothFixedRankFields n rank) : SmoothFixedRankFields n rank :=
  ⟨fixedRankJetTest t (fun _ => 1) U.val,fixedRankJetTest_smooth t contDiff_const (smoothFixedRank U)⟩

theorem fixedRankShiftLoad_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U : SmoothFixedRankFields n rank) :
    FixedRankDualBound t (fixedRankShiftLoad t U).val ‖fixedRankSobolevJet n rank t U‖ := by
  intro V hV
  let W : SmoothFixedRankFields n rank := ⟨V,hV⟩
  change |roundFixedRankPair n (fixedRankJetTest t (fun _ => 1) U.val) W.val| ≤
    ‖fixedRankSobolevJet n rank t U‖ * fixedRankRoundH1 t W.val
  rw [← fixedRankSobolevJet_as_load hn ht U W,← fixedRankSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem fixedRank_primitive_pair_symm (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    roundFixedRankPair n F (fixedRankHeatPrimitiveSingle hn L G) =
      roundFixedRankPair n G (fixedRankHeatPrimitiveSingle hn L F) := by
  rw [fixedRankPrimitive_pair_integral hn hL hF.continuous hG,
    fixedRankPrimitive_pair_integral hn hL hG.continuous hF]
  apply intervalIntegral.integral_congr
  intro l _
  change roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G) =
    roundFixedRankPair n G (fixedRankRotationHeat hn (Real.toNNReal l) F)
  exact (roundFixedRankPair_heat_selfAdjoint hn _ hF hG).trans (roundFixedRankPair_comm _ _)

theorem fixedRank_primitive_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ K : fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t,
      ‖K‖ ≤ 2+L/t ∧ ∀ U : SmoothFixedRankFields n rank,
      K (fixedRankSobolevJet n rank t U) = fixedRankSobolevJet n rank t
        ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
          fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩ := by
  let J := fixedRankSobolevJet n rank t
  let P (U : SmoothFixedRankFields n rank) : SmoothFixedRankFields n rank :=
    ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
      fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩
  refine dense_symmetric_jet_operator_extension J (fixedRankSobolevJet_dense n rank t) (fun U => J (P U))
    (by positivity) ?_ ?_
  · intro U
    rw [fixedRankSobolevJet_norm ht.le (P U)]
    exact fixedRankPrimitive_dual_to_H1 hn (smoothFixedRank (fixedRankShiftLoad t U)) hL ht
      (norm_nonneg _) (fixedRankShiftLoad_dual hn ht.le U)
  · intro U V
    change ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
    rw [real_inner_comm (J V) (J (P U)),fixedRankSobolevJet_as_load hn ht.le V (P U),
      fixedRankSobolevJet_as_load hn ht.le U (P V)]
    exact fixedRank_primitive_pair_symm hn hL (smoothFixedRank (fixedRankShiftLoad t V))
      (smoothFixedRank (fixedRankShiftLoad t U))

/-- Actual primitive of the physical heat acting on the Sobolev-dual
distribution represented by a Riesz vector at scale `t`. -/
def fixedRankDistributionPrimitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t :=
  (fixedRank_primitive_distribution_exists (rank:=rank) hn ht hL).choose

end YauGap.Selection

end
end
