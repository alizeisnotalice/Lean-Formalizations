module
public import Gap.Paper.FixedRankLocalizedJetBound
public import Gap.Recovery.ObservedVectorLp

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

def fixedRankFullJet (V : Amb n → FixedRank n rank) (x : Amb n) :
    WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank) :=
  fixedRankScaledCutJet 1 (fun _ => 1) V x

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

theorem fixedRankFullJet_add {V W : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankFullJet (V+W) x = fixedRankFullJet V x+fixedRankFullJet W x := by
  have hJ : fixedRankJet (V+W) x = fixedRankJet V x+fixedRankJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) (V+W) x = _
    rw [fixedRankLieDerivative_add_fields _ hV hW,smul_add]
    rfl
  unfold fixedRankFullJet fixedRankScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt (1 : ℝ)⁻¹ * 1) • (V x+W x),(1 : ℝ) • (fixedRankJet V x+fixedRankJet W x)) =
    (((Real.sqrt (1 : ℝ)⁻¹ * 1) • V x + (Real.sqrt (1 : ℝ)⁻¹ * 1) • W x),
      (1 : ℝ) • fixedRankJet V x + (1 : ℝ) • fixedRankJet W x)
  simp only [smul_add]

theorem fixedRankFullJet_smul (a : ℝ) {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankFullJet (a • V) x = a • fixedRankFullJet V x := by
  have hJ : fixedRankJet (a • V) x = a • fixedRankJet V x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    change Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) (a • V) x = _
    rw [fixedRankLieDerivative_smul_field a _ hV]
    exact smul_comm _ _ _
  unfold fixedRankFullJet fixedRankScaledCutJet
  rw [hJ]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt (1 : ℝ)⁻¹ * 1) • (a • V x),(1 : ℝ) • (a • fixedRankJet V x)) =
    (a • ((Real.sqrt (1 : ℝ)⁻¹ * 1) • V x),a • ((1 : ℝ) • fixedRankJet V x))
  rw [smul_comm (Real.sqrt (1 : ℝ)⁻¹ * 1) a,smul_comm (1 : ℝ) a]

theorem fixedRankFullJet_memLp {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) :
    MemLp (fixedRankFullJet V) 2 (round n) :=
  memLp_roundSupport (round_support n) (fixedRankScaledCutJet_continuous 1 continuous_const hV)

def fixedRankFullJetLp (V : SmoothFixedRankFields n rank) :
    Lp (WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank)) 2 (round n) :=
  (fixedRankFullJet_memLp (smoothFixedRank V)).toLp (fixedRankFullJet V)

theorem fixedRankFullJetLp_ae (V : SmoothFixedRankFields n rank) :
    fixedRankFullJetLp V =ᵐ[round n] fixedRankFullJet V :=
  MemLp.coeFn_toLp _

def fixedRankFullJetLpLinear (n rank : ℕ) :
    SmoothFixedRankFields n rank →ₗ[ℝ] Lp (WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank)) 2 (round n) where
  toFun := fixedRankFullJetLp
  map_add' := by
    intro U V
    apply Lp.ext
    filter_upwards [fixedRankFullJetLp_ae U,fixedRankFullJetLp_ae V,fixedRankFullJetLp_ae (U+V),
      Lp.coeFn_add (fixedRankFullJetLp U) (fixedRankFullJetLp V)] with x hu hv hUV hs
    change fixedRankFullJetLp (U+V) x = (fixedRankFullJetLp U+fixedRankFullJetLp V) x
    rw [hUV,hs]
    change fixedRankFullJet (U.val+V.val) x =
      fixedRankFullJetLp U x+fixedRankFullJetLp V x
    rw [fixedRankFullJet_add (smoothFixedRank U) (smoothFixedRank V),hu,hv]
  map_smul' := by
    intro a U
    apply Lp.ext
    filter_upwards [fixedRankFullJetLp_ae U,fixedRankFullJetLp_ae (a • U),
      Lp.coeFn_smul a (fixedRankFullJetLp U)] with x hu hAu hs
    change fixedRankFullJetLp (a • U) x = (a • fixedRankFullJetLp U) x
    rw [hAu,hs]
    change fixedRankFullJet (a • (↑U : Amb n → FixedRank n rank)) x = a • fixedRankFullJetLp U x
    rw [fixedRankFullJet_smul a (smoothFixedRank U),hu]

theorem fixedRankFullJetLp_normSq (V : SmoothFixedRankFields n rank) :
    ‖fixedRankFullJetLp V‖^2 =
      (∫ x, ‖V.val x‖^2 ∂round n) + (∫ x, fixedRankLieEnergy V.val x ∂round n) := by
  rw [hilbert_Lp_normSq,integral_congr_ae ((fixedRankFullJetLp_ae V).mono fun _ hx => by rw [hx])]
  have he (x : Amb n) : ‖fixedRankFullJet V.val x‖^2 = ‖V.val x‖^2+fixedRankLieEnergy V.val x := by
    unfold fixedRankFullJet
    rw [fixedRankScaledCutJet_normSq zero_le_one,fixedRankJet_normSq]
    norm_num
    ring
  simp_rw [he]
  have hV : Integrable (fun x => ‖V.val x‖^2) (round n) :=
    round_integrable_of_continuous ((smoothFixedRank V).continuous.norm.pow 2)
  have hE : Integrable (fixedRankLieEnergy V.val) (round n) := by
    change Integrable (fun x => fixedRankLieEnergy V.val x) (round n)
    simp_rw [← fixedRankJet_normSq]
    exact round_integrable_of_continuous ((fixedRankJet_continuous (smoothFixedRank V)).norm.pow 2)
  exact integral_add hV hE


end YauGap.Geometry
