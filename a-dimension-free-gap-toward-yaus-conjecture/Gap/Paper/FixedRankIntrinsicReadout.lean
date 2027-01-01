module
public import Gap.Paper.FixedRankIntrinsicJet
public import Gap.Selection.UniformRoundResolvent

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

theorem fixedRankIntrinsicJetLinear_norm (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothFixedRankFields n rank) :
    ‖fixedRankIntrinsicJetLinear n rank hn t V‖ ≤ ‖fixedRankSobolevJet n rank t V‖ := by
  change ‖fixedRankCovJetLp t (tangentFixedRankForget n rank (smoothFixedRankTangentProject hn V))‖ ≤ _
  rw [fixedRankCovJetLp_norm ht]
  exact fixedRankCovariantHOne_project_le hn ht ht₁ V

instance (hn : 0 < n) (t : ℝ) : CompleteSpace (fixedRankIntrinsicSpace n rank hn t) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Canonical norm-nonincreasing physical readout on the full actual Lie H¹ graph. -/
def fixedRankIntrinsicReadout (n rank : ℕ) (hn : 0 < n) (t : ℝ) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankIntrinsicSpace n rank hn t :=
  (fixedRankIntrinsicJetLinear n rank hn t).extendOfNorm (fixedRankSobolevJet n rank t)

theorem fixedRankIntrinsicReadout_smooth (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothFixedRankFields n rank) :
    fixedRankIntrinsicReadout n rank hn t (fixedRankSobolevJet n rank t V) =
      fixedRankIntrinsicJetLinear n rank hn t V :=
  LinearMap.extendOfNorm_eq (fixedRankSobolevJet_dense n rank t)
    ⟨1,fun W => by simpa only [one_mul] using fixedRankIntrinsicJetLinear_norm hn ht ht₁ W⟩ V

theorem fixedRankIntrinsicReadout_norm (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ‖fixedRankIntrinsicReadout n rank hn t‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (fixedRankSobolevJet_dense n rank t) zero_le_one
    (fun W => by simpa only [one_mul] using fixedRankIntrinsicJetLinear_norm hn ht ht₁ W)

end YauGap.Selection
