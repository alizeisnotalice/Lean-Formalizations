module
public import Gap.Selection.RankThreeUnscale
public import Gap.Selection.RotationTensorDistributionRescale

/-! # Rescaling the genuine rank-two Sobolev jet -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ}

theorem tensorRoundH1JetClosure_eq (n : ℕ) :
    tensorRoundH1JetClosure n = tensorSobolevSpace n 1 := by
  unfold tensorRoundH1JetClosure tensorSobolevSpace
  congr 1
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨U,rfl⟩
    exact ⟨⟨U.val,U.property⟩,rfl⟩
  · rintro _ ⟨U,rfl⟩
    exact Submodule.subset_span ⟨⟨U.val,U.property⟩,rfl⟩

def tensorRescale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n 1 :=
  ((scaleFirstSquare (Real.sqrt t)).comp (tensorSobolevSpace n t).subtypeL).codRestrict _
    (fun U => (tensorRoundH1JetClosure_eq n) ▸ tensorRescaleJet_mem ht U)

theorem tensorRescale_eq {t : ℝ} (ht : 0 < t) (W : SmoothTensorFields n) :
    tensorRescale n ht (tensorSobolevJet n t W) = tensorSobolevJet n 1 W :=
  Subtype.ext (tensorRescaleJet_smooth ht W)

theorem tensorUnscale_mem {t : ℝ} (ht : 0 < t) (Y : tensorSobolevSpace n 1) :
    scaleFirstSquare (Real.sqrt t⁻¹) Y.val ∈ tensorSobolevSpace n t := by
  let A : Lp (TensorValueJet n) 2 (round n) →L[ℝ] Lp (TensorValueJet n) 2 (round n) :=
    scaleFirstSquare (Real.sqrt t⁻¹)
  have hc : IsClosed {x : tensorSobolevSpace n 1 | A x.val ∈ tensorSobolevSpace n t} :=
    (Submodule.isClosed_topologicalClosure _).preimage (A.continuous.comp continuous_subtypeVal)
  exact (tensorSobolevJet_dense n 1).induction_on Y hc (fun W => by
    change scaleFirstSquare (Real.sqrt t⁻¹) (tensorScaledFullJetLp 1 W) ∈ tensorSobolevSpace n t
    rw [← tensorRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]
    exact (tensorSobolevJet n t W).property)

def tensorUnscale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    tensorSobolevSpace n 1 →L[ℝ] tensorSobolevSpace n t :=
  ((scaleFirstSquare (Real.sqrt t⁻¹)).comp (tensorSobolevSpace n 1).subtypeL).codRestrict _
    (tensorUnscale_mem ht)

theorem tensorUnscale_eq {t : ℝ} (ht : 0 < t) (W : SmoothTensorFields n) :
    tensorUnscale n ht (tensorSobolevJet n 1 W) = tensorSobolevJet n t W := by
  apply Subtype.ext
  change scaleFirstSquare (Real.sqrt t⁻¹) (tensorScaledFullJetLp 1 W) = tensorScaledFullJetLp t W
  rw [← tensorRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]

theorem tensorUnscale_rescale {t : ℝ} (ht : 0 < t) (Y : tensorSobolevSpace n t) :
    tensorUnscale n ht (tensorRescale n ht Y) = Y :=
  Subtype.ext (scaleFirstSquare_inverse ht Y.val)

end YauGap.Geometry
