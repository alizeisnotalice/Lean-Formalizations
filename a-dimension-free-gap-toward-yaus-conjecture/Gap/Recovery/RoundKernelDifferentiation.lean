module

public import Gap.Recovery.RoundMarkov

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric InnerProductSpace Moving
open scoped ContDiff InnerProductSpace

def roundGradKernel {n : ℕ} (k : Amb n → Amb n → ℝ) (p : Amb n × Amb n) : Amb n :=
  gradS (fun x => k x p.2) p.1

theorem roundGradKernel_contDiff {n : ℕ} {k : Amb n → Amb n → ℝ}
    (hk : ContDiff ℝ ∞ (Function.uncurry k)) : ContDiff ℝ ∞ (roundGradKernel k) := by
  have hDiff : ContDiff ℝ ∞ (fun p : Amb n × Amb n => fderiv ℝ (fun x => k x p.2) p.1) := by
    apply contDiffOn_univ.mp
    have h := ContDiffOn.fderiv_left (u := univ) (s := univ) (n := ∞) isOpen_univ
      (hk.contDiffOn : ContDiffOn ℝ (∞ + 1) (Function.uncurry k) (univ ×ˢ univ))
    simpa only [univ_prod_univ] using h
  let G := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  exact (contDiff_roundProj.comp contDiff_fst).clm_apply (G.contDiff.comp hDiff)

theorem roundGrad_weighted_integral {n : ℕ} {k : Amb n → Amb n → ℝ}
    (hk : ContDiff ℝ ∞ (Function.uncurry k))
    {g : Amb n → ℝ} (hg : Integrable g (round n)) (x : Amb n) :
    gradS (fun r => ∫ y, g y • k r y ∂round n) x =
      ∫ y, g y • roundGradKernel k (x, y) ∂round n := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hSupport : ∀ᵐ y ∂round n, y ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  have hK : ContDiffOn ℝ 1 (Function.uncurry k) (univ ×ˢ S) :=
    (hk.of_le (by simp)).contDiffOn
  have hD := hasFDerivAt_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hSupport isOpen_univ hK hg (mem_univ x)
  let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fun y => fderiv ℝ (fun r => k r y) x
  have hDAll : ContinuousOn (Function.uncurry (fun r y => fderiv ℝ (fun r' => k r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hDC : ContinuousOn D S := hDAll.uncurry_left x (mem_univ x)
  have hI := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
      hSupport hDC hg
  unfold gradS
  rw [gradient, hD.fderiv]
  change L (∫ y, g y • D y ∂round n) =
    ∫ y, g y • L (D y) ∂round n
  rw [← L.integral_comp_comm hI]
  simp only [map_smul]

def roundLapPost {n : ℕ} (x : Amb n) : End n →L[ℝ] ℝ :=
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  (traceFiber n).comp ((C (proj x)).comp (C.flip (proj x)))

theorem roundLap_weighted_integral {n : ℕ} {k : Amb n → Amb n → ℝ}
    (hk : ContDiff ℝ ∞ (Function.uncurry k))
    {g : Amb n → ℝ} (hg : Integrable g (round n)) (x : Amb n) :
    lapS (fun r => ∫ y, g y • k r y ∂round n) x =
      ∫ y, g y • lapS (fun r => k r y) x ∂round n := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hSupport : ∀ᵐ y ∂round n, y ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  let KGrad := fun r y => roundGradKernel k (r,y)
  have hK : ContDiffOn ℝ 1 (Function.uncurry KGrad) (univ ×ˢ S) :=
    ((roundGradKernel_contDiff hk).of_le (by simp)).contDiffOn
  have hD := hasFDerivAt_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hSupport isOpen_univ hK hg (mem_univ x)
  let D := fun y => fderiv ℝ (fun r => KGrad r y) x
  have hDAll : ContinuousOn (Function.uncurry (fun r y => fderiv ℝ (fun r' => KGrad r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hDC : ContinuousOn D S := hDAll.uncurry_left x (mem_univ x)
  have hI := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
      hSupport hDC hg
  change roundLapPost x (fderiv ℝ (gradS (fun r => ∫ y, g y • k r y ∂round n)) x) =
    ∫ y, g y • roundLapPost x (D y) ∂round n
  rw [funext (roundGrad_weighted_integral hk hg), hD.fderiv, ← (roundLapPost x).integral_comp_comm hI]
  simp only [map_smul]

end YauGap.Recovery
