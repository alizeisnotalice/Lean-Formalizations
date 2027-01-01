module

public import Gap.Moving.ActiveScoreSplit

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Positive derivative on a compact heat-time interval can be
integrated against the exact Mellin time weight without a separate
continuity hypothesis on the derivative. -/
theorem positive_derivative_interval_moment {q d : ℝ → ℝ} {t L : ℝ}
    (ht : 0 < t) (htL : t ≤ L)
    (hd : ∀ l ∈ Icc t L, HasDerivAt q (d l) l)
    (hPos : ∀ l ∈ Icc t L, 0 ≤ d l) :
    IntervalIntegrable (fun l => d l/l^96) volume t L ∧
      (∫ l in t..L, d l/l^96) = q L/L^96-q t/t^96+96*(∫ l in t..L, q l/l^97) := by
  let W := fun l => q l/l^97
  let G := fun l => q l/l^96
  let E := fun l => d l/l^96
  have hWc : ContinuousOn W (Icc t L) :=
    (show ContinuousOn q (Icc t L) from fun l hl => (hd l hl).continuousAt.continuousWithinAt).div
      (continuousOn_id.pow 97) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  let Wext := IccExtend htL (fun l : Icc t L => W l)
  have hWx : Continuous Wext := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hWc)
  have hWe (l : ℝ) (hl : l ∈ Icc t L) : Wext l = W l := IccExtend_of_mem _ _ hl
  let F := fun l => G l+96*∫ r in t..l, Wext r
  have hF (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt F (E l) l := by
    have hl₀ := (ht.trans_le hl.1).ne'
    have hf : HasDerivAt G ((l*d l-96*q l)/l^97) l := by
      have h := (hd l hl).div (hasDerivAt_pow 96 l) (pow_ne_zero _ hl₀)
      change HasDerivAt G _ l at h
      convert h using 1
      norm_num
      rw [show l^96 = l^95*l by ring,show l^97 = l^95*l^2 by ring]
      field_simp [hl₀]
      <;> ring
    have h := hf.add ((hWx.integral_hasStrictDerivAt t l).hasDerivAt.const_mul 96)
    change HasDerivAt F (_+96*Wext l) l at h
    rw [hWe l hl] at h
    convert h using 1
    dsimp only [E,W]
    rw [show l^97=l^96*l by ring]
    field_simp [hl₀]
    <;> ring
  have hMono : MonotoneOn F (Icc t L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun l hl => (hF l hl).continuousAt.continuousWithinAt)
      (fun l hl => (hF l (interior_subset hl)).differentiableAt.differentiableWithinAt)
    intro l hl
    have hl' := interior_subset hl
    rw [(hF l hl').deriv]
    exact div_nonneg (hPos l hl') (pow_nonneg (ht.trans_le hl'.1).le _)
  have hMono' : MonotoneOn F (uIcc t L) := by rwa [uIcc_of_le htL]
  have hDF : EqOn (deriv F) E (uIcc t L) := fun l hl => (hF l (uIcc_of_le htL ▸ hl)).deriv
  have hEI : IntervalIntegrable E volume t L := hMono'.intervalIntegrable_deriv.congr_uIoo
    (hDF.mono (by rw [uIoo_of_le htL,uIcc_of_le htL]; exact Ioo_subset_Icc_self))
  have hDiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun l hl => hF l (uIcc_of_le htL ▸ hl)) hEI
  have hWInt : (∫ l in t..L, Wext l) = ∫ l in t..L, W l :=
    intervalIntegral.integral_congr (fun l hl => hWe l (uIcc_of_le htL ▸ hl))
  dsimp only [F] at hDiff
  rw [intervalIntegral.integral_same,mul_zero,add_zero,hWInt] at hDiff
  refine ⟨hEI,hDiff.trans ?_⟩
  dsimp only [G,W]
  ring

end YauGap.Moving
