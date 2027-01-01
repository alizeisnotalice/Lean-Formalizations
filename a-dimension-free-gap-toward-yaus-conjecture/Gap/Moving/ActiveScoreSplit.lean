module

public import Gap.Moving.SpatialAveragingBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Split the log derivative of a moving average at an unsaturated
intermediate time and retain the actual nonnegative score accumulated
in that interval. -/
theorem active_scale_score_split {m w d : ℝ → ℝ} {t L κ : ℝ}
    (ht : 0 < t) (htL : t ≤ L)
    (hm : IntegrableOn (fun l => m l/l^97) (Ioi t)) (hEq : EqOn m w (Icc t L))
    (hDer : ∀ l ∈ Icc t L, HasDerivAt w (d l) l)
    (hPos : ∀ l ∈ Icc t L, 0 ≤ l*d l-κ*w l) :
    let v := scaleAverage m
    let b := fun l => (96-κ)*v l-96*m l
    let E := fun l => (l*d l-κ*w l)/l^97
    IntervalIntegrable E volume t L ∧
      b t = (96*t^96)*(∫ l in t..L, E l)+(t/L)^96*b L := by
  let v := scaleAverage m
  let B := fun l => (96-κ)*v l-96*m l
  let E := fun l => (l*d l-κ*w l)/l^97
  let f := fun l => w l/l^96
  let W := fun l => w l/l^97
  have hWc : ContinuousOn W (Icc t L) :=
    (show ContinuousOn w (Icc t L) from fun l hl => (hDer l hl).continuousAt.continuousWithinAt).div
      (continuousOn_id.pow 97) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  let Wext := IccExtend htL (fun l : Icc t L => W l)
  have hWx : Continuous Wext := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hWc)
  have hWe (l : ℝ) (hl : l ∈ Icc t L) : Wext l = W l := IccExtend_of_mem _ _ hl
  let F := fun l => f l+(96-κ)*∫ r in t..l, Wext r
  have hF (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt F (E l) l := by
    have hl₀ := (ht.trans_le hl.1).ne'
    have hf : HasDerivAt f ((l*d l-96*w l)/l^97) l := by
      have h := (hDer l hl).div (hasDerivAt_pow 96 l) (pow_ne_zero _ hl₀)
      change HasDerivAt f _ l at h
      convert h using 1
      norm_num
      rw [show l^96 = l^95*l by ring,show l^97 = l^95*l^2 by ring]
      field_simp [hl₀]
      <;> ring
    have h := hf.add ((hWx.integral_hasStrictDerivAt t l).hasDerivAt.const_mul (96-κ))
    change HasDerivAt F (_+(96-κ)*Wext l) l at h
    rw [hWe l hl] at h
    convert h using 1
    dsimp only [E,W]
    ring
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
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi hm htL
  have hWInt' : (∫ l in t..L, m l/l^97) = ∫ l in t..L, W l := by
    apply intervalIntegral.integral_congr
    intro l hl
    dsimp only [W]
    rw [hEq (uIcc_of_le htL ▸ hl)]
  rw [hWInt'] at hSplit
  dsimp only [F] at hDiff
  rw [intervalIntegral.integral_same,mul_zero,add_zero,hWInt] at hDiff
  have hmt := hEq (left_mem_Icc.mpr htL)
  have hmL := hEq (right_mem_Icc.mpr htL)
  have hL₀ := (ht.trans_le htL).ne'
  change IntervalIntegrable E volume t L ∧ B t = _ + (t/L)^96*B L
  refine ⟨hEI,?_⟩
  dsimp only [B,v,scaleAverage]
  rw [hDiff,hmt,hmL,← hSplit]
  dsimp only [f]
  rw [div_pow]
  field_simp [ht.ne',hL₀]
  <;> ring

end YauGap.Moving
