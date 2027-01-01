module

public import Gap.Moving.ScaleRates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- The actual saturated tail makes a positive boundary contribution at `U`.
The budget applies to the cutoff and to any dominated nonnegative remainder. -/
theorem spatial_averaging_budget {a d m : ℝ → ℝ} {t U s : ℝ}
    (ht : 0 < t) (htU : t ≤ U)
    (haD : ∀ l ∈ Icc t U, HasDerivAt a (d l) l)
    (hDpos : ∀ l ∈ Icc t U, 0 ≤ l*d l+48*a l)
    (hat : 0 ≤ a t) (haU : a U ≤ scaleCeiling s U)
    (ham : ∀ l ∈ Icc t U, a l ≤ m l)
    (hm : IntegrableOn (fun l => m l/l^97) (Ioi t))
    (hmU : ∀ l > U, m l = scaleCeiling s l) :
    IntervalIntegrable (fun l => (l*d l+48*a l)/l^97) volume t U ∧
    96*t^96 * (∫ l in t..U, (l*d l+48*a l)/l^97) ≤ 144*scaleAverage m t := by
  let F := fun l => a l/l^96
  let D := fun l => (l*d l-96*a l)/l^97
  have hU := ht.trans_le htU
  have haC : ContinuousOn a (Icc t U) := fun l hl => (haD l hl).continuousAt.continuousWithinAt
  have hpow (k : ℕ) : ∀ l ∈ Icc t U, l^k ≠ 0 := fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne'
  have hD : ∀ l ∈ Icc t U, HasDerivAt F (D l) l := by
    intro l hl
    have h := (haD l hl).div (hasDerivAt_pow 96 l) (hpow _ l hl)
    change HasDerivAt F _ l at h
    convert h using 1
    dsimp only [D]
    have hl₀ := (ht.trans_le hl.1).ne'
    norm_num
    rw [show l^96 = l^95*l by ring,show l^97 = l^95*l^2 by ring]
    field_simp [hl₀]
    <;> ring
  let aI := fun l => a l/l^97
  have hAI : ContinuousOn aI (Icc t U) := haC.div (continuousOn_id.pow 97) (hpow 97)
  have haI : IntervalIntegrable aI volume t U :=
    (uIcc_of_le htU ▸ hAI).intervalIntegrable
  let aExt := IccExtend htU (fun l : Icc t U => aI l)
  have hAE : Continuous aExt := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hAI)
  have hEq (l : ℝ) (hl : l ∈ Icc t U) : aExt l = aI l := IccExtend_of_mem _ _ hl
  let Fstar := fun l => F l + 144 * ∫ r in t..l, aExt r
  let Dstar := fun l => (l*d l+48*a l)/l^97
  have hdstar (l : ℝ) (hl : l ∈ Icc t U) : HasDerivAt Fstar (Dstar l) l := by
    have h := (hD l hl).add ((hAE.integral_hasStrictDerivAt t l).hasDerivAt.const_mul 144)
    change HasDerivAt Fstar (D l+144*aExt l) l at h
    rw [hEq l hl] at h
    convert h using 1
    dsimp only [Dstar,D,aI]
    ring
  have hMono : MonotoneOn Fstar (Icc t U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun l hl => (hdstar l hl).continuousAt.continuousWithinAt)
      (fun l hl => (hdstar l (interior_subset hl)).differentiableAt.differentiableWithinAt)
    intro l hl
    have hl' := interior_subset hl
    rw [(hdstar l hl').deriv]
    exact div_nonneg (hDpos l hl') (pow_nonneg (ht.trans_le hl'.1).le _)
  have hMono' : MonotoneOn Fstar (uIcc t U) := by rwa [uIcc_of_le htU]
  have hEd : EqOn (deriv Fstar) Dstar (uIcc t U) := by
    intro l hl
    rw [uIcc_of_le htU] at hl
    exact (hdstar l hl).deriv
  have hIs : IntervalIntegrable Dstar volume t U :=
    hMono'.intervalIntegrable_deriv.congr_uIoo (hEd.mono (by rw [uIoo_of_le htU,uIcc_of_le htU]; exact Ioo_subset_Icc_self))
  have hFs : Fstar t ≤ Fstar U := hMono (left_mem_Icc.mpr htU) (right_mem_Icc.mpr htU) htU
  have hFI := hMono'.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr hFs)] at hFI
  have he : (∫ l in t..U, Dstar l) ≤ F U-F t + 144*(∫ l in t..U, a l/l^97) := by
    have hr := hFI.2
    rw [intervalIntegral.integral_congr hEd] at hr
    have heq : (∫ r in t..U, aExt r) = ∫ r in t..U, a r/r^97 :=
      intervalIntegral.integral_congr (fun l hl => hEq l (uIcc_of_le htU ▸ hl))
    dsimp only [Fstar] at hr
    rw [intervalIntegral.integral_same,heq,mul_zero,add_zero] at hr
    linarith only [hr]
  have hM : (∫ l in t..U, a l/l^97) ≤ ∫ l in t..U, m l/l^97 := by
    have hm' : IntervalIntegrable (fun l => m l/l^97) volume t U :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htU).mpr (hm.mono_set Ioc_subset_Ioi_self)
    exact intervalIntegral.integral_mono_on htU haI hm' fun l hl =>
      div_le_div_of_nonneg_right (ham l hl) (pow_nonneg (ht.trans_le hl.1).le _)
  have htail : (∫ l in Ioi U, m l/l^97) = scaleCeiling s U/U^96/144 := by
    have heq : (∫ l in Ioi U, m l/l^97) = ∫ l in Ioi U, scaleCeiling s l/l^97 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun l hl => by rw [hmU l hl]
    have ht := scaleAverage_ceiling (s := s) hU
    unfold scaleAverage at ht
    rw [heq]
    apply (eq_div_iff (by norm_num : (144 : ℝ) ≠ 0)).mpr
    have h := congrArg (fun x : ℝ => x/U^96) ht
    rw [show (96 : ℝ) * U^96 * (∫ l in Ioi U, scaleCeiling s l/l^97) / U^96 =
      96 * (∫ l in Ioi U, scaleCeiling s l/l^97) by field_simp] at h
    rw [show (2/3 : ℝ)*scaleCeiling s U/U^96 = (2/3)*(scaleCeiling s U/U^96) by ring] at h
    linarith only [h]
  have hs := intervalIntegral.integral_Ioi_sub_Ioi hm htU
  have hFU : F U ≤ 144*(∫ l in Ioi U, m l/l^97) := by
    rw [htail]
    simp only [F]
    have h := div_le_div_of_nonneg_right haU (pow_nonneg hU.le 96)
    linarith only [h]
  have hFt : 0 ≤ F t := div_nonneg hat (pow_nonneg ht.le _)
  refine ⟨hIs,?_⟩
  rw [scaleAverage]
  calc
    _ ≤ (96*t^96)*(144*(∫ l in Ioi t, m l/l^97)) := by
      change (96*t^96)*(∫ l in t..U, Dstar l) ≤ _
      exact mul_le_mul_of_nonneg_left (by linarith only [he,hFU,hFt,hM,hs]) (by positivity)
    _ = _ := by ring

end YauGap.Moving
