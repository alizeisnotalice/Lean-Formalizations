module

public import Gap.Selection.HeatBandGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Set
open scoped Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

private theorem summable_int_abs_exponential {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ ↦ Real.exp (-c*|(j:ℝ)|)) := by
  have hNat : Summable (fun j : ℕ ↦ Real.exp (-c*(j:ℝ))) :=
    by simpa only [mul_comm (-c)] using Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hNat

/-- The dyadic cost factor in (W16) has a summable Gaussian envelope with
growth bounded by an exponential of the shift, uniformly over the bands. -/
theorem moving_dual_band_gaussian_summation {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ L ≥ 0,
      let w (j : ℤ) := Real.sqrt (1+(2:ℝ)^j)*Real.exp (-c*(max 0 (|(j:ℝ)| *Real.log 2-L))^2)
      Summable w ∧ (∑' j,w j) ≤ C*Real.exp ((9/16)*L) := by
  let g (j : ℤ) := Real.exp (-(Real.log 2/16)*|(j:ℝ)|)
  have hg : Summable g := summable_int_abs_exponential (by positivity)
  have hg₀ (j : ℤ) : 0 ≤ g j := Real.exp_nonneg _
  let D := (9/16:ℝ)^2/(4*c)
  let C := 2*Real.exp D*(1+∑' j,g j)
  have hSUM : 0 ≤ ∑' j,g j := tsum_nonneg hg₀
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro L hL w
  let C' := 2*Real.exp (D+(9/16)*L)
  have hCut (j : ℤ) : w j ≤ C'*g j := by
    let X := |(j:ℝ)| *Real.log 2
    let δ := max 0 (X-L)
    have hX : 0 ≤ X := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
    have hLo : X ≤ L+δ := by
      have hh : X-L ≤ δ := le_max_right _ _
      linarith only [hh]
    have hExp (j : ℤ) : (2:ℝ)^j ≤ Real.exp (|(j:ℝ)| *Real.log 2) := by
      rw [← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (le_abs_self (j:ℝ)) (Real.log_nonneg (by norm_num)))
    have hE₀ : 1 ≤ Real.exp X := Real.one_le_exp hX
    have hRoot : Real.sqrt (1+(2:ℝ)^j) ≤ 2*Real.exp (X/2) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),mul_pow,← Real.exp_natCast_mul,show (2:ℕ) * (X/2) = X by simp; ring]
      have hz := hExp j
      nlinarith only [hz,hE₀]
    have hSq : (9/16:ℝ)*δ-c*δ^2 ≤ D := by
      have hh := mul_nonneg hc.le (sq_nonneg (δ-(9/16:ℝ)/(2*c)))
      unfold D
      field_simp [hc.ne'] at hh ⊢
      nlinarith only [hh]
    have hE : X/2-c*δ^2 ≤ D+(9/16)*L-X/16 := by linarith only [hSq,hLo]
    change Real.sqrt (1+(2:ℝ)^j)*Real.exp (-c*δ^2) ≤ C'*g j
    refine (mul_le_mul_of_nonneg_right hRoot (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    rw [show X/2+(-c)*δ^2 = X/2-c*δ^2 by ring]
    have hT := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num : (0:ℝ) ≤ 2)
    refine hT.trans_eq ?_
    unfold C' g X
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hG := hg.mul_left C'
  have hw : Summable w := Summable.of_nonneg_of_le (fun j ↦ by dsimp only [w]; positivity) hCut hG
  refine ⟨hw,(hw.tsum_le_tsum hCut hG).trans ?_⟩
  rw [tsum_mul_left]
  unfold C' C
  rw [Real.exp_add]
  have hcg : 0 ≤ 2*Real.exp D*Real.exp ((9/16)*L) := by positivity
  calc
    _ = (2*Real.exp D*Real.exp ((9/16)*L))*(∑' j,g j) := by ring
    _ ≤ (2*Real.exp D*Real.exp ((9/16)*L))*(1+∑' j,g j) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) hcg
    _ = _ := by ring

/-- The resulting growth in the Mellin variable is integrable against the
literal power law of Proposition 7.1. -/
theorem moving_dual_mellin_envelope_integrable :
    IntegrableOn (fun z : ℝ ↦ z^(-97 : ℝ)*(1+z)^(82 : ℝ)) (Ioi 1) := by
  let F (z : ℝ) := z^(-97 : ℝ)*(1+z)^(82 : ℝ)
  have hg : IntegrableOn (fun z : ℝ ↦ z^(-15 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hm : ContinuousOn F (Ioi 1) := (continuous_id.continuousOn.rpow_const
    (fun z hz ↦ Or.inl (zero_lt_one.trans (show 1 < z from hz)).ne')).mul
      (((continuous_const.add continuous_id : Continuous (fun z : ℝ ↦ 1+z)).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).continuousOn)
  apply (hg.const_mul (2^(82:ℝ))).mono' (hm.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz' : 1 < z := hz
  have hz₀ : 0 < z := zero_lt_one.trans hz'
  have h : (1+z)^(82:ℝ) ≤ (2*z)^(82:ℝ) := by
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hz']) (by norm_num)
  change ‖F z‖ ≤ (2^(82:ℝ))*z^(-15:ℝ)
  unfold F
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hz₀.le _)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz₀.le]
  rw [← mul_left_comm,← Real.rpow_add hz₀]
  norm_num

end YauGap.Geometry
