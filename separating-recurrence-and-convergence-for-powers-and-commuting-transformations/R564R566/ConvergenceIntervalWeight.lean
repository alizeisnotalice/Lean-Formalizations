module
public import R564R566.ConvergenceGeometry
public import R564R566.ParameterTheorem10
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace PTZ.R564R566

universe convU

def initialWeight {K:ℕ} (H:ℕ) (s:Fin K) : ℝ := if s.val<H then (H:ℝ)⁻¹ else 0

theorem initialWeight_nonneg {K H:ℕ} (s:Fin K) : 0 ≤ initialWeight H s := by
  unfold initialWeight
  split <;> positivity

theorem initialWeight_sum {K H:ℕ} (hH:0 < H) (hHK:H ≤ K) : ∑s:Fin K,initialWeight H s=1 := by
  unfold initialWeight
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>if i<H then (H:ℝ)⁻¹ else 0)]
  rw [←sum_filter]
  have he : (range K).filter (fun i=>i<H)=range H := by ext i;simp;omega
  rw [he,sum_const,card_range,nsmul_eq_mul]
  have h : (H:ℝ)≠0 := by exact_mod_cast hH.ne'
  exact mul_inv_cancel₀ h

theorem initialWeight_le {K H M:ℕ} (hM:0 < M) (hMH:M ≤ H) (s:Fin K) :
    initialWeight H s ≤ 1/(M:ℝ) := by
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hH0 : (M:ℝ) ≤ (H:ℝ) := by exact_mod_cast hMH
  unfold initialWeight;split
  · rw [one_div]
    exact (inv_le_inv₀ (hM0.trans_le hH0) hM0).mpr hH0
  · positivity

theorem stageJ_le_max (i:ℕ) (u:ℝ) :
    stageJ (convergenceM.{convU} i) (i+3) u ≤ stageJmax.{convU} i := by
  unfold stageJmax stageJ
  rw [parameterClip_eq (u:=1) (by norm_num) (by norm_num)]
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast convergenceM_pos.{convU} i)
  linarith [mul_le_mul_of_nonneg_left (parameterClip_bounds u).2 (extractionExponent_pos (i+3)).le]

theorem stageJmax_le_K (i:ℕ) :
    stageJmax.{convU} i ≤ extractionK (i+3) (convergenceM.{convU} i) := by
  unfold stageJmax stageJ extractionK
  rw [parameterClip_eq (u:=1) (by norm_num) (by norm_num),mul_one]
  apply Nat.floor_le_ceil

theorem stageJ_ge_M (i:ℕ) (u:ℝ) :
    convergenceM.{convU} i ≤ stageJ (convergenceM.{convU} i) (i+3) u :=
  (stageJ_bounds (convergenceM_pos.{convU} i) u).1

theorem initialWeight_stage_measurable (i K:ℕ) (s:Fin K) :
    Measurable (fun u:ℝ=>initialWeight (stageJ (convergenceM.{convU} i) (i+3) u) s) :=
  (measurable_of_countable (fun H:ℕ=>initialWeight H s)).comp (stageJ_measurable (convergenceM_pos.{convU} i) _)

theorem pi_weight_mass {I:Type*} [Fintype I] [DecidableEq I] {A:I→Type*} [∀i,Fintype (A i)]
    (w:∀i,A i→ℝ) (h:∀i,∑a,w i a=1) :
    ∑a:∀i,A i,∏ i,w i (a i)=1 := by
  classical
  rw [←Fintype.prod_sum]
  simp [h]

theorem pi_weight_nonneg {I:Type*} [Fintype I] {A:I→Type*} (w:∀i,A i→ℝ)
    (h:∀i a,0 ≤ w i a) (a:∀i,A i) : 0 ≤ ∏ i,w i (a i) :=
  prod_nonneg (fun i _=>h i (a i))

end PTZ.R564R566
