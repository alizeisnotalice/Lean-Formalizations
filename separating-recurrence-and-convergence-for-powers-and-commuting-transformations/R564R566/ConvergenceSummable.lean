module
public import R564R566.ConvergenceParameters
@[expose] public section
noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace PTZ.R564R566

theorem exp_linear_summable {δ:ℝ} (hδ:0 < δ) (C:ℝ) :
    Summable (fun i:ℕ=>C*Real.exp (-δ*(i:ℝ))) := by
  have h := (summable_geometric_of_lt_one (Real.exp_nonneg (-δ)) (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C
  simpa only [←Real.exp_nat_mul,mul_comm (-(δ))] using h

theorem stageH_weighted_ratio {r:ℕ} {D u v A:ℝ} (hA:0 ≤ A)
    (hD:A*(1+Real.log (1+(r:ℝ))) ≤ D) (hδ:1 ≤ (v-u)*A)
    (hu:0 < u) (huv:u < v) (hv:v < 1) :
    (r:ℝ)*(stageH D u:ℝ)/(stageH D v:ℝ) ≤ 2*Real.exp (-(v-u)*A) := by
  have hl : 0 ≤ Real.log (1+(r:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hD0 : 0 ≤ D := (mul_nonneg hA (by linarith)).trans hD
  have hlog : Real.log (1+(r:ℝ)) ≤ (v-u)*A*Real.log (1+(r:ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right hδ hl
  have hd : (v-u)*(A*(1+Real.log (1+(r:ℝ)))) ≤ (v-u)*D :=
    mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr huv.le)
  have hd' : -(v-u)*D ≤ -(v-u)*A-Real.log (1+(r:ℝ)) := by
    nlinarith
  rw [mul_div_assoc]
  calc
    _ ≤ (r:ℝ)*(2*Real.exp (-(v-u)*D)) := mul_le_mul_of_nonneg_left (stageH_ratio hD0 hu huv hv) (by positivity)
    _ ≤ (r:ℝ)*(2*Real.exp (-(v-u)*A-Real.log (1+(r:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd') (by norm_num)) (by positivity)
    _ = 2*Real.exp (-(v-u)*A)*((r:ℝ)/(1+(r:ℝ))) := by
      rw [Real.exp_sub,Real.exp_log (by positivity)];ring
    _ ≤ 2*Real.exp (-(v-u)*A) := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem stageH_summable (r:ℕ→ℕ) (D:ℕ→ℝ)
    (hD:∀ i,((i+1:ℕ):ℝ)^2*(1+Real.log (1+(r i:ℝ))) ≤ D i)
    {u v:ℝ} (hu:0 < u) (huv:u < v) (hv:v < 1) :
    Summable (fun i=>(r i:ℝ)*(stageH (D i) u:ℝ)/(stageH (D i) v:ℝ)) := by
  have hδ : 0 < v-u := sub_pos.mpr huv
  apply (exp_linear_summable hδ 2).of_norm_bounded_eventually_nat
  obtain ⟨I,hI⟩:=exists_nat_gt ((v-u)⁻¹)
  filter_upwards [eventually_ge_atTop I] with i hi
  have hδI : (v-u)⁻¹ < (i+1:ℕ) := by
    refine hI.trans_le ?_
    exact_mod_cast (show I ≤ i+1 by omega)
  have hA : (i:ℝ) ≤ ((i+1:ℕ):ℝ)^2 := by push_cast;nlinarith
  have h1 : 1 ≤ (v-u)*((i+1:ℕ):ℝ)^2 := by
    have hδI' := mul_lt_mul_of_pos_left hδI hδ
    rw [mul_inv_cancel₀ hδ.ne'] at hδI'
    have h2 : ((i+1:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ)^2 := by push_cast;nlinarith
    exact hδI'.le.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (stageH_weighted_ratio (sq_nonneg _) (hD i) h1 hu huv hv).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

theorem stageJ_summable (M:ℕ→ℕ) (k:ℕ→ℕ) (hM:∀i,0 < M i)
    (hLog:∀i,((i+1:ℕ):ℝ)^2 ≤ extractionExponent (k i)*Real.log (M i:ℝ))
    {u v:ℝ} (hu:0 < u) (huv:u < v) (hv:v < 1) :
    Summable (fun i=>((stageJ (M i) (k i) u:ℝ)+(M i:ℝ))/(stageJ (M i) (k i) v:ℝ)) := by
  have hδ : 0 < v-u := sub_pos.mpr huv
  apply (exp_linear_summable hδ 4).of_norm_bounded_eventually_nat
  filter_upwards with i
  rw [Real.norm_of_nonneg (by positivity)]
  have hA : (i:ℝ) ≤ ((i+1:ℕ):ℝ)^2 := by push_cast;nlinarith
  exact (stageJ_ratio (hM i) hu huv hv).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hA.trans (hLog i)) hδ.le])) (by norm_num))

def convergenceBoxes (r:ℕ→ℕ) (D:ℕ→ℝ) (M k:ℕ→ℕ) (coeff:ℕ→ℕ→ℤ) (ord:ℕ→ℤ)
    (hD:∀i,0 ≤ D i) (hM:∀i,0 < M i) : ParameterBoxes where
  count:=r
  H u i:=stageH (D i) u
  J u i:=stageJ (M i) (k i) u
  coeff:=coeff
  orderCoeff:=ord
  orderMax:=M
  H_pos u i:=(stageH_bounds (hD i) u).1
  J_pos u i:=(hM i).trans_le (stageJ_bounds (hM i) u).1
  orderMax_pos:=hM

theorem convergenceBoxes_absorbs (r:ℕ→ℕ) (D:ℕ→ℝ) (M k:ℕ→ℕ) (coeff:ℕ→ℕ→ℤ) (ord:ℕ→ℤ)
    (hD:∀i,0 ≤ D i) (hM:∀i,0 < M i)
    (hScale:∀i,((i+1:ℕ):ℝ)^2*(1+Real.log (1+(r i:ℝ))) ≤ D i)
    (hLog:∀i,((i+1:ℕ):ℝ)^2 ≤ extractionExponent (k i)*Real.log (M i:ℝ)) :
    let B:=convergenceBoxes r D M k coeff ord hD hM
    Absorbs (boxRho B) (boxGamma B) (boxTerminals B) := by
  dsimp only
  apply corollary_boxes_actual
  intro u v hu huv hv
  exact (stageH_summable r D hScale hu huv hv).add (stageJ_summable M k hM hLog hu huv hv)

end PTZ.R564R566
