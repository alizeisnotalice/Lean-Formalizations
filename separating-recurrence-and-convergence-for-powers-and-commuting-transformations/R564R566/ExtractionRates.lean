module
public import R564R566.EqualWeightGeneric
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Finset Filter
namespace PTZ.R564R566

def extractionExponent (k:ℕ) : ℝ := ((Nat.cast 2:ℝ)^(k+5))⁻¹

theorem extractionExponent_literal (k:ℕ) : extractionExponent k=(2^(k+5):ℝ)⁻¹ := rfl
def extractionK (k M:ℕ) : ℕ := Nat.ceil ((M:ℝ)^(1+extractionExponent k))
def extractionL (k M:ℕ) : ℝ := (M:ℝ)^(1-extractionExponent k)
def extractionA (k:ℕ) : ℝ := 2*4^(k+1)
def extractionConstant (k:ℕ) : ℝ := 2*((k+2:ℕ):ℝ)^2*extractionA k+2
def extractionRootBound (k M:ℕ) : ℝ := extractionA k*(M:ℝ)^(-16*extractionExponent k)

theorem extractionExponent_pos (k:ℕ) : 0 < extractionExponent k := by unfold extractionExponent; positivity

theorem extractionExponent_cancel (k:ℕ) : 16*extractionExponent k*(2^(k+1):ℕ)=1 := by
  unfold extractionExponent
  push_cast
  rw [show k+5=(k+1)+4 by omega,pow_add]
  norm_num
  have h : (2:ℝ)^(k+1)≠0 := by positivity
  field_simp

theorem extractionK_bounds (k M:ℕ) (hM:0 < M) :
    0 < extractionK k M ∧
      (M:ℝ)^(1+extractionExponent k) ≤ (extractionK k M:ℝ) ∧
      (extractionK k M:ℝ) ≤ 2*(M:ℝ)^(1+extractionExponent k) := by
  let x := (M:ℝ)^(1+extractionExponent k)
  have hx : 1 ≤ x := by
    unfold x
    apply Real.one_le_rpow (by exact_mod_cast hM)
    linarith [extractionExponent_pos k]
  have h1 : (1:ℕ) ≤ Nat.ceil x := Nat.one_le_ceil_iff.mpr (by linarith)
  have h2 := Nat.le_ceil x
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  exact ⟨by simpa [extractionK,x] using h1,h2,by dsimp [extractionK];dsimp [x] at *;linarith⟩

theorem extraction_root_gate {Y:Type*} [Fintype Y] (k M:ℕ) (hM:0 < M)
    (hY:(Fintype.card Y:ℝ) ≤ (M:ℝ)^extractionExponent k) :
    2*((Fintype.card Y:ℝ)*4^(k+1)/(cyclicOrder k (extractionK k M):ℝ)) ≤
      extractionRootBound k M ^ (2^(k+1):ℕ) := by
  obtain ⟨hK,hKlo,hKhi⟩ := extractionK_bounds k M hM
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq : 0 < (cyclicOrder k (extractionK k M):ℝ) := by unfold cyclicOrder;positivity
  have hA : 1 ≤ extractionA k := by
    unfold extractionA
    have h : 1 ≤ (4:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
    linarith
  have hqlo : (M:ℝ)^(1+extractionExponent k) ≤ (cyclicOrder k (extractionK k M):ℝ) := by
    refine hKlo.trans ?_
    exact_mod_cast (show extractionK k M ≤ cyclicOrder k (extractionK k M) from by unfold cyclicOrder;rw [Nat.add_mul];omega)
  have hRatio : (Fintype.card Y:ℝ)/(cyclicOrder k (extractionK k M):ℝ) ≤ (M:ℝ)⁻¹ := by
    apply (div_le_iff₀ hq).mpr
    refine hY.trans ?_
    have he : (M:ℝ)^extractionExponent k=(M:ℝ)⁻¹*((M:ℝ)^(1+extractionExponent k)) := by
      rw [Real.rpow_add hM0,Real.rpow_one,←mul_assoc,inv_mul_cancel₀ hM0.ne',one_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_left hqlo (by positivity)
  have hPow : ((M:ℝ)^(-16*extractionExponent k))^(2^(k+1):ℕ)=(M:ℝ)⁻¹ := by
    rw [←Real.rpow_mul_natCast hM0.le]
    rw [show (-16*extractionExponent k)*(2^(k+1):ℕ) = -1 by linarith [extractionExponent_cancel k]]
    rw [Real.rpow_neg_one]
  unfold extractionRootBound
  rw [mul_pow,hPow]
  have hA' : extractionA k ≤ extractionA k^(2^(k+1):ℕ) := by
    calc
      _=extractionA k^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hA (Nat.one_le_pow _ _ (by omega))
  calc
    _=extractionA k*((Fintype.card Y:ℝ)/(cyclicOrder k (extractionK k M):ℝ)) := by unfold extractionA;ring
    _ ≤ extractionA k*(M:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hRatio (by positivity [hA])
    _ ≤ _ := mul_le_mul_of_nonneg_right hA' (by positivity)

theorem extraction_budget_gate {Y:Type*} [Fintype Y] (k M:ℕ) (hM:0 < M)
    (hY:(Fintype.card Y:ℝ) ≤ (M:ℝ)^extractionExponent k) :
    extractionBudget k (extractionK k M) Y (extractionRootBound k M) (extractionL k M) M ≤
      extractionConstant k*(M:ℝ)^(-extractionExponent k) := by
  obtain ⟨hK,hKlo,hKhi⟩ := extractionK_bounds k M hM
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hL : 0 < extractionL k M := by unfold extractionL;positivity
  have hK0 : 0 < (extractionK k M:ℝ) := by exact_mod_cast hK
  have he := extractionExponent_pos k
  let e := extractionExponent k
  have h1 : (Fintype.card Y:ℝ)*extractionRootBound k M*(cyclicOrder k (extractionK k M):ℝ)^2/
      (extractionK k M:ℝ)/extractionL k M ≤
      (2*((k+2:ℕ):ℝ)^2*extractionA k)*(M:ℝ)^(-e) := by
    have hh : ((cyclicOrder k (extractionK k M):ℝ)^2)/(extractionK k M:ℝ) =
      ((k+2:ℕ):ℝ)^2*(extractionK k M:ℝ) := by
        unfold cyclicOrder;push_cast;field_simp <;> ring
    rw [mul_div_assoc,hh]
    unfold extractionRootBound extractionL
    have hbound : (Fintype.card Y:ℝ)*(extractionA k*(M:ℝ)^(-16*e))*
        (((k+2:ℕ):ℝ)^2*(extractionK k M:ℝ)) ≤
        ((M:ℝ)^e)*(extractionA k*(M:ℝ)^(-16*e))*
          (((k+2:ℕ):ℝ)^2*(2*(M:ℝ)^(1+e))) := by
      have hA0 : 0 ≤ extractionA k := by unfold extractionA;positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right hY (mul_nonneg hA0 (Real.rpow_nonneg hM0.le _)))
        (mul_le_mul_of_nonneg_left hKhi (sq_nonneg _)) (by positivity) (by positivity)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hM0 _)).mpr
    refine hbound.trans ?_
    have hEq : (M:ℝ)^e*(extractionA k*(M:ℝ)^(-16*e))*
        (((k+2:ℕ):ℝ)^2*(2*(M:ℝ)^(1+e))) =
        (2*((k+2:ℕ):ℝ)^2*extractionA k)*(M:ℝ)^(1-14*e) := by
      calc
        _ = (2*((k+2:ℕ):ℝ)^2*extractionA k)*
            ((M:ℝ)^e*(M:ℝ)^(-16*e)*(M:ℝ)^(1+e)) := by ring
        _=_ := by rw [←Real.rpow_add hM0,←Real.rpow_add hM0]; congr 2;ring
    rw [hEq]
    have hPow : (M:ℝ)^(1-14*e) ≤ (M:ℝ)^(-e)*(M:ℝ)^(1-e) := by
      rw [←Real.rpow_add hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by dsimp [e];linarith)
    exact (mul_le_mul_of_nonneg_left hPow (by unfold extractionA;positivity)).trans_eq (by ring)
  have hh : extractionL k M/(M:ℝ)=(M:ℝ)^(-e) := by
    unfold extractionL
    calc
      (M:ℝ)^(1-extractionExponent k)/(M:ℝ) =
        (M:ℝ)^(1-extractionExponent k)/(M:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_sub hM0]
        congr 1
        dsimp [e];ring
  have h2 : 2*extractionL k M^2/(M:ℝ)/extractionL k M = 2*(M:ℝ)^(-e) := by
    calc
      _=2*(extractionL k M/(M:ℝ)) := by field_simp [hM0.ne',hL.ne']
      _=_ := by rw [hh]
  unfold extractionBudget extractionConstant
  rw [add_div,h2]
  dsimp [e] at h1 ⊢
  linarith

theorem extractionConstant_pos (k:ℕ) : 0 < extractionConstant k := by unfold extractionConstant extractionA;positivity

theorem extractionRate_tendsto (k:ℕ) :
    Tendsto (fun M:ℕ=>extractionConstant k*(M:ℝ)^(-extractionExponent k)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (extractionExponent_pos k)).comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.mul h

theorem extractionRate_small (k:ℕ) : ∃ M₀:ℕ,∀ M≥M₀,0 < M ∧
    extractionConstant k*(M:ℝ)^(-extractionExponent k) < 1/2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((extractionRate_tendsto k).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  exact ⟨max 1 N,fun M hM=>⟨by omega,hN M (le_trans (le_max_right _ _) hM)⟩⟩
end PTZ.R564R566
