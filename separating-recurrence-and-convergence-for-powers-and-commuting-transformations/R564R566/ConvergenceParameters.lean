module
public import R564R566.ExtractionLemma
public import R564R566.BoxCorollary
public import Mathlib.MeasureTheory.Function.Floor
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace PTZ.R564R566

def parameterClip (u:ℝ) : ℝ := max 0 (min 1 u)

theorem parameterClip_bounds (u:ℝ) : 0 ≤ parameterClip u ∧ parameterClip u ≤ 1 := by
  unfold parameterClip
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem parameterClip_eq {u:ℝ} (h₁:0 ≤ u) (h₂:u ≤ 1) : parameterClip u=u := by
  rw [parameterClip,min_eq_right h₂,max_eq_right h₁]

theorem parameterClip_mono : Monotone parameterClip := fun _ _ h=>max_le_max_left _ (min_le_min_left _ h)

theorem parameterClip_measurable : Measurable parameterClip :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

def stageH (D:ℝ) (u:ℝ) : ℕ := Nat.floor (Real.exp ((1+parameterClip u)*D))

def stageJ (M k:ℕ) (u:ℝ) : ℕ := Nat.floor ((M:ℝ)^(1+extractionExponent k*parameterClip u))

theorem floor_large_bounds {x:ℝ} (hx:1 ≤ x) :
    0 < Nat.floor x ∧ x/2 ≤ (Nat.floor x:ℝ) ∧ (Nat.floor x:ℝ) ≤ x := by
  have h₁ : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have h₂ := Nat.lt_floor_add_one x
  have h₃ : (1:ℝ) ≤ (Nat.floor x:ℝ) := by exact_mod_cast h₁
  exact ⟨by omega,by linarith,Nat.floor_le (by linarith)⟩

theorem stageH_bounds {D:ℝ} (hD:0 ≤ D) (u:ℝ) :
    0 < stageH D u ∧
      Real.exp ((1+parameterClip u)*D)/2 ≤ (stageH D u:ℝ) ∧
      (stageH D u:ℝ) ≤ Real.exp ((1+parameterClip u)*D) := by
  apply floor_large_bounds
  rw [Real.one_le_exp_iff]
  exact mul_nonneg (by linarith [(parameterClip_bounds u).1]) hD

theorem stageH_mono {D:ℝ} (hD:0 ≤ D) : Monotone (stageH D) := by
  intro u v huv
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith [parameterClip_mono huv]) hD

theorem stageH_measurable (D:ℝ) : Measurable (stageH D) := by
  apply Measurable.nat_floor
  exact ((measurable_const.add parameterClip_measurable).mul_const D).exp

theorem stageJ_bounds {M k:ℕ} (hM:0 < M) (u:ℝ) :
    M ≤ stageJ M k u ∧
      (M:ℝ)^(1+extractionExponent k*parameterClip u)/2 ≤ (stageJ M k u:ℝ) ∧
      (stageJ M k u:ℝ) ≤ (M:ℝ)^(1+extractionExponent k*parameterClip u) := by
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hPow : (M:ℝ) ≤ (M:ℝ)^(1+extractionExponent k*parameterClip u) := by
    calc
      (M:ℝ)=(M:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [mul_nonneg (extractionExponent_pos k).le (parameterClip_bounds u).1])
  have hh:=floor_large_bounds (hM1.trans hPow)
  exact ⟨Nat.le_floor hPow,hh.2⟩

theorem stageJ_mono {M k:ℕ} (hM:0 < M) : Monotone (stageJ M k) := by
  intro u v huv
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM)
  linarith [mul_le_mul_of_nonneg_left (parameterClip_mono huv) (extractionExponent_pos k).le]

theorem stageJ_measurable {M:ℕ} (hM:0 < M) (k:ℕ) : Measurable (stageJ M k) := by
  unfold stageJ
  apply Measurable.nat_floor
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  simp_rw [Real.rpow_def_of_pos hM0]
  exact (measurable_const.mul (measurable_const.add (measurable_const.mul parameterClip_measurable))).exp

theorem stageH_ratio {D u v:ℝ} (hD:0 ≤ D) (hu:0 < u) (huv:u < v) (hv:v < 1) :
    (stageH D u:ℝ)/(stageH D v:ℝ) ≤ 2*Real.exp (-(v-u)*D) := by
  obtain ⟨hU,hUlo,hUhi⟩:=stageH_bounds hD u
  obtain ⟨hV,hVlo,hVhi⟩:=stageH_bounds hD v
  rw [parameterClip_eq hu.le (by linarith)] at hUhi
  rw [parameterClip_eq (by linarith) hv.le] at hVlo
  have hV' : 0 < (stageH D v:ℝ) := by exact_mod_cast hV
  apply (div_le_iff₀ hV').mpr
  refine hUhi.trans ?_
  have hE : Real.exp ((1+u)*D)=2*Real.exp (-(v-u)*D)*(Real.exp ((1+v)*D)/2) := by
    rw [show (1+u)*D=-(v-u)*D+(1+v)*D by ring,Real.exp_add]
    ring
  rw [hE]
  exact mul_le_mul_of_nonneg_left hVlo (by positivity)

theorem stageJ_ratio {M k:ℕ} (hM:0 < M) {u v:ℝ} (hu:0 < u) (huv:u < v) (hv:v < 1) :
    ((stageJ M k u:ℝ)+(M:ℝ))/(stageJ M k v:ℝ) ≤
      4*Real.exp (-(v-u)*(extractionExponent k*Real.log (M:ℝ))) := by
  obtain ⟨hU,hUlo,hUhi⟩:=stageJ_bounds (k:=k) hM u
  obtain ⟨hV,hVlo,hVhi⟩:=stageJ_bounds (k:=k) hM v
  rw [parameterClip_eq hu.le (by linarith)] at hUhi
  rw [parameterClip_eq (by linarith) hv.le] at hVlo
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hV' : 0 < (stageJ M k v:ℝ) := by exact_mod_cast (hM.trans_le hV)
  have hM' : (M:ℝ) ≤ (stageJ M k u:ℝ) := by exact_mod_cast hU
  apply (div_le_iff₀ hV').mpr
  have hE : 2*(M:ℝ)^(1+extractionExponent k*u)=
      (4*Real.exp (-(v-u)*(extractionExponent k*Real.log (M:ℝ))))*
        ((M:ℝ)^(1+extractionExponent k*v)/2) := by
    rw [Real.rpow_def_of_pos hM0,Real.rpow_def_of_pos hM0]
    rw [show Real.log (M:ℝ)*(1+extractionExponent k*u)=
      -(v-u)*(extractionExponent k*Real.log (M:ℝ))+Real.log (M:ℝ)*(1+extractionExponent k*v) by ring,Real.exp_add]
    ring
  calc
    _ ≤ 2*(M:ℝ)^(1+extractionExponent k*u) := by linarith
    _ = _ := hE
    _ ≤ _ := mul_le_mul_of_nonneg_left hVlo (by positivity)

end PTZ.R564R566
