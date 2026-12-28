module
public import R564R566.ConvergenceSamples
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical
namespace PTZ.R564R566

universe convU

structure SelectedStage (P:ℕ→ℕ) (i:ℕ) where
  B : Finset (OffsetSample.{convU} i×RecentBlank.{convU} i)
  nonempty : B.Nonempty
  support : ∀a∈B,mixedOffsetWeight.{convU} i true a≠0
  uniqueColumn : ∀a∈B,∀b∈B,a.2=b.2 → a=b
  cardLe : B.card ≤ convergenceM.{convU} i
  ratio : (B.card:ℝ)/(convergenceM.{convU} i:ℝ) ≤ (1/2:ℝ)^(i+1)
  uniformL2 : ∀ {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
      (V:ProbabilityAction ℤ Ω μ) (t:ℤ) {α:Type} [Fintype α]
      (a:α→ℤ) (d:ℤ) (ha:∀j:Option α,d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ))
      (f:α→Ω→ℂ) (hf:∀j,Measurable (f j)) (hb:∀j x,‖f j x‖ ≤ 1),
      lpNorm (fun x=>weightedPowerAverage (uniformSetWeight B) (sampledTime.{convU} P i t) V a f x-
        weightedPowerAverage (mixedOffsetWeight.{convU} i true) (sampledTime.{convU} P i t) V a f x) 2 μ ≤ (1/2:ℝ)^(i+1)

theorem selectedStage_exists (P:ℕ→ℕ) (i:ℕ) : Nonempty (SelectedStage.{convU} P i) := by
  classical
  let M:=convergenceM.{convU} i
  let L:=extractionL (i+3) M
  obtain ⟨hM,h₀,hCount,hLog,hError,hL2,hRatio,hDominant⟩:=convergenceM_gate.{convU} i
  have hMp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hLp : 0 < L := Real.rpow_pos_of_pos hMp _
  have hY : (Fintype.card (OffsetSample.{convU} i):ℝ) ≤ (M:ℝ)^extractionExponent (i+3) := by
    rw [offsetSample_card]
    exact hCount
  have H := (stageExtraction.{convU} i).valid M h₀ (offsetValue.{convU} P i) hY
    (mixedOffsetWeight.{convU} i true) (mixedOffsetWeight_nonneg _ _) (mixedOffsetWeight_sum _ _) (mixedOffsetWeight_cap _ _)
  obtain ⟨B,hB,hS,hUnique,hCard,hScalar,hPower⟩:=H
  have hCard' : (B.card:ℝ)/L ≤ 2 := by linarith [(abs_le.mp hCard).2]
  have hh : (B.card:ℝ)/(M:ℝ) ≤ (1/2:ℝ)^(i+1) := by
    have hR := convergenceM_ratio.{convU} i
    have hC' : (B.card:ℝ) ≤ 2*L := (div_le_iff₀ hLp).mp hCard'
    calc
      _ ≤ (2*L)/(M:ℝ) := div_le_div_of_nonneg_right hC' hMp.le
      _ = 2*(L/(M:ℝ)) := by ring
      _ ≤ 2*(1/2:ℝ)^(i+2) := mul_le_mul_of_nonneg_left hR.le (by norm_num)
      _ = _ := by rw [show i+2=(i+1)+1 by omega,pow_succ];ring
  have hCardM : B.card ≤ M := by
    have h : (B.card:ℝ)/(M:ℝ) ≤ 1 := hh.trans (pow_le_one₀ (by norm_num) (by norm_num))
    exact_mod_cast (div_le_one hMp).mp h
  refine ⟨⟨B,hB,hS,hUnique,hCardM,hh,?_⟩⟩
  intro Ω _ μ _ V t α _ a d ha f hf hb
  exact (hPower μ V (orderPosition P i:ℤ) ((orderPosition P (i+1):ℤ)*t) a d ha f hf hb).trans hL2.le

def selectedStage (P:ℕ→ℕ) (i:ℕ) : SelectedStage.{convU} P i :=
  Classical.choice (selectedStage_exists.{convU} P i)

end PTZ.R564R566
