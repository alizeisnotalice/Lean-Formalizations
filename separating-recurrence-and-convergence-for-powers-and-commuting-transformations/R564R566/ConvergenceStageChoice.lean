module
public import R564R566.ConvergenceExtractionChoice
@[expose] public section
noncomputable section
open Finset Filter
open scoped BigOperators Topology ENNReal
namespace PTZ.R564R566

universe convU

def stageExtraction (i:ℕ) : ExtractionChoice.{convU} (i+3) := extractionChoice _ (by omega)

def offsetCardBound (i:ℕ) (P:Fin i→ℕ) : ℕ :=
  (∏ j:Fin (i+2),Fintype.card (MasterSample (convergenceTable j.val)))*
    (∏ j:Fin i,stageJ (P j) (j.val+3) 1)

def stageGate (i:ℕ) (P:Fin i→ℕ) (M:ℕ) : Prop :=
  0 < M ∧ (stageExtraction.{convU} i).M₀ ≤ M ∧
    (offsetCardBound i P:ℝ) ≤ (M:ℝ)^extractionExponent (i+3) ∧
    ((i+2:ℕ):ℝ)^2 ≤ extractionExponent (i+3)*Real.log (M:ℝ) ∧
    (stageExtraction.{convU} i).C*(M:ℝ)^(-extractionExponent (i+3)) < 1/2 ∧
    Real.sqrt (4*(stageExtraction.{convU} i).C)*(M:ℝ)^(-extractionExponent (i+3)/2) < (1/2:ℝ)^(i+1) ∧
    (M:ℝ)^(-extractionExponent (i+3)) < (1/2:ℝ)^(i+2) ∧
    (i+2)^2*(1+∑ j:Fin i,P j)^2 < M

theorem stageGate_exists (i:ℕ) (P:Fin i→ℕ) : ∃ M:ℕ,stageGate.{convU} i P M := by
  let C:ℝ:=(stageExtraction.{convU} i).C
  let e:ℝ:=extractionExponent (i+3)
  have he : 0 < e := extractionExponent_pos _
  have hC : 0 < C := (stageExtraction.{convU} i).C_pos
  have hPow := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNeg := (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hRate : Tendsto (fun M:ℕ=>C*(M:ℝ)^(-e)) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hNeg
  have hHalfRate : Tendsto (fun M:ℕ=>Real.sqrt (4*C)*(M:ℝ)^(-e/2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < e/2 by positivity)).comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun M:ℕ=>Real.sqrt (4*C)*(M:ℝ)^(-(e/2))) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul h
    simpa only [neg_div] using hh
  have hEv₁ : ∀ᶠ M:ℕ in atTop,(offsetCardBound i P:ℝ) ≤ (M:ℝ)^e := (tendsto_atTop.1 hPow) _
  have hEv₂ : ∀ᶠ M:ℕ in atTop,((i+2:ℕ):ℝ)^2/e ≤ Real.log (M:ℝ) := (tendsto_atTop.1 hLog) _
  have hEv₃ := hRate.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hEv₄ := hHalfRate.eventually (gt_mem_nhds (show (0:ℝ)<(1/2:ℝ)^(i+1) by positivity))
  have hEv₅ := hNeg.eventually (gt_mem_nhds (show (0:ℝ)<(1/2:ℝ)^(i+2) by positivity))
  have hAll : ∀ᶠ M:ℕ in atTop,stageGate.{convU} i P M := by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (stageExtraction.{convU} i).M₀,
      hEv₁,hEv₂,hEv₃,hEv₄,hEv₅,eventually_gt_atTop ((i+2)^2*(1+∑ j:Fin i,P j)^2)] with M hM h₀ h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨by omega,h₀,h₁,by have h' := (div_le_iff₀ he).mp h₂; linarith,h₃,h₄,h₅,h₆⟩
  exact hAll.exists

def convergenceM : ℕ→ℕ :=
  fun i=>Nat.strongRecOn i (fun i prev=>Classical.choose (stageGate_exists.{convU} i (fun j:Fin i=>prev j j.isLt)))

theorem convergenceM_gate (i:ℕ) :
    stageGate.{convU} i (fun j:Fin i=>convergenceM.{convU} j.val) (convergenceM.{convU} i) := by
  have he : convergenceM.{convU} i =
      Classical.choose (stageGate_exists.{convU} i (fun j:Fin i=>convergenceM.{convU} j.val)) := by
    unfold convergenceM
    rw [Nat.strongRecOn_eq]
  rw [he]
  exact Classical.choose_spec (stageGate_exists.{convU} i _)

theorem convergenceM_pos (i:ℕ) : 0 < convergenceM.{convU} i := (convergenceM_gate.{convU} i).1

theorem convergenceM_ratio (i:ℕ) :
    (extractionL (i+3) (convergenceM.{convU} i))/(convergenceM.{convU} i:ℝ) < (1/2:ℝ)^(i+2) := by
  have hM : 0 < (convergenceM.{convU} i:ℝ) := by exact_mod_cast convergenceM_pos.{convU} i
  obtain ⟨_,_,_,_,_,_,h,_⟩ := convergenceM_gate.{convU} i
  unfold extractionL
  calc
    _ = (convergenceM.{convU} i:ℝ)^(1-extractionExponent (i+3))/(convergenceM.{convU} i:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
    _ = (convergenceM.{convU} i:ℝ)^(-extractionExponent (i+3)) := by rw [←Real.rpow_sub hM];congr 1;ring
    _ < _ := h

end PTZ.R564R566
