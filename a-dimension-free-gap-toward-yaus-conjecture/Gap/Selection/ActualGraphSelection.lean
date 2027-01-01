module

public import Gap.Selection.PhysicalDefectForm
public import Gap.Core.Normalization

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving

def inputGraph (u : Input) : RoundDomain u.dim :=
  smoothRoundH2 (round u.dim) (round_support u.dim) u.v u.smooth

private theorem input_graph_normalized (u : Input) (p : RoundDensityBounds u.ρ)
    [IsProbabilityMeasure (weighted u.ρ)] :
    ‖centeredGraphValue p (inputGraph u)‖ = 1 := by
  let V := weightedH2Value p (inputGraph u)
  have hV : V =ᵐ[weighted u.ρ] u.v := weightedH2Value_smooth_ae p u.smooth
  have hMean : lpMean (weighted u.ρ) V = 0 := (lpMean_ae_eq _ _ hV).trans u.mean
  have hC : (centeredGraphValue p (inputGraph u)).val = V := by
    change (centerWeightedValue u.ρ V).val = V
    rw [centerWeightedValue_val,hMean,zero_smul,sub_zero]
  change ‖(centeredGraphValue p (inputGraph u)).val‖ = 1
  rw [hC]
  have hNorm : ‖V‖^2 = 1 := by
    rw [lp_norm_sq_eq_of_ae _ _ hV]
    simpa only [Real.norm_eq_abs,sq_abs,massSq] using u.mass
  nlinarith only [hNorm, norm_nonneg V]

private theorem input_graph_energy (u : Input) (p : RoundDensityBounds u.ρ) :
    physicalGraphEnergy p u.pair (inputGraph u) = u.cost := by
  let g := inputGraph u
  let μ := weighted u.ρ
  let L := weightedH2L p u.A u.pair.2.1.continuous
  let V := weightedH2Value p
  have hV : V g =ᵐ[μ] u.v := weightedH2Value_smooth_ae p u.smooth
  have hL : L g =ᵐ[μ] Lop u.A u.v := weightedH2L_smooth_ae p u.pair.2.1.continuous u.smooth
  change ⟪L g,V g⟫_ℝ = u.cost
  have hE : ⟪L g,V g⟫_ℝ = ∫ x, u.v x*Lop u.A u.v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL,hV] with x hx hy
    change ⟪L g x,V g x⟫_ℝ = _
    rw [hx,hy]
    rfl
  rw [hE, ← Geometry.mixedEnergy_eq_integral_Lop (by have := u.dim_ge; omega)
    u.pair u.smooth u.smooth]
  rfl

set_option synthInstance.maxHeartbeats 180000 in
/-- The quantitative response selection for the literal closed weighted
graph, with physical near-endpoint input tests. No spectral or resolvent
assumption remains in this statement. Smoothness of the selected graph
responses is a separate elliptic regularity obligation. -/
theorem actual_graph_response_selection_mem (input : ℕ → Input)
    (p : ∀ i, RoundDensityBounds (input i).ρ)
    (hLimit : Tendsto (fun i => (input i).cost) atTop (𝓝 (1/2)))
    (M : ∀ i, Submodule ℝ (RoundDomain (input i).dim))
    (hPM : ∀ i t u, u ∈ M i → logScaleGraphP (p i) (input i).pair.1.continuous t u ∈ M i)
    (hRM : ∀ i t u, u ∈ M i → logScaleGraphR (p i) (input i).pair.1.continuous t u ∈ M i)
    (hM : ∀ i, inputGraph (input i) ∈ M i) :
    letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
    ∃ (t : ℕ → ℝ) (y a b c₂ : ∀ i, RoundDomain (input i).dim),
      (∀ i, logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (y i) =
        centeredGraphValue (p i) (a i) ∧
        logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (a i) =
          centeredGraphValue (p i) (b i) ∧
        logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (b i) =
          centeredGraphValue (p i) (c₂ i) ∧ ‖centeredGraphValue (p i) (a i)‖ = 1) ∧
      (∀ i, ‖centeredGraphValue (p i) (y i)‖^2 + ‖centeredGraphValue (p i) (a i)‖^2 +
        ‖centeredGraphValue (p i) (b i)‖^2 + ‖centeredGraphValue (p i) (c₂ i)‖^2 ≤ 648) ∧
      Tendsto (fun i => physicalGraphDefect (p i) (input i).pair (y i) (y i) +
        physicalGraphDefect (p i) (input i).pair (a i) (a i) +
        physicalGraphDefect (p i) (input i).pair (b i) (b i) +
        physicalGraphDefect (p i) (input i).pair (c₂ i) (c₂ i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖centeredGraphValue (p i) (a i)-centeredGraphValue (p i) (b i)‖^2 +
        physicalGraphEnergy (p i) (input i).pair (a i-b i)) atTop (𝓝 0) ∧
      (∀ i, y i ∈ M i ∧ a i ∈ M i ∧ b i ∈ M i ∧ c₂ i ∈ M i) := by
  letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
  let d (i : ℕ) : 0 < (input i).dim := by have := (input i).dim_ge; omega
  let T (i : ℕ) := actualWeightedPoisson (d i) (input i).pair (p i)
  let v (i : ℕ) := inputGraph (input i)
  let B (i : ℕ) := physicalGraphDefect (p i) (input i).pair
  have hB : Tendsto (fun i => B i (v i) (v i)) atTop (𝓝 0) := by
    have hEq (i : ℕ) : B i (v i) (v i) = (input i).cost - 1/2 := by
      have hE := physicalGraph_energy_eq (p i) (input i).pair (v i)
      rw [input_graph_normalized (input i) (p i),input_graph_energy (input i) (p i),one_pow,mul_one] at hE
      linarith only [hE]
    simp_rw [hEq]
    simpa only [sub_self] using hLimit.sub_const (1/2 : ℝ)
  exact select_response_sequence_mem T (fun i => (centeredGraphValue (p i)).toLinearMap)
    (fun i t => (logScaleGraphX (d i) (input i).pair (p i) t).toLinearMap)
    (fun i => logScaleGraphP (p i) (input i).pair.1.continuous)
    (fun i => logScaleGraphR (p i) (input i).pair.1.continuous)
    (fun i => continuous_logScaleGraphP (d i) (p i) (input i).pair.1.continuous)
    (fun i => continuous_logScaleGraphR (d i) (p i) (input i).pair.1.continuous)
    (fun i => logScaleGraphP_intertwines (d i) (input i).pair (p i))
    (fun i => logScaleGraphR_intertwines (d i) (input i).pair (p i))
    (fun i => logScaleGraph_split (p i) (input i).pair.1.continuous)
    (fun i => logScaleGraph_XP (d i) (input i).pair (p i))
    B (fun i => physicalGraph_defect_symm (d i) (p i) (input i).pair)
    (fun i => physicalGraph_defect_nonneg (d i) (p i) (input i).pair)
    (fun i => physicalGraph_defect_cross (d i) (p i) (input i).pair)
    (fun i => physicalGraphEnergy (p i) (input i).pair)
    (fun i => physicalGraph_energy_eq (p i) (input i).pair)
    v (fun i => input_graph_normalized (input i) (p i)) hB
    (fun i t => logScaleGraphP_hasDerivAt (d i) (p i) (input i).pair.1.continuous t (v i))
    M hPM hRM hM

theorem actual_graph_response_selection (input : ℕ → Input)
    (p : ∀ i, RoundDensityBounds (input i).ρ)
    (hLimit : Tendsto (fun i => (input i).cost) atTop (𝓝 (1/2))) :
    letI : ∀ i, IsProbabilityMeasure (weighted (input i).ρ) := fun i => (input i).pair.2.2.1.1
    ∃ (t : ℕ → ℝ) (y a b c₂ : ∀ i, RoundDomain (input i).dim),
      (∀ i, logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (y i) =
        centeredGraphValue (p i) (a i) ∧
        logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (a i) =
          centeredGraphValue (p i) (b i) ∧
        logScaleGraphX (by have := (input i).dim_ge; omega) (input i).pair (p i) (t i) (b i) =
          centeredGraphValue (p i) (c₂ i) ∧ ‖centeredGraphValue (p i) (a i)‖ = 1) ∧
      (∀ i, ‖centeredGraphValue (p i) (y i)‖^2 + ‖centeredGraphValue (p i) (a i)‖^2 +
        ‖centeredGraphValue (p i) (b i)‖^2 + ‖centeredGraphValue (p i) (c₂ i)‖^2 ≤ 648) ∧
      Tendsto (fun i => physicalGraphDefect (p i) (input i).pair (y i) (y i) +
        physicalGraphDefect (p i) (input i).pair (a i) (a i) +
        physicalGraphDefect (p i) (input i).pair (b i) (b i) +
        physicalGraphDefect (p i) (input i).pair (c₂ i) (c₂ i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖centeredGraphValue (p i) (a i)-centeredGraphValue (p i) (b i)‖^2 +
        physicalGraphEnergy (p i) (input i).pair (a i-b i)) atTop (𝓝 0) := by
  obtain ⟨t,y,a,b,c₂,hChain,hMass,hDef,hDiff,_⟩ := actual_graph_response_selection_mem input p hLimit
    (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top) (fun _ _ _ _ => Submodule.mem_top)
    (fun _ => Submodule.mem_top)
  exact ⟨t,y,a,b,c₂,hChain,hMass,hDef,hDiff⟩

end YauGap.Selection
