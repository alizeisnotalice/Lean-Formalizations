module
public import R532.ActualOSWHeavyScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite-scale selection in the OSW heavy-set argument:
K is made large only to exclude the finitely many earlier scales;
the mass received at a small dyadic scale follows from geometric
summability and genuine Borel-product mass, no incidence premise. -/
theorem oswHeavy_exists_scale_cutoff (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {s η ε:ℝ}(hs:0 ≤ s)(hη:0<η)(hε:0<ε)(N₀:ℕ)
    (hMass:1-2*ε ≤ (μ.prod ν).real G)
    (hTail:(∑'l:ℕ,2*(rwScale 2 (N₀+l))^η)<ε)
    (hSumm:Summable (fun l:ℕ=>2*(rwScale 2 (N₀+l))^η)):
    ∀K:ℝ,2/(rwScale 2 N₀)^s ≤ K →
      (¬∃F:Set (ℂ × ℂ),MeasurableSet F∧F ⊆ G∧1-5*ε ≤ (μ.prod ν).real F∧oswChartThin ν F K s) → 
      ∃n ≥ N₀,2*(rwScale 2 n)^η ≤ (μ.prod ν).real (G∩oswHeavyAt ν G K s n):=by
  let ρ:=rwScale 2 N₀
  have hρ:0<ρ:=rwScale_pos (by norm_num) N₀
  let K₀:=2/ρ^s
  have hρs:0<ρ^s:=Real.rpow_pos_of_pos hρ _
  have hK₀:0<K₀:=div_pos (by norm_num) hρs
  intro K hK hNot
  have hEmpty(n:ℕ)(hn:n<N₀):oswHeavyAt ν G K s n=∅:=by
    apply oswHeavyAt_empty_of_large
    have hSc:ρ^s ≤ (rwScale 2 n)^s:=Real.rpow_le_rpow hρ.le (rwScale_decreasing hn.le) hs
    have hT:K₀*ρ^s=2:=div_mul_cancel₀ _ hρs.ne'
    have H:2 ≤ K*(rwScale 2 n)^s:=by
      rw [←hT]
      exact mul_le_mul hK hSc hρs.le (hK₀.le.trans hK)
    linarith
  let F:ℕ → Set (ℂ × ℂ):=fun l=>G∩oswHeavyAt ν G K s (N₀+l)
  have hUnion:G∩oswHeavy ν G K s=⋃ l,F l:=by
    ext p
    constructor
    · rintro ⟨hpG,hp⟩
      obtain ⟨n,hn⟩:=Set.mem_iUnion.mp hp
      by_cases hCut:n<N₀
      · rw [hEmpty n hCut] at hn
        exact False.elim hn
      · refine Set.mem_iUnion.mpr ⟨n-N₀,hpG,?_⟩
        rwa [Nat.add_sub_of_le (le_of_not_gt hCut)]
    · intro hp
      obtain ⟨l,hl⟩:=Set.mem_iUnion.mp hp
      exact ⟨hl.1,Set.mem_iUnion.mpr ⟨N₀+l,hl.2⟩⟩
  have hHeavy:=oswHeavy_mass μ ν hG hBox K s ε hMass hNot
  by_contra hNone
  push_neg at hNone
  have hComp(l:ℕ):(μ.prod ν) (F l) ≤ ENNReal.ofReal (2*(rwScale 2 (N₀+l))^η):=by
    have HH:= (hNone (N₀+l) (Nat.le_add_right _ _)).le
    have H:= ENNReal.ofReal_le_ofReal HH
    simpa only [F,Measure.real,ENNReal.ofReal_toReal (measure_lt_top _ _).ne] using H
  have hUpper:(μ.prod ν) (G∩oswHeavy ν G K s) ≤ ENNReal.ofReal ε:=by
    rw [hUnion]
    refine (measure_iUnion_le F).trans ((ENNReal.tsum_le_tsum hComp).trans ?_)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun l=>mul_nonneg (by norm_num) (Real.rpow_nonneg (rwScale_pos (by norm_num) (N₀+l)).le _)) hSumm]
    exact ENNReal.ofReal_le_ofReal hTail.le
  have hReal:(μ.prod ν).real (G∩oswHeavy ν G K s) ≤ ε:=by
    simpa only [Measure.real,ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper
  linarith

end
end R532
