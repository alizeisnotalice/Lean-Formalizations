module
public import R532.ActualOSWMeasuredOverlap

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswScale_geo_rpow (n:ℕ)(η:ℝ):(rwScale 2 n)^η=((2:ℝ)^(-η))^n:=by
  rw [rwScale_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]

theorem oswScale_geometric_tail {η ε:ℝ}(hη:0<η)(hε:0<ε)(N:ℕ):
    ∃N₀ ≥ N,(∑' l:ℕ,2*(rwScale 2 (N₀+l))^η)<ε ∧
      Summable (fun l:ℕ=>2*(rwScale 2 (N₀+l))^η):=by
  let q:ℝ:=(2:ℝ)^(-η)
  have hq:0<q:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:q<1:= by
    dsimp[q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim:Tendsto (fun n:ℕ=>2*q^n*(1-q)⁻¹) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)).mul (tendsto_const_nhds (x:=(1-q)⁻¹))
  obtain ⟨N₀,hN,hE⟩:∃N₀ ≥ N,2*q^N₀*(1-q)⁻¹<ε:=by
    have hE:∀ᶠ n:ℕ in atTop,2*q^n*(1-q)⁻¹<ε:=hlim.eventually (gt_mem_nhds hε)
    exact (eventually_atTop.mp (hE.and (eventually_ge_atTop N))).elim (fun j hj=>⟨j,(hj j le_rfl).2,(hj j le_rfl).1⟩)
  have hEq:∀l:ℕ,2*(rwScale 2 (N₀+l))^η=(2*q^N₀)*q^l:=by intro l;rw [oswScale_geo_rpow];change 2*q^(N₀+l)=_;rw [pow_add];ring
  refine ⟨N₀,hN,?_,?_⟩
  · simp_rw [hEq]
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq1,inv_eq_one_div]
    simpa only [inv_eq_one_div] using hE
  · simp_rw [hEq]
    exact (summable_geometric_of_lt_one hq.le hq1).mul_left _

theorem oswHeavyAt_empty_of_large (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(h:1<K*(rwScale 2 n)^s):
    oswHeavyAt ν G K s n=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨v,hv⟩:= Set.mem_iUnion.mp hp
  obtain ⟨q,hq⟩:= Set.mem_iUnion.mp hv
  obtain ⟨_hq,hp⟩:= Set.mem_iUnion.mp hq
  have H:ENNReal.ofReal (K*(rwScale 2 n)^s) ≤ ν (oswSection G (oswGridStrip n v q) p.1):= hp.2.2
  have H':ν (oswSection G (oswGridStrip n v q) p.1) ≤ 1:=by
    calc
      _  ≤  ν univ := measure_mono (Set.subset_univ _)
      _ = 1:=measure_univ
  have H'':K*(rwScale 2 n)^s ≤ 1:=by
    simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (zero_le_one.trans h.le)] using
      ENNReal.toReal_mono ENNReal.one_ne_top (H.trans H')
  exact (not_le_of_gt h) H''

/-- Actual finite-scale selection in the OSW heavy-set argument:
K is made large only to exclude the finitely many earlier scales;
the mass received at a small dyadic scale follows from geometric
summability and genuine Borel-product mass, no incidence premise. -/
theorem oswHeavy_exists_scale (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {s η ε:ℝ}(hs:0 ≤ s)(hη:0<η)(hε:0<ε)(N:ℕ)
    (hMass:1-2*ε ≤ (μ.prod ν).real G):
    ∃K₀>0,∀ K ≥ K₀,
      (¬∃F:Set (ℂ × ℂ),MeasurableSet F∧F ⊆ G∧1-5*ε ≤ (μ.prod ν).real F∧oswChartThin ν F K s) → 
      ∃n ≥ N,2*(rwScale 2 n)^η ≤ (μ.prod ν).real (G∩oswHeavyAt ν G K s n):=by
  obtain ⟨N₀,hN₀,hTail,hSumm⟩:=oswScale_geometric_tail hη hε N
  let ρ:=rwScale 2 N₀
  have hρ:0<ρ:=rwScale_pos (by norm_num) N₀
  let K₀:=2/ρ^s
  have hρs:0<ρ^s:=Real.rpow_pos_of_pos hρ _
  have hK₀:0<K₀:=div_pos (by norm_num) hρs
  refine ⟨K₀,hK₀,?_⟩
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
    have HH:= (hNone (N₀+l) (hN₀.trans (Nat.le_add_right _ _))).le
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
