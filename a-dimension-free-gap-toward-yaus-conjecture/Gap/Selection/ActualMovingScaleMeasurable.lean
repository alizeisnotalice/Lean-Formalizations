module

public import Gap.Selection.LocalizedActualScale

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

/-- A jointly measurable representative of the actual moving scale on
the entire positive interval used in the localization argument. -/
theorem actual_moving_scale_measurable_version {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ f : ℝ × Amb n → ℝ, Measurable f ∧ ∀ r > 0, r ≤ ε^2/32 → ∀ x, f (r,x) = v r x := by
  classical
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let G := fun l x => activeSaturation s (actualMovingDensity hn p pair hε b u q) l x/l^97
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  let D := (univ : Set (Amb n)) ×ˢ Ioc 0 U
  let G₀ : Amb n × ℝ → ℝ := D.indicator fun p => G p.2 p.1
  let Dk (k : ℕ) := (univ : Set (Amb n)) ×ˢ Icc (1/((k:ℝ)+1)) U
  let Gk (k : ℕ) : Amb n × ℝ → ℝ := (Dk k).indicator fun p => G p.2 p.1
  have hK (k : ℕ) : Measurable (Gk k) := by
    have hC := (actual_cutoff_spatial_jets hn p pair (b := b) hs hε hM u q hq hu
      (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)).2.1
    change ContinuousOn (fun x : Amb n × ℝ => G x.2 x.1) (Dk k) at hC
    have h := hC.measurable_piecewise (g := fun _ : Amb n × ℝ => (0:ℝ)) continuousOn_const
      (MeasurableSet.univ.prod measurableSet_Icc)
    have he : Gk k = (Dk k).piecewise (fun x => G x.2 x.1) (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ Dk k <;> simp [Gk,Set.piecewise, hx]
    rw [he]
    exact h
  have hLim (p : Amb n × ℝ) : Tendsto (fun k => Gk k p) atTop (𝓝 (G₀ p)) := by
    have hSub (k : ℕ) : Dk k ⊆ D := fun p hp => ⟨hp.1,lt_of_lt_of_le (by positivity) hp.2.1,hp.2.2⟩
    by_cases hp : p ∈ D
    · have hp₀ : 0 < p.2 := hp.2.1
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp₀
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with m hm
      have hh : 1/((m:ℝ)+1) ≤ 1/((k:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      have hmem : p ∈ Dk m := ⟨mem_univ _,hh.trans hk.le,hp.2.2⟩
      change D.indicator (fun p => G p.2 p.1) p = (Dk m).indicator (fun p => G p.2 p.1) p
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem hmem]
    · apply tendsto_const_nhds.congr'
      apply Eventually.of_forall
      intro k
      change D.indicator (fun p => G p.2 p.1) p = (Dk k).indicator (fun p => G p.2 p.1) p
      rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (fun h => hp (hSub k h))]
  have hG₀ : Measurable G₀ := measurable_of_tendsto_metrizable' atTop hK (tendsto_pi_nhds.mpr hLim)
  let K : (ℝ × Amb n) × ℝ → ℝ :=
    {z | z.1.1 < z.2}.indicator fun z => G₀ (z.1.2,z.2)
  have hKm : Measurable K := (hG₀.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)).indicator
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
  let f (p : ℝ × Amb n) := 96*p.1^96*((∫ l,K (p,l))+β)
  have hI : Measurable (fun p : ℝ × Amb n => ∫ l,K (p,l)) :=
    (hKm.stronglyMeasurable.integral_prod_right (f := fun p l => K (p,l))).measurable
  have hf : Measurable f := by
    unfold f
    exact (measurable_const.mul (measurable_fst.pow_const (96:ℕ))).mul (hI.add_const β)
  refine ⟨f,hf,fun r hr hrU x => ?_⟩
  have hEq : (fun l => K ((r,x),l)) = (Ioc r U).indicator (fun l => G l x) := by
    funext l
    by_cases hrl : r < l
    · by_cases hlU : l ≤ U
      · have hl : (x,l) ∈ D := ⟨mem_univ _,lt_trans hr hrl,hlU⟩
        simp [K,G₀,hrl,hlU,hl,mem_Ioc]
      · have hl : (x,l) ∉ D := fun h => hlU h.2.2
        simp [K,G₀,hrl,hlU,hl,mem_Ioc]
    · simp [K,hrl,mem_Ioc]
  change 96*r^96*((∫ l,K ((r,x),l))+β) = v r x
  rw [hEq,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hrU]
  have h := actual_spatial_scale_formula hn p pair (b := b) hs hε hM u q hq hu hr hrU
  exact (congrFun h x).symm

end YauGap.Selection
