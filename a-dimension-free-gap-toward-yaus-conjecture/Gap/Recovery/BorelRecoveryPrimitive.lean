module

public import Gap.Recovery.WeakPrimitiveAnnularJet
public import Gap.Selection.LpJointRepresentative
public import Gap.Selection.RankThreeUnscale

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ} {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem continuous_parameterized_CLM (T : ℝ → U →L[ℝ] V) (C : ℝ → ℝ)
    (hT : ∀ u,Continuous (fun t => T t u)) (hC : Continuous C)
    (hBound : ∀ t u,‖T t u‖ ≤ C t*‖u‖) :
    Continuous (fun p : ℝ × U => T p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hZero : Tendsto (fun q : ℝ × U => T q.1 (q.2-p.2)) (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h₁ : Tendsto (fun q : ℝ × U => q.2-p.2) (𝓝 p) (𝓝 0) := by
      have h : Continuous (fun q : ℝ × U => q.2-p.2) := continuous_snd.sub continuous_const
      simpa only [sub_self] using (h.continuousAt (x := p)).tendsto
    have h₂ := ((hC.comp continuous_fst).continuousAt (x := p)).tendsto.mul h₁.norm
    simp only [norm_zero,mul_zero] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => norm_nonneg _) (fun q => hBound q.1 (q.2-p.2))
  have hBase := ((hT p.2).comp continuous_fst).continuousAt (x := p)
  have hf := hZero.add hBase
  change Tendsto (fun q : ℝ × U => T q.1 q.2) (𝓝 p) (𝓝 (T p.1 p.2))
  simpa only [Function.comp_apply,map_sub,sub_add_cancel,zero_add] using hf

/-- The genuine weak round primitive is jointly strongly continuous in
its nonnegative physical time and its L² input. Outside positive time
this representative uses the zero-time operator. -/
theorem roundPrimitiveGraphMap_joint_continuous (hn : 0 < n) :
    Continuous (fun p : ℝ × RoundL2 n => roundPrimitiveGraphMap hn (le_max_left 0 p.1) p.2) := by
  let J := fun t : ℝ => roundHeatL2Primitive hn (le_max_left 0 t)
  let P := fun t : ℝ => roundHeatL2At hn (max 0 t)
  have hMax : Continuous (fun t : ℝ => max (0:ℝ) t) := continuous_const.max continuous_id
  have hJ (u : RoundL2 n) : Continuous (fun t => J t u) := by
    have hInt (a b : ℝ) : IntervalIntegrable (fun z => roundHeatL2At hn z u) volume a b :=
      (roundHeatL2At_continuous hn u).intervalIntegrable a b
    exact (intervalIntegral.continuous_primitive hInt 0).comp hMax
  have hJb (t : ℝ) (u : RoundL2 n) : ‖J t u‖ ≤ (max 0 t)*‖u‖ := by
    change ‖∫ r in 0..max 0 t,roundHeatL2At hn r u‖ ≤ _
    simpa only [sub_zero,abs_of_nonneg (le_max_left 0 t),mul_comm ‖u‖] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := max 0 t)
        (fun r _ => roundHeatOperator_norm_apply_le (actual_heat_kernel hn) r u)
  have hP (u : RoundL2 n) : Continuous (fun t => P t u) :=
    (roundHeatL2At_continuous hn u).comp hMax
  have hPb (t : ℝ) (u : RoundL2 n) : ‖P t u‖ ≤ (1:ℝ)*‖u‖ := by
    rw [one_mul]
    exact roundHeatOperator_norm_apply_le (actual_heat_kernel hn) (max 0 t) u
  have hJC := continuous_parameterized_CLM J (fun t => max 0 t) hJ hMax hJb
  have hPC := continuous_parameterized_CLM P (fun _ => 1) hP continuous_const hPb
  let T := shiftedRoundLoad (n := n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  exact S.symm.continuous.comp (hJC.add (continuous_snd.sub hPC))

end YauGap.Recovery
