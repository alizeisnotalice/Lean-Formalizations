module
public import R532.ActualTimeDual

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem actualL2_norm_integrable_restrict (f:ActualL2)(E:Set ℝ)(hV:volume E≠⊤):
    Integrable (fun x=>‖f x‖) (volume.restrict E):=by
  letI:IsFiniteMeasure (volume.restrict E):=⟨by simpa using hV.lt_top⟩
  exact ((Lp.memLp f).norm.mono_measure (Measure.restrict_le_self)).integrable (by norm_num)

theorem actualL2_superlevel_finite (f:ActualL2){t:ℝ}(ht:0<t):
    volume {x|t≤‖f x‖}≠⊤:=by
  let e:ℝ≥0:=⟨t,ht.le⟩
  have he:e≠0:=ne_of_gt (show 0<e from ht)
  have H:volume {x|e≤‖f x‖₊}<⊤:=(Lp.memLp f).meas_ge_lt_top
    (by norm_num) (by simp) he
  exact H.ne

namespace ActualTimeFamily

/-- Consequent weak type in Theorem 4.2, expressed by the actual
distribution function of the finite sum. The input is the dense
L²∩Lᵃ realization of the original Lᵃ operators. -/
theorem actual_weak_output (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    {a:ℝ}(hpa:F.p.HolderConjugate a)(I:Finset ℕ)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal a) volume)
    (hv:F.v<1){t:ℝ}(ht:0<t):
    t*(volume {x|t≤‖F.finiteOutput I g x‖}).toReal^(1-F.v)≤
      F.adjointSumConstant^F.p⁻¹*
        (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹:=by
  let f:=F.finiteOutput I g
  let E: Set ℝ:={x|t≤‖f x‖}
  have hE:MeasurableSet E:=measurableSet_le measurable_const (Lp.stronglyMeasurable f).measurable.norm
  have hV:volume E≠⊤:=actualL2_superlevel_finite f ht
  have hH:=F.actual_restricted_output hpq hpa I g hg E hE hV
  let K:=F.adjointSumConstant^F.p⁻¹*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹
  have hK:0≤K:=mul_nonneg (Real.rpow_nonneg F.adjointSumConstant_nonneg _) (Real.rpow_nonneg
    (Finset.sum_nonneg fun j _=>Real.rpow_nonneg ENNReal.toReal_nonneg _) _)
  let L:ℝ:=(volume E).toReal
  by_cases hz:volume E=0
  · change t*L^(1-F.v)≤K
    have hL:L=0:=by simp [L,hz]
    rw [hL,Real.zero_rpow (sub_pos.mpr hv).ne',mul_zero]
    exact hK
  have hL:0<L:=ENNReal.toReal_pos hz hV
  have hInt:(∫x in E,t)≤∫x in E,‖f x‖:=by
    letI:IsFiniteMeasure (volume.restrict E):=⟨by simpa using hV.lt_top⟩
    apply integral_mono_ae (integrable_const t) (actualL2_norm_integrable_restrict f E hV)
    filter_upwards [ae_restrict_mem hE] with x hx
    exact hx
  rw [setIntegral_const,smul_eq_mul] at hInt
  have hB:t*L≤K*L^F.v:=by
    calc
      t*L≤∫x in E,‖f x‖:=by simpa [Measure.real,L,mul_comm] using hInt
      _≤K*L^F.v:= by
        refine hH.trans_eq ?_
        dsimp [K,L];ring
  have hLp:0<L^F.v:=Real.rpow_pos_of_pos hL _
  change t*L^(1-F.v)≤K
  refine (mul_le_mul_iff_left₀ hLp).mp ?_
  rw [mul_assoc,←Real.rpow_add hL,sub_add_cancel,Real.rpow_one]
  exact hB

end ActualTimeFamily
end
end R532
