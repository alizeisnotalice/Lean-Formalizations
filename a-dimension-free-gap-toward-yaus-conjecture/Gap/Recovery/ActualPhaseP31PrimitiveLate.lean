module
public import Gap.Recovery.ActualPhaseP31PrimitiveIntegral
public import Gap.Geometry.CommonScaleInitial
public import Gap.Recovery.ActualPhaseP31ScalarBefore

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

theorem actual_P31_late_logtime_finite {T a:ℝ}(hT:0<T)(ha:0<a):
    IsFiniteMeasure ((logTime T).restrict (Ioi a)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ,Components.time_map hT,Measure.map_apply Real.measurable_exp measurableSet_Ioi,
    Measure.restrict_apply (Real.measurable_exp measurableSet_Ioi)]
  refine (measure_mono ?_).trans_lt (measure_Ioc_lt_top (a := Real.log a) (b := Real.log T))
  intro w hw
  exact ⟨(Real.log_lt_iff_lt_exp ha).mpr hw.1,(Real.le_log_iff_exp_le hT).mpr hw.2⟩

theorem actual_P31_common_late_cutoff (B:Transport.Range X c C T):
    ∃a>0,∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t :=by
  obtain ⟨N,hN,hS⟩:=actual_common_scale_initial_linear X B.hs
  let a:=c*s/(2*N)
  have ha:0<a:=div_pos (mul_pos B.hc B.hs) (mul_pos (by norm_num) hN)
  have hLa:N*a<c*s:=by
    unfold a
    rw [show N*(c*s/(2*N))=c*s/2 by field_simp]
    exact half_lt_self (mul_pos B.hc B.hs)
  refine ⟨a,ha,?_⟩
  intro t ht ht' x hx he
  exact (not_lt_of_ge he.1) ((hS t ht.1 x hx).trans_lt ((mul_le_mul_of_nonneg_left ht' hN.le).trans_lt hLa))

set_option maxHeartbeats 1900000 in
theorem actual_P31_common_graph_log_integrable (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(W:ActualP31CommonJet B f){h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1) :
    Integrable (actualP31CommonGraph W h) (logTime T) :=by
  obtain ⟨a,ha,hcut⟩:=actual_P31_common_late_cutoff B
  let ν:= (logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure ν := actual_P31_late_logtime_finite B.hT ha
  obtain ⟨M,hM,hMb⟩:=actual_round_primitive_graph_bound hn
  have hρ:0<p.upper := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hFBound (t:ℝ)(ht:t∈Ioc 0 T):‖actualP31CommonChargeLp W t‖≤2*p.upper:=by
    have hV:∀ᵐx∂round n,‖actualP31CommonChargeLp W t x‖≤2*p.upper:=by
      filter_upwards [round_support n,(actualP31CommonCharge_memLp W t).coeFn_toLp] with x hx he
      change actualP31CommonChargeLp W t x = actualP31CommonCharge W t x at he
      rw [he,actualP31CommonCharge,if_pos ht,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (pair.2.2.2 x hx).1.le,abs_of_nonneg (W.bounded t x).1]
      exact (mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hρ.le).trans_eq (mul_comm _ _)
    have h₁ : measureUnivNNReal (round n)=1:=by simp [measureUnivNNReal]
    simpa only [h₁,NNReal.coe_one,Real.one_rpow,one_mul] using Lp.norm_le_of_ae_bound (by positivity :0≤2*p.upper) hV
  have hNorm:∀ᵐt∂ν,‖actualP31CommonGraph W h t‖≤s⁻¹*(M*(2*p.upper)):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    have htH:h*t≤1:=(mul_le_of_le_one_left ht.1.le hh.2).trans (ht.2.trans hT)
    unfold actualP31CommonGraph
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    refine mul_le_mul_of_nonneg_left ((hMb _ ?_ _).trans ?_) (inv_nonneg.mpr B.hs.le)
    · exact max_le_iff.mpr ⟨by norm_num,htH⟩
    · exact mul_le_mul_of_nonneg_left (hFBound t ht) hM
  have hLate:Integrable (actualP31CommonGraph W h) ν:=
    Integrable.of_bound (actualP31CommonGraph_stronglyMeasurable W).aestronglyMeasurable _ hNorm
  have he:actualP31CommonGraph W h=ᵐ[logTime T] (Ioi a).indicator (actualP31CommonGraph W h):=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hl:t∈Ioi a
    · simp [indicator_of_mem hl]
    · rw [indicator_of_notMem hl]
      have hG:actualP31CommonChargeLp W t=0:=by
        apply Lp.ext
        filter_upwards [round_support n,(actualP31CommonCharge_memLp W t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with x hx he hz
        change actualP31CommonChargeLp W t x = actualP31CommonCharge W t x at he
        rw [he,hz,actualP31CommonCharge,if_pos ht,(W.support t ht x (hcut t ht (le_of_not_gt hl) x hx)).1,mul_zero]
        rfl
      simp [actualP31CommonGraph,hG]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hLate).congr he.symm

end YauGap.Recovery
