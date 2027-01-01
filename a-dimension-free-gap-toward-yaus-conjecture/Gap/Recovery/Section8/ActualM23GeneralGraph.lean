module
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.ActualPhaseP31PrimitiveIntegral
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
theorem M23GeneralSources.round_charge_bound (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M):
    ∃ P≥0,∀t,∀ᵐx∂round n,‖ρ x*J.g t x‖≤P:=by
  obtain ⟨P,hP,hPB⟩:=J.bound B
  have hρ:0<p.upper:=by
    obtain ⟨x,hx⟩:=(NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  refine ⟨p.upper*P,mul_nonneg hρ.le hP,?_⟩
  intro t
  filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (hPB t)] with x hx hp
  rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le]
  exact mul_le_mul (p.le_upper x hx) hp.1 (norm_nonneg _) hρ.le

theorem M23GeneralSources.round_charge_memLp (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(t:ℝ):
    MemLp (fun x=>ρ x*J.g t x) 2 (round n):=by
  obtain ⟨P,hP,hPB⟩:=J.round_charge_bound B
  exact MemLp.of_bound (pair.1.continuous.measurable.mul (Measurable.of_uncurry_left J.gm)).aestronglyMeasurable P (hPB t)

def M23GeneralSources.loadLp (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(t:ℝ):RoundL2 n:=
  (J.round_charge_memLp B t).toLp (fun x=>ρ x*J.g t x)

theorem M23GeneralSources.loadLp_stronglyMeasurable (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M):
    StronglyMeasurable (J.loadLp B):=by
  let : SecondCountableTopology (RoundL2 n):=roundLp_two_secondCountable n ℝ
  let F(q:ℝ×Amb n):=ρ q.2*J.g q.1 q.2
  have hF:Measurable F:=(pair.1.continuous.measurable.comp measurable_snd).mul J.gm
  exact stronglyMeasurable_L2_slices (round n) F hF (J.loadLp B) (fun t=>(J.round_charge_memLp B t).coeFn_toLp)

def M23GeneralSources.graph (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(h t:ℝ):RoundDomain n:=
  s⁻¹ • roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) (J.loadLp B t)

theorem M23GeneralSources.graph_stronglyMeasurable (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M){h:ℝ}:
    StronglyMeasurable (J.graph B h):=by
  let H:ℝ→ℝ×RoundL2 n:=fun t=>(h*t,J.loadLp B t)
  let K:ℝ×RoundL2 n→RoundDomain n:=fun z=>roundPrimitiveGraphMap hn (le_max_left 0 z.1) z.2
  have hH:StronglyMeasurable H:=((continuous_const.mul continuous_id).stronglyMeasurable : StronglyMeasurable (fun t:ℝ=>h*t)).prodMk (J.loadLp_stronglyMeasurable B)
  have hK:Continuous K:=roundPrimitiveGraphMap_joint_continuous hn
  exact (hK.comp_stronglyMeasurable hH).const_smul (s⁻¹:ℝ)

theorem M23GeneralSources.loadLp_early (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M):
    ∃a>0,∀t∈Ioc 0 T,t≤a→J.loadLp B t=0:=by
  obtain ⟨a,ha,hcut⟩:=J.early B
  refine ⟨a,ha,?_⟩
  intro t ht hta
  apply Lp.ext
  filter_upwards [(J.round_charge_memLp B t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n),(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (hcut t ht hta).1] with x hx hz hg
  change J.loadLp B t x=_
  change J.g t x=0 at hg
  rw [show J.loadLp B t x=ρ x*J.g t x from hx,hz,hg,mul_zero]
  rfl

theorem M23GeneralSources.loadLp_norm_bound (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M):
    ∃ P≥0,∀t,‖J.loadLp B t‖≤P:=by
  obtain ⟨P,hP,hPB⟩:=J.round_charge_bound B
  refine ⟨P,hP,?_⟩
  intro t
  have hV:∀ᵐx∂round n,‖J.loadLp B t x‖≤P:=by
    filter_upwards [(J.round_charge_memLp B t).coeFn_toLp,hPB t] with x hx hp
    exact (congrArg norm hx).le.trans hp
  have h₁:measureUnivNNReal (round n)=1:=by simp [measureUnivNNReal]
  simpa only [h₁,NNReal.coe_one,Real.one_rpow,one_mul] using Lp.norm_le_of_ae_bound hP hV

set_option maxHeartbeats 2200000 in
theorem M23GeneralSources.graph_integrable (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):Integrable (J.graph B h) (logTime T) :=by
  obtain ⟨a,ha,hcut⟩:=J.loadLp_early B
  let ν:=(logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  obtain ⟨P,hP,hPB⟩:=J.loadLp_norm_bound B
  obtain ⟨D,hD,hDB⟩:=actual_round_primitive_graph_bound hn
  have hNorm:∀ᵐt∂ν,‖J.graph B h t‖≤s⁻¹*(D*P):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    have htH:h*t≤1:=(mul_le_of_le_one_left ht.1.le hh.2).trans (ht.2.trans hT)
    unfold M23GeneralSources.graph
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    exact mul_le_mul_of_nonneg_left ((hDB _ (max_le_iff.mpr ⟨by norm_num,htH⟩) _).trans (mul_le_mul_of_nonneg_left (hPB t) hD)) (inv_nonneg.mpr B.hs.le)
  have hLate:Integrable (J.graph B h) ν:=Integrable.of_bound (J.graph_stronglyMeasurable B).aestronglyMeasurable _ hNorm
  have he:J.graph B h=ᵐ[logTime T](Ioi a).indicator (J.graph B h):=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · simp [indicator_of_mem hta]
    · rw [indicator_of_notMem hta]
      simp [M23GeneralSources.graph,hcut t ht (le_of_not_gt hta)]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hLate).congr he.symm
end YauGap.Recovery
