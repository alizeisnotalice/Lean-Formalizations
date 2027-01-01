module
public import R604.ActualRadialDiskMajorant
@[expose] public section
namespace R604
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_radial_disk_all_radii (n d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0<c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀P:PlaneMatrix (n+1),∀hP:IsPlaneProjection d P,∀v:Fin d→Ambient (n+1),
      Orthonormal ℝ v→(∀i,v i∈planeRange P)→∀f:AmbientL2 (n+1),
      ∀ᵐx:Ambient (n+1)∂volume,∀R:ℝ,0<R→
        c*planeAverage d P R f x≤‖actualAllowedJointRep Ψ v (ambientAbsLp f) (fun _=>R) x‖):=by
  obtain ⟨Ψ,c,hc,hRad,hUnit,H⟩:=actual_radial_disk_majorant n d
  refine ⟨Ψ,c,hc,hRad,hUnit,?_⟩
  intro P hP v hv hV f
  let g:=ambientAbsLp f
  let A:=actualAllowedJointRep Ψ v g
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀q:ℚ,0<q→c*planeAverage d P (q:ℝ) f x≤‖A (fun _=>(q:ℝ)) x‖:=
    ae_all_iff.mpr (fun q=>by
      by_cases hq:0<q
      · filter_upwards [H P hP v hv hV (q:ℝ) (by exact_mod_cast hq) f,(actualAllowedJointRep_spec Ψ v g).1 (fun _=>(q:ℝ))] with x h1 h2 h3
        change _≤‖actualAllowedJointRep Ψ v g (fun _=>(q:ℝ)) x‖; rw [←h2];exact h1
      · exact ae_of_all _ (fun _ h=>False.elim (hq h)))
  have hf:Measurable (f:Ambient (n+1)→ℂ):=(Lp.stronglyMeasurable f).measurable
  filter_upwards [hAll,(actualAllowedJointRep_spec Ψ v g).2,groupLocal_integrable v f hf (memLp_two_power_finite (Lp.memLp f))] with x hAll hCont hLocal
  have hInt:∀r:ℝ,0<r→IntegrableOn (fun t=>‖f (x-formalLinear v t)‖) (ball (0:Ambient d) r):=by
    intro r hr
    apply IntegrableOn.mono_set (hLocal (fun _=>r) (fun _=>hr))
    intro t ht i
    have hT:‖t‖<r:=by simpa [Metric.mem_ball,dist_zero_right] using ht
    have hi:|t i|≤‖t‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i
    exact (abs_le.mp (hi.trans hT.le))
  intro R hR
  let I:=fun r:ℝ=>∫t in ball (0:Ambient d) r,‖f (x-formalLinear v t)‖
  have hMon {r s:ℝ}(hr:0<r)(hs:r≤s):I r≤I s:=by
    unfold I
    exact setIntegral_mono_set (hInt _ (hr.trans_le hs)) (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ (fun _ hx=>ball_subset_ball hs hx))
  have hEq:∀r,planeAverage d P r f x=(r^d)⁻¹*I r:=fun r=>actualPlaneAverage_arbitrary_frame P hP v hv hV r f x
  have hCont':Continuous (fun r:ℝ=>r^d*‖A (fun _=>r) x‖):=(continuous_id.pow d).mul
    (hCont.comp (continuous_pi (fun _=>continuous_id))).norm
  have hBound:c*I R≤R^d*‖A (fun _=>R) x‖:=by
    by_contra! h
    have Hnh:∀ᶠs:ℝ in 𝓝 R,s^d*‖A (fun _=>s) x‖<c*I R:=hCont'.continuousAt.eventually (Iio_mem_nhds h)
    obtain ⟨ε,hε,hE⟩:=Metric.eventually_nhds_iff_ball.mp Hnh
    obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show R<R+ε by linarith)
    have hqR:0<(q:ℝ):=hR.trans hq
    have hQ:0<q:=by exact_mod_cast hqR
    have hDist:(q:ℝ)∈ball R ε:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)];linarith
    have hLt:=hE _ hDist
    have hQu:=hAll q hQ
    rw [hEq] at hQu
    have hI: c*I (q:ℝ)≤(q:ℝ)^d*‖A (fun _=>(q:ℝ)) x‖:=by
      have hh:=mul_le_mul_of_nonneg_left hQu (show 0≤(q:ℝ)^d by positivity)
      convert hh using 1
      field_simp
    have hI':c*I R≤c*I (q:ℝ):=mul_le_mul_of_nonneg_left (hMon hR hq.le) hc.le
    exact not_lt_of_ge (hI'.trans hI) hLt
  rw [hEq]
  apply (le_of_eq (by ring: c*((R^d)⁻¹*I R)=(c*I R)/(R^d))).trans
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hBound)
end
end R604
