module

public import R543.ActualParameterCurve
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem oneDim_span {v:EVec 1}(hv:v≠0):(ℝ ∙ v :Submodule ℝ (EVec 1))=⊤:=by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_singleton hv,finrank_euclideanSpace_fin]

theorem oneDim_slab_ball (v:EVec 1)(hv:‖v‖=1)(a r:ℝ):
    euclideanSlab v a r=ball (a•v) r :=by
  ext x
  obtain ⟨c,rfl⟩:=(Submodule.span_singleton_eq_top_iff ℝ v).mp (oneDim_span (by rw [←norm_ne_zero_iff,hv];norm_num)) x
  change |⟪v,c•v⟫-a|< r ↔ dist (c•v) (a•v)< r
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one]

theorem actual_oneDim_UP_ANC (σ:Measure (EVec 1)){D β dstar:ℝ}
    (hD:1< D)(hβ:0< β)(hβ1:β< 1)(hd:0< dstar)(hdiam:dstar≤ Metric.diam σ.support)
    (hUP:uniformlyPerfect σ D β):
    wideEuclideanANC σ 3 (parameterCutoff dstar) (fun t=>β⁻¹*t^(reverseExponent D β)) :=by
  intro x r hr hr0 t ht ht1 v hv a
  rw [oneDim_slab_ball v hv]
  by_cases h: (ball x r∩ball (a•v) (t*r)).Nonempty
  · obtain ⟨y,hy⟩:=h
    have hSep:=separated_of_support_diam σ hd hdiam
    have hcut:2*r≤ dstar/2:=by unfold parameterCutoff at hr0;linarith [min_le_right (1:ℝ) (dstar/4)]
    have hh:=uniformlyPerfect_power σ hD hβ hβ1 hUP hSep (a•v) (mul_pos ht hr) (by nlinarith) hcut
    rw [mul_div_cancel_right₀ _ hr.ne'] at hh
    have hSub:ball (a•v) r⊆ball x (3*r):=by
      intro z hz
      have hxy:dist y x< r:=hy.1
      have hya:dist y (a•v)< t*r:=hy.2
      have hza:dist z (a•v)< r:=hz
      have h:=dist_triangle z (a•v) x
      have h':=dist_triangle (a•v) y x
      rw [dist_comm (a•v) y] at h'
      exact h.trans_lt (by nlinarith)
    exact (measure_mono inter_subset_right).trans (hh.trans (mul_le_mul_right (measure_mono hSub) _))
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty];exact bot_le

theorem actual_oneDim_UP_flattening (σ:Measure (EVec 1))[IsProbabilityMeasure σ]
    {D β dstar:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hd:0< dstar)(hdiam:dstar≤ Metric.diam σ.support)
    (hUP:uniformlyPerfect σ D β){M:ℕ}(hSupp:∀ᵐx∂σ,‖x‖≤(M:ℝ)){ε:ℝ}(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∃C≥ 0,∀R≥ 1,ballFourierMoment σ p R≤ C*R^ε :=by
  let φ (t:ℝ):ℝ:=β⁻¹*t^(reverseExponent D β)
  have hφ:ancModulus φ:=by
    intro e he
    let δ:=reverseExponent D β
    have hδ:0< δ:=reverseExponent_pos hD hβ hβ1
    let t₀:=(e*β)^(1/δ)
    have ht₀:0< t₀:=by unfold t₀;positivity
    refine ⟨t₀,ht₀,?_⟩
    intro t ht hlt
    have hpow:=Real.rpow_le_rpow ht.le hlt.le hδ.le
    have heq:t₀^δ=e*β:=by unfold t₀;rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hδ.ne',Real.rpow_one]
    unfold φ
    exact (mul_le_mul_of_nonneg_left (hpow.trans_eq heq) (inv_nonneg.mpr hβ.le)).trans_eq (by field_simp [hβ.ne'] <;> ring)
  have hr:0< parameterCutoff dstar:=lt_min zero_lt_one (by positivity)
  obtain ⟨m,hm,H⟩:=actual_euclidean_ANC_bounded_diameter_moment (d:=1) (by norm_num) 3 (by norm_num) φ hφ ε hε
  obtain ⟨C,hC,h⟩:=H (parameterCutoff dstar) hr M
  refine ⟨2*m,by omega,⟨m,by omega⟩,C,hC.le,?_⟩
  intro R hR
  have hANC:=actual_oneDim_UP_ANC σ hD hβ hβ1 hd hdiam hUP
  exact h σ (fun x _=>hANC x) 0 (hSupp.mono fun x hx=>by simpa [dist_zero_right] using hx) R hR

end
end R543.Actual
