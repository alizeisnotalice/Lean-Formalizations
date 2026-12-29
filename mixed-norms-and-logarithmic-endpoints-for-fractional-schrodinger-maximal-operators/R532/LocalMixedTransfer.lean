module
public import R532.LocalMixedFarMultiplier

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Literal weighted-input local strong estimate on a measurable set. -/
def LocalMixedStrongBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C>0,∀f:GlideSchwartz,
    eLpNorm (actualEndpointMaximal α s γ κ τ f) q (volume.restrict U)≤
      ENNReal.ofReal C*eLpNorm f p volume

def LocalMixedDiagonalBound (α s γ κ τ:ℝ)(r:ℝ≥0∞):Prop:=
  ∃C>0,∀f:GlideSchwartz,
    eLpNorm (actualEndpointMaximal α s γ κ τ f) r volume≤ENNReal.ofReal C*eLpNorm f r volume

theorem localMixed_bounded_radius {U:Set ℝ}(hU:Bornology.IsBounded U):
    ∃R>0,∀x∈U,|x|+1≤R:=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hU
  refine ⟨max R 0+1,by have H:=le_max_right R 0;linarith,?_⟩
  intro x hx
  have H:=hR hx
  rw [mem_closedBall,Real.dist_eq,sub_zero] at H
  linarith [le_max_left R 0]

theorem localMixed_bounded_measure {U:Set ℝ}(hU:Bornology.IsBounded U):
    volume U<⊤:=by
  obtain ⟨R,hR,hB⟩:=localMixed_bounded_radius hU
  have H:U⊆Icc (-R) R:=by
    intro x hx
    exact ⟨by linarith [hB x hx,neg_abs_le x],by linarith [hB x hx,le_abs_self x]⟩
  exact (measure_mono H).trans_lt measure_Icc_lt_top

/-- Actual local near/far receiver, valid also for a bounded input exponent
p=∞ and output q=1. No condition on a global diagonal estimate at p is
imposed: only the genuine chosen finite near exponent r is used. -/
theorem localMixed_strong_of_diagonal {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ:ℝ){p q r:ℝ≥0∞}(hp:1<p)(hq:1≤q)(hqr:q≤r)(hrp:r≤p)(hrfin:r≠⊤)
    {U:Set ℝ}(hU:MeasurableSet U)(hUb:Bornology.IsBounded U)
    (hDiag:LocalMixedDiagonalBound α s γ κ τ r):
    LocalMixedStrongBound α s γ κ τ p q U:=by
  obtain ⟨A,hA,hNear⟩:=hDiag
  obtain ⟨B,hB,hFar⟩:=localMixed_far_maximal hα hα1 hs γ κ τ hp
  obtain ⟨R,hR,hRadius⟩:=localMixed_bounded_radius hUb
  let E:=Icc (-2*R) (2*R)
  let μ:=volume.restrict U
  have hUfin:volume U≠⊤:=(localMixed_bounded_measure hUb).ne
  have hEfin:volume E≠⊤:=measure_Icc_lt_top.ne
  have hqfin:q≠⊤:=(hqr.trans_lt (lt_top_iff_ne_top.mpr hrfin)).ne
  have hq0:0<q:=zero_lt_one.trans_le hq
  have hr0:0<r:=hq0.trans_le hqr
  have hqR:0<q.toReal:=ENNReal.toReal_pos hq0.ne' hqfin
  have hrR:0<r.toReal:=ENNReal.toReal_pos hr0.ne' hrfin
  have hRle:1/p.toReal≤1/r.toReal:=by
    by_cases h:p=⊤
    · simp [h]
    · have hpR:0<p.toReal:=ENNReal.toReal_pos (zero_lt_one.trans hp).ne' h
      exact one_div_le_one_div_of_le hrR (ENNReal.toReal_mono h hrp)
  have hQle:1/r.toReal≤1/q.toReal:=one_div_le_one_div_of_le hqR (ENNReal.toReal_mono hrfin hqr)
  let X:=volume E^(1/r.toReal-1/p.toReal)
  let Y:=volume U^(1/q.toReal-1/r.toReal)
  let Z:=volume U^(1/q.toReal)
  have hX:X≠⊤:=ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hRle) hEfin
  have hY:Y≠⊤:=ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hQle) hUfin
  have hZ:Z≠⊤:=ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hqR.le) hUfin
  let C:=ENNReal.ofReal A*X*Y+ENNReal.ofReal B*Z
  have hC:C≠⊤:=ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX) hY,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ⟩
  refine ⟨1+C.toReal,by positivity,?_⟩
  intro f
  let g:=localMixedNear R hR f
  let h:=localMixedFar R hR f
  let M:=actualEndpointMaximal α s γ κ τ f
  let Mg:=actualEndpointMaximal α s γ κ τ g
  let Mh:=actualEndpointMaximal α s γ κ τ h
  let N:=eLpNorm f p volume
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hs γ κ τ f
  have hMg:Measurable Mg:=actualEndpointMaximal_measurable hα hs γ κ τ g
  have hMh:Measurable Mh:=actualEndpointMaximal_measurable hα hs γ κ τ h
  have hNg:eLpNorm Mg q μ≤(ENNReal.ofReal A*X*Y)*N:=by
    have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ) (f:=Mg) hqr hMg.aestronglyMeasurable
    unfold μ at H
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
    refine H.trans ?_
    have hN:eLpNorm Mg r (volume.restrict U)≤ENNReal.ofReal A*(N*X):=
      (eLpNorm_restrict_le Mg r volume U).trans ((hNear g).trans
        (mul_le_mul_right (localMixedNear_restricted_norm hR f p r hrp) _))
    change eLpNorm Mg r (volume.restrict U)*Y≤_
    exact (mul_le_mul_left hN _).trans_eq (by ac_rfl)
  have hNh:eLpNorm Mh q μ≤(ENNReal.ofReal B*Z)*N:=by
    have H:∀ᵐ x∂μ, Mh x≤ENNReal.ofReal B*N:=by
      filter_upwards [ae_restrict_mem (μ:=volume) hU] with x hx
      exact hFar hR f x (hRadius x hx)
    have H' := eLpNorm_mono_eNorm_ae (p:=q) hMh.aestronglyMeasurable (g:=fun _=>ENNReal.ofReal B*N) (by simpa using H)
    refine H'.trans_eq ?_
    rw [eLpNorm_const' _ hq0.ne' hqfin]
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    simp only [eNorm_eq_self]
    change ENNReal.ofReal B*N*Z=_
    ac_rfl
  have HM:eLpNorm M q μ≤eLpNorm (Mg+Mh) q μ:=by
    apply eLpNorm_mono_eNorm hM.aestronglyMeasurable
    intro x
    simpa only [eNorm_eq_self,Pi.add_apply] using localMixed_maximal_near_far hα hs γ κ τ hR f x
  refine HM.trans ((eLpNorm_add_le hq).trans ?_)
  calc
    _≤(ENNReal.ofReal A*X*Y)*N+(ENNReal.ofReal B*Z)*N:=add_le_add hNg hNh
    _=C*N:=by unfold C;rw [add_mul]
    _≤_:=mul_le_mul_left ((le_of_eq (ENNReal.ofReal_toReal hC).symm).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) _

theorem localMixed_weak_of_strong {α s γ κ τ:ℝ}{p q:ℝ≥0∞}
    (hq:1≤q)(hqfin:q≠⊤){U:Set ℝ}
    (h:LocalMixedStrongBound α s γ κ τ p q U):
    actualMixedWeakBound α s γ κ τ p q U:=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨C,hC,?_⟩
  intro f E hE hEU hEpos hEfin ell hell hTest
  have hq0:0<q:=zero_lt_one.trans_le hq
  have HM:eLpNorm (fun _:ℝ=>ENNReal.ofReal ell) q (volume.restrict E)≤
      eLpNorm (actualEndpointMaximal α s γ κ τ f) q (volume.restrict E):=by
    apply eLpNorm_mono_eNorm_ae aestronglyMeasurable_const
    simpa using hTest
  have HL:=eLpNorm_mono_measure (actualEndpointMaximal α s γ κ τ f) (Measure.restrict_mono hEU (le_rfl : (volume:Measure ℝ)≤volume))
    (p:=q)
  rw [eLpNorm_const' _ hq0.ne' hqfin,Measure.restrict_apply MeasurableSet.univ,univ_inter] at HM
  simpa only [eNorm_eq_self,ENNReal.toReal_div,ENNReal.toReal_one] using HM.trans (HL.trans (H f))

end
end R532
