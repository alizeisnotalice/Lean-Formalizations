module
public import R532.ActualMovingFullMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def ActualMovingWeak (α s p q:ℝ):Prop:=
  ∃C:ℝ≥0∞,C≠⊤∧∀g:SchwartzMap ℝ ℂ,∀t>0,
    volume {x|ENNReal.ofReal t<actualEndpointMaximal α s 0 0 0 g x}≤
      (C*eLpNorm g (ENNReal.ofReal p) volume/ENNReal.ofReal t)^q

theorem actualMoving_weak_of_mass {α s p q:ℝ}(hα:0<α)(hs:0<s)(hp:0<p)(hq:1<q)
    (H:ActualMovingRestrictedMass α s p q):ActualMovingWeak α s p q:=by
  obtain ⟨C,hC,HC⟩:=H
  refine ⟨C,hC,?_⟩
  intro g t ht
  let A:=eLpNorm g (ENNReal.ofReal p) volume
  have hA:A≠⊤:=by
    have hG:MemLp g (ENNReal.ofReal p) volume:=g.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp) volume
    exact hG.eLpNorm_lt_top.ne
  let M:=actualEndpointMaximal α s 0 0 0 g
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hs 0 0 0 g
  obtain ⟨B,hB,hBM⟩:=actualEndpoint_zeroLog_uniform_bound hα hs g
  have hFin(x:ℝ):M x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBM x)
  let F:ℝ→ℂ:=fun x=>(M x).toReal
  have hF:Measurable F:=Complex.continuous_ofReal.measurable.comp hM.ennreal_toReal
  have hNorm(x:ℝ):‖F x‖=(M x).toReal:=by dsimp [F];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have he(x:ℝ):ENNReal.ofReal ‖F x‖=M x:=by rw [hNorm,ENNReal.ofReal_toReal (hFin x)]
  have hFI:∀E⊆(univ:Set ℝ),MeasurableSet E→volume E≠⊤→IntegrableOn (fun x=>‖F x‖) E:=by
    intro E _ hE hEV
    haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
    apply (integrable_const B).mono' hF.norm.aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (norm_nonneg _),hNorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBM x)).trans_eq (ENNReal.toReal_ofReal hB)
  let K:=C.toReal*A.toReal
  have hK:0≤K:=by unfold K;positivity
  have hMass:∀E⊆(univ:Set ℝ),MeasurableSet E→volume E≠⊤→(∫x in E,‖F x‖)≤K*(volume.real E)^(1-1/q):=by
    intro E hEU hE hEV
    have H:=HC g E hE hEV
    have hE0:0≤1-1/q:=by rw [sub_nonneg,div_le_one (by linarith)];linarith
    have HH:ENNReal.ofReal (∫x in E,‖F x‖)≤ENNReal.ofReal (K*(volume.real E)^(1-1/q)):=by
      rw [ofReal_integral_eq_lintegral_ofReal (hFI E hEU hE hEV) (ae_of_all _ fun x=>norm_nonneg _)]
      simp_rw [he]
      unfold K
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC,ENNReal.ofReal_toReal hA,
        ←ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hE0,Measure.real,ENNReal.ofReal_toReal hEV]
      exact H.trans_eq (by dsimp [A];ac_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HH
  have H:=annular_weak_of_mass MeasurableSet.univ F hF hFI q K hq hK hMass t ht
  simp only [univ_inter] at H
  have hSet:{x|ENNReal.ofReal t<M x}={x|t<‖F x‖}:=by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←he x,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  change volume {x|ENNReal.ofReal t<M x}≤_
  rw [hSet]
  refine H.trans_eq ?_
  rw [←ENNReal.ofReal_rpow_of_nonneg (div_nonneg hK ht.le) (by linarith),ENNReal.ofReal_div_of_pos ht]
  unfold K
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC,ENNReal.ofReal_toReal hA]

end
end R532
