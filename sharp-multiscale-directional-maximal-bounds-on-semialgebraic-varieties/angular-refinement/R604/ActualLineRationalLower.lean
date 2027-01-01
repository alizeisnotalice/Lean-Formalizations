module
public import R604.ActualPlaneProductPointLower
public import R604.ActualLineAE
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_lineAverage_measurable {b:ℕ}(v:Ambient b)(r:ℝ)(hr:0<r)
    {g:Ambient b→ℂ}(hg:Measurable g):
    Measurable (fun y=>ENNReal.ofReal (lineAverage v r g y)):=by
  have H:Measurable (fun p:Ambient b×ℝ=>‖g (p.1-p.2•v)‖):=(hg.comp (by fun_prop)).norm
  have HInt:Measurable (fun y:Ambient b=>∫t in Ioc (-r) r,‖g (y-t•v)‖):=
    H.stronglyMeasurable.integral_prod_right'.measurable
  unfold lineAverage
  simp only [intervalIntegral.integral_of_le (show -r≤r by linarith)]
  exact (measurable_const.mul HInt).ennreal_ofReal

def actualLineRatBound {b:ℕ}(V:Finset (Ambient b))(m:ℕ)(g:Ambient b→ℂ)(y:Ambient b):ℝ≥0∞:=
  ⨆v:V,⨆q:ℚ,⨆(_:0<q∧(q:ℝ)≤m),ENNReal.ofReal (lineAverage (v:Ambient b) q g y)

theorem actualLineRatBound_measurable {b:ℕ}(V:Finset (Ambient b))(m:ℕ){g:Ambient b→ℂ}(hg:Measurable g):
    Measurable (actualLineRatBound V m g):=by
  unfold actualLineRatBound
  apply Measurable.iSup;intro v
  apply Measurable.iSup;intro q
  apply Measurable.iSup;intro hq
  have hqr:0<(q:ℝ):=Rat.cast_pos.mpr hq.1
  change Measurable (fun y:Ambient b=>ENNReal.ofReal (lineAverage (v:Ambient b) (q:ℝ) g y))
  exact actual_lineAverage_measurable (v:Ambient b) (q:ℝ) hqr hg

theorem actualLineRatBound_mono {b:ℕ}(V:Finset (Ambient b))(g:Ambient b→ℂ)(y:Ambient b):
    Monotone (fun m=>actualLineRatBound V m g y):=by
  intro m l hl
  unfold actualLineRatBound
  refine iSup_le fun v=>iSup_le fun q=>iSup_le fun hq=>?_
  exact le_iSup_of_le v (le_iSup_of_le q (le_iSup_of_le ⟨hq.1,hq.2.trans (by exact_mod_cast hl)⟩ le_rfl))

theorem actual_line_unit_rat_eq_ae (n:ℕ){u:Ambient (n+1)}(hu:‖u‖=1)
    (g:Ambient (n+1)→ℂ)(hg:Measurable g)
    (hFin:(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤):
    ∀ᵐx:Ambient (n+1)∂volume,lineMaximal {u} g x=
      ⨆q:ℚ,⨆(_ : 0<q),ENNReal.ofReal (lineAverage u q g x):=by
  let e:=directionSliceEquiv n u
  let F:ℝ×(Fin n→ℝ)→ℝ:=fun p=>‖g (e p)‖
  have hF:Measurable F:=(hg.comp e.measurable).norm
  have he:=directionSliceEquiv_measurePreserving n u
  have hMass:(∫⁻p,ENNReal.ofReal (F p^2)∂(volume.prod volume))=∫⁻x,ENNReal.ofReal (‖g x‖^2):=
    he.lintegral_comp (hg.norm.pow_const 2).ennreal_ofReal
  have hTotal:(∫⁻z:Fin n→ℝ,∫⁻t:ℝ,ENNReal.ofReal (F (t,z)^2))≠⊤:=by
    rw [←lintegral_prod_symm' _ (hF.pow_const 2).ennreal_ofReal,hMass];exact hFin
  have hEach:∀ᵐz:Fin n→ℝ∂volume,(∫⁻t:ℝ,ENNReal.ofReal (F (t,z)^2))≠⊤:=
    (ae_lt_top (hF.pow_const 2).ennreal_ofReal.lintegral_prod_left' hTotal).mono (fun _ h=>h.ne)
  have hProd:∀ᵐp:ℝ×(Fin n→ℝ)∂volume,(∫⁻t:ℝ,ENNReal.ofReal (F (t,p.2)^2))≠⊤:=
    Measure.quasiMeasurePreserving_snd.ae hEach
  have hEq:∀ᵐp:ℝ×(Fin n→ℝ)∂volume,lineMaximal {u} g (e p)=
      ⨆q:ℚ,⨆(_ : 0<q),ENNReal.ofReal (lineAverage u q g (e p)):=by
    filter_upwards [hProd] with p hp
    rw [lineSlice_maximal_eq_good n hu g hg p hp]
    unfold slicedHL
    have hS:Measurable (fun t:ℝ=>F (t,p.2)):=hF.comp (measurable_id.prodMk measurable_const)
    rw [realCenteredHL_rat _ hS.ennreal_ofReal p.1]
    congr 1;funext q;congr 1;funext hq
    have hqr:0<(q:ℝ):=by exact_mod_cast hq
    rw [lineSlice_average n hu]
    exact (realHardAverage_eq_realBallAvg _ (fun _=>norm_nonneg _) _ hqr
      (real_sq_integrable_ball _ hS (fun _=>norm_nonneg _) hp p.1 q)).symm
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hEq] with x hX
  simpa only [MeasurableEquiv.apply_symm_apply] using hX

theorem actual_line_finite_rat_limit {n:ℕ}(V:Finset (Ambient (n+1)))
    (hV:∀v∈V,‖v‖=1)(g:Ambient (n+1)→ℂ)(hg:Measurable g)
    (hFin:(∫⁻x,ENNReal.ofReal (‖g x‖^2))≠⊤):
    ∀ᵐy:Ambient (n+1)∂volume,lineMaximal V g y=⨆m:ℕ,actualLineRatBound V m g y:=by
  have hAll:∀ᵐy:Ambient (n+1)∂volume,∀v∈V,lineMaximal {v} g y=
      ⨆q:ℚ,⨆(_ : 0<q),ENNReal.ofReal (lineAverage v q g y):=
    (ae_ball_iff V.finite_toSet.countable).mpr (fun v hv=>actual_line_unit_rat_eq_ae n (hV v hv) g hg hFin)
  filter_upwards [hAll] with y hy
  apply le_antisymm
  · rw [lineMaximal_eq_biSup]
    refine iSup₂_le fun v hv=>?_
    rw [hy v hv]
    refine iSup_le fun q=>iSup_le fun hq=>?_
    obtain ⟨m,hm⟩:=exists_nat_gt (q:ℝ)
    exact le_iSup_of_le m (le_iSup_of_le (⟨v,hv⟩:V) (le_iSup_of_le q (le_iSup_of_le ⟨hq,hm.le⟩ le_rfl)))
  · refine iSup_le fun m=>iSup_le fun (v:V)=>iSup_le fun q=>iSup_le fun hq=>?_
    exact le_iSup_of_le (v:Ambient (n+1)) (le_iSup_of_le v.property
      (le_iSup_of_le (q:ℝ) (le_iSup_of_le (by exact_mod_cast hq.1:0<(q:ℝ)) le_rfl)))
end
end R604
