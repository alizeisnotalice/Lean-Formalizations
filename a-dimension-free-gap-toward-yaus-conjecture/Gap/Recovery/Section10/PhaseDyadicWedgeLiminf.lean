module
public import Gap.Recovery.Section10.PhaseLpLiminfCost
public import Gap.Endpoint.TransferWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct

set_option maxHeartbeats 1600000 in
theorem phase_dyadic_wedge_liminf {n:ℕ}(hn:0<n){f:Amb n→ℝ}(hf:MemLp f 2 (round n))
    {Y:Amb n→Amb n}(hY:Measurable Y)
    {h t:ℝ}(hh:0<h)(ht:0<t):
    let u:=roundH2Gradient (roundPrimitiveGraphMap hn (mul_pos hh ht).le (hf.toLp f))
    (∫⁻x,ENNReal.ofReal (‖bivector (Y x) (u x)‖^2)∂round n)≤
      liminf (fun m:ℕ=>∫⁻x,ENNReal.ofReal (‖bivector (Y x)
        (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,heatApply (kernel n) v f y) x)‖^2)∂round n) atTop:=by
  intro u
  let a m:=shortDyadicFraction h m*t
  have ha m:0<a m:=mul_pos (shortDyadicFraction_pos hh m) ht
  have hal m:a m≤h*t:=mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le
  let w m:=roundH2Gradient (roundPrimitiveGraphMap hn (mul_pos hh ht).le (hf.toLp f)-
    roundPrimitiveGraphMap hn (ha m).le (hf.toLp f))
  let G m:=gradS (fun y=>∫v in a m..h*t,heatApply (kernel n) v f y)
  have hw m:w m=ᵐ[round n] G m:=roundPrimitiveGraphMap_gradient_difference hn (ha m) (hal m) hf
  have hT:Tendsto a atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa only [a,zero_mul] using (shortDyadicFraction_tendsto h).mul_const t,
      Eventually.of_forall ha⟩
  have hU:Tendsto (fun m=>roundH2Gradient (roundPrimitiveGraphMap hn (ha m).le (hf.toLp f))) atTop (𝓝 0):=by
    have hg: Tendsto (fun m=>roundPrimitiveGraphMap hn (ha m).le (hf.toLp f)) atTop (𝓝 0):=by
      have he: (fun m=>roundPrimitiveGraphMap hn (ha m).le (hf.toLp f)) =
          fun m=>roundPrimitiveGraphMap hn (le_max_left 0 (a m)) (hf.toLp f):=by
        funext m
        let J:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg (hf.toLp f)
        change J ⟨a m,(ha m).le⟩=J ⟨max 0 (a m),le_max_left _ _⟩
        exact congrArg J (NNReal.eq (max_eq_right (ha m).le).symm)
      rw [he]
      exact (roundPrimitiveGraphMap_initial hn (hf.toLp f)).comp hT
    simpa only [Function.comp_def,map_zero] using ((roundH2Gradient (n:=n)).continuous.tendsto 0).comp hg
  have hwu:Tendsto w atTop (𝓝 u):=by
    have he:w=fun m=>u-roundH2Gradient (roundPrimitiveGraphMap hn (ha m).le (hf.toLp f)):=by
      funext m
      unfold w;rw [map_sub]
    rw [he]
    simpa only [sub_zero] using tendsto_const_nhds.sub hU
  let q (x:Amb n)(v:Amb n):ℝ≥0∞:=ENNReal.ofReal (‖bivector (Y x) v‖^2)
  have hq:∀x,Continuous (q x):=fun x=>ENNReal.continuous_ofReal.comp ((continuous_bivector continuous_const continuous_id).norm.pow 2)
  have hm(m:ℕ):AEMeasurable (fun x=>q x (w m x)) (round n):=by
    have hwₘ:AEMeasurable (fun x=>w m x) (round n):=(Lp.aestronglyMeasurable (w m)).aemeasurable
    unfold q
    simp_rw [bivector_norm_sq_gram]
    exact (((hY.aemeasurable.norm.pow_const 2).mul (hwₘ.norm.pow_const 2)).sub
      ((hY.aemeasurable.inner hwₘ).pow_const 2)).ennreal_ofReal
  have hB:=phase_lp_liminf_cost hwu hq hm
  have he(m:ℕ):(∫⁻x,q x (w m x)∂round n)=(∫⁻x,q x (G m x)∂round n):=by
    apply lintegral_congr_ae
    filter_upwards [hw m] with x hx
    rw [hx]
  simpa only [he,q,G,a] using hB
end YauGap.Recovery
