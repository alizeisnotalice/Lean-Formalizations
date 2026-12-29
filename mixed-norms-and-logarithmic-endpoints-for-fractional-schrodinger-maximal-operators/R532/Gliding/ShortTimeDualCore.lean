module
public import R532.Gliding.ShortTimeDualApprox

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem shortDual_integral_bound {K h:ℝ→ℂ}{p q:ℝ≥0∞}[ENNReal.HolderConjugate p q]
    (hK:AEStronglyMeasurable K volume)(hh:AEStronglyMeasurable h volume):
    ‖∫x,K x*h x‖ₑ≤ eLpNorm K p volume*eLpNorm h q volume:=by
  have H:=eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ:=volume) (f:=K) (g:=h) (p:=p) (q:=q) (r:=1)
    (fun u v:ℂ=>u*v) 1 (fun h1 h2=>h1.mul h2) hK hh
    (ae_of_all _ (fun y=>by rw [eNorm_mul,one_mul]))
  rw [one_mul] at H
  have hM:AEStronglyMeasurable (fun x=>K x*h x) volume:=hK.mul hh
  rw [eLpNorm_one_eq_lintegral_eNorm hM] at H
  exact (eNorm_integral_le_lintegral_eNorm _).trans H

theorem shortDual_integrable {K h:ℝ→ℂ}{p q:ℝ≥0∞}[ENNReal.HolderConjugate p q]
    (hK:MemLp K p volume)(hh:MemLp h q volume):Integrable (fun x=>K x*h x):=by
  have H:=eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ:=volume) (f:=K) (g:=h) (p:=p) (q:=q) (r:=1)
    (fun u v:ℂ=>u*v) 1 (fun h1 h2=>h1.mul h2) hK.aestronglyMeasurable hh.aestronglyMeasurable
    (ae_of_all _ (fun y=>by rw [eNorm_mul,one_mul]))
  rw [one_mul] at H
  apply memLp_one_iff_integrable.mp
  exact (memLp_iff_eLpNorm_of_pos (by norm_num:(0:ℝ≥0∞)<1)).2 (H.trans_lt (ENNReal.mul_lt_top hK.eLpNorm_lt_top hh.eLpNorm_lt_top))

theorem shortDual_finite_extension {K h:ℝ→ℂ}{p q:ℝ≥0∞}[ENNReal.HolderConjugate p q]
    (hq:q≠(∞:ℝ≥0∞))(hK:MemLp K p volume)(hh:MemLp h q volume)(S:ℝ≥0∞)
    (hS:S≠(∞:ℝ≥0∞))(hBound:∀g:GlideSchwartz,‖∫x,K x*g x‖ₑ≤S*eLpNorm g q volume):
    ‖∫x,K x*h x‖ₑ≤S*eLpNorm h q volume:=by
  have hq1:1≤q:=ENNReal.HolderConjugate.one_le q p
  have hq0:0<q:=zero_lt_one.trans_le hq1
  have H(n:ℕ):∃u:ℝ→ℂ,HasCompactSupport u ∧ ContDiff ℝ (∞:ℕ∞ω) u ∧ eLpNorm (h-u) q volume≤ENNReal.ofReal (1/((n:ℝ)+1)):=
    hh.exist_eLpNorm_sub_le hq hq1 (show 0<1/((n:ℝ)+1) by positivity)
  choose v hvC hvS hvE using H
  let u:=fun n=>(hvC n).toSchwartzMap (hvS n)
  have hU(n:ℕ):MemLp (u n) q volume:=(u n).memLp q hq0.ne'
  have hErr(n:ℕ):eLpNorm (h-(u n:ℝ→ℂ)) q volume≤ENNReal.ofReal (1/((n:ℝ)+1)):=hvE n
  have Hnorm(n:ℕ):eLpNorm (u n) q volume≤eLpNorm h q volume+ENNReal.ofReal (1/((n:ℝ)+1)):=by
    have H':eLpNorm (u n) q volume=eLpNorm (h- (h-(u n:ℝ→ℂ))) q volume:=by
      congr 1;funext x;simp
    rw [H']
    exact (eLpNorm_sub_le hq1).trans (add_le_add le_rfl (hErr n))
  have hInt:=shortDual_integrable hK hh
  have Hpair(n:ℕ):‖∫x,K x*h x‖ₑ≤
      S*(eLpNorm h q volume+ENNReal.ofReal (1/((n:ℝ)+1)))+
        eLpNorm K p volume*ENNReal.ofReal (1/((n:ℝ)+1)):=by
    have hUintegrable:=shortDual_integrable hK (hU n)
    have HH: (∫x,K x*h x)=(∫x,K x*u n x)+(∫x,K x*(h x-u n x)):=by
      rw [show (fun x=>K x*(h x-u n x))=(fun x=>K x*h x)-(fun x=>K x*u n x) by funext x;exact mul_sub _ _ _,
        ]
      change _=(∫x,K x*u n x)+(∫x,K x*h x-K x*u n x)
      rw [integral_sub hInt hUintegrable,add_sub_cancel]
    rw [HH]
    refine (eNorm_add_le _ _).trans (add_le_add ((hBound (u n)).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (Hnorm n) (by positivity)
    · exact (shortDual_integral_bound hK.aestronglyMeasurable (hh.sub (hU n)).aestronglyMeasurable).trans (mul_le_mul_of_nonneg_left (hErr n) (by positivity))
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
  have h0:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [one_div,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hN)
  have Hlim:Tendsto (fun n:ℕ=>S*(eLpNorm h q volume+ENNReal.ofReal (1/((n:ℝ)+1)))+
    eLpNorm K p volume*ENNReal.ofReal (1/((n:ℝ)+1))) atTop
      (𝓝 (S*eLpNorm h q volume)):=by
    have HH:=(ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x:=eLpNorm h q volume)).add h0) (a:=S) (Or.inr hS)).add
      (ENNReal.Tendsto.const_mul h0 (a:=eLpNorm K p volume) (Or.inr hK.eLpNorm_lt_top.ne))
    simpa only [add_zero,mul_zero] using HH
  exact ge_of_tendsto' Hlim Hpair

theorem shortDual_infty_extension {K h:ℝ→ℂ}(hK:Integrable K)(hh:MemLp h 2 volume){R:ℝ}(hR:0<R)
    (hSupp:∀x:ℝ,R< |x|→h x=0)(S:ℝ≥0∞)
    (hBound:∀g:GlideSchwartz,‖∫x,K x*g x‖ₑ≤S*eLpNorm g (∞:ℝ≥0∞) volume):
    ‖∫x,K x*shortDualSaturate 1 (h x)‖ₑ≤S:=by
  obtain ⟨u,hU,hLim⟩:=shortDual_bounded_approx hh (B:=1) (by norm_num) hR hSupp
  have hBound' (n:ℕ):‖∫x,K x*u n x‖ₑ≤S:=by
    refine (hBound (u n)).trans ?_
    have H:eLpNorm (u n) (∞:ℝ≥0∞) volume≤1:=by
      rw [eLpNorm_exponent_top (u n).continuous.aestronglyMeasurable]
      exact (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (hU n))).trans_eq ENNReal.ofReal_one
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (by positivity : 0≤S)
  have H:Tendsto (fun n:ℕ=>∫x,K x*u n x) atTop (𝓝 (∫x,K x*shortDualSaturate 1 (h x))):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖K x‖)
    · exact Eventually.of_forall (fun n=>hK.aestronglyMeasurable.mul (u n).continuous.aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      exact ae_of_all _ (fun x=>by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hU n x))
    · exact hK.norm
    · exact hLim.mono (fun x hx=>hx.const_mul (K x))
  exact le_of_tendsto' (continuous_eNorm.continuousAt.tendsto.comp H) hBound'

end
end R532
