module
public import R604.HelperHilbertSchwartzMaxBridge
public import R604.HelperMixedAE
public import R604.ActualLineFiniteNormTwo
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- The original finite physical Hilbert maximum, not a smooth proxy,
has the actual square estimate on every L² input once established on
Schwartz test functions, by the verified mixed subadditivity and crude finite-family norm. -/
theorem actual_hilbert_square_density_receiver (n:ℕ)(E:Finset (Ambient (n+1)))(hE:∀v∈E,v≠0)
    (K:ℝ≥0∞)(hK:K≠⊤)
    (hS:∀f:AmbientPacket (n+1),
      (∫⁻x,(lineHilbertMaximal E f x)^2∂volume)≤K*ENNReal.ofReal ‖f.toLp 2‖^2):
    ∀f:AmbientL2 (n+1),(∫⁻x,(lineHilbertMaximal E f x)^2∂volume)≤2*K*ENNReal.ofReal ‖f‖^2:=by
  intro f
  obtain ⟨p,hp⟩:=ambientPacket_dense_seq (n+1) f
  let g:=fun j:ℕ=>(p j).toLp 2
  have hg:Tendsto g atTop (𝓝 f):=hp
  let q:=fun j:ℕ=>f-g j
  have hq:Tendsto q atTop (𝓝 0):=by simpa [q] using (tendsto_const_nhds (x:=f) (f:=atTop)).sub hg
  let B:ℝ≥0∞:=(E.card:ℝ≥0∞)*24576
  have hB:B≠⊤:=by unfold B;finiteness
  have hPt:∀j,(∫⁻x,(lineHilbertMaximal E f x)^2∂volume)≤
    2*(K*ENNReal.ofReal ‖g j‖^2+B*ENNReal.ofReal ‖q j‖^2):=by
    intro j
    have hG:(∫⁻x,ENNReal.ofReal ‖p j x‖∂volume)≠⊤:=((hasFiniteIntegral_iff_norm (p j)).mp (p j).integrable.2).ne
    have hQ:(∫⁻x,ENNReal.ofReal (‖q j x‖^2)∂volume)≠⊤:=by rw [←ambientL2_square];finiteness
    have HM:=actual_hilbert_finite_mixed n E hE (p j) (q j)
      (p j).continuous.measurable (Lp.stronglyMeasurable _).measurable hG hQ
    have hAE:((p j:Ambient (n+1)→ℂ)+(q j:Ambient (n+1)→ℂ))=ᵐ[volume](f:Ambient (n+1)→ℂ):=by
      filter_upwards [(p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num),Lp.coeFn_sub f (g j)] with x hp0 hq0
      change p j x+q j x=f x
      rw [show q j x=f x-g j x from hq0,show p j x=g j x from hp0.symm]
      abel
    have hEq:=actual_hilbert_finite_ae_congr n E hE hAE
    have hSub:∀ᵐx∂volume,(lineHilbertMaximal E f x)^2≤
      2*((lineHilbertMaximal E (p j) x)^2+(lineHilbertMaximal E (q j) x)^2):=by
      filter_upwards [hEq,HM.2] with x hx hy
      exact (pow_le_pow_left' (hx ▸ hy) 2).trans (ennreal_add_sq_le _ _)
    apply (lintegral_mono_ae hSub).trans
    have hSmeas: AEMeasurable (lineHilbertMaximal E (p j)) volume:=
      (lineHilbert_finite_strong_two n E hE (p j) (p j).continuous.aestronglyMeasurable
        (by
          have h0:=ambientL2_square (n+1) (g j)
          have hEq':(∫⁻x,ENNReal.ofReal (‖p j x‖^2))=ENNReal.ofReal ‖g j‖^2:=by
            rw [h0];apply lintegral_congr_ae;filter_upwards [(p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)] with x hx;rw [hx]
          rw [hEq'];finiteness)).1
    have hQbound:=lineHilbert_finite_strong_two n E hE (q j) (Lp.memLp (q j)).aestronglyMeasurable hQ
    rw [lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤),lintegral_add_left' (hSmeas.pow_const 2)]
    apply mul_le_mul' le_rfl (add_le_add (hS (p j)) ?_)
    rw [←ambientL2_square] at hQbound
    exact hQbound.2
  have hgT:Tendsto (fun j=>ENNReal.ofReal ‖g j‖^2) atTop (𝓝 (ENNReal.ofReal ‖f‖^2)):=
    by simpa only [Function.comp_def,ENNReal.ofReal_pow (norm_nonneg _)] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg.norm.pow 2)
  have hqT:Tendsto (fun j=>ENNReal.ofReal ‖q j‖^2) atTop (𝓝 0):=by
    simpa only [Function.comp_def,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,ENNReal.ofReal_pow (norm_nonneg _)] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hq.norm.pow 2)
  have hA:Tendsto (fun j=>K*ENNReal.ofReal ‖g j‖^2) atTop
    (𝓝 (K*ENNReal.ofReal ‖f‖^2)):=(ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp hgT
  have hB0:Tendsto (fun j=>B*ENNReal.ofReal ‖q j‖^2) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul hB).continuousAt.tendsto.comp hqT
  have hLim:Tendsto (fun j=>2*(K*ENNReal.ofReal ‖g j‖^2+B*ENNReal.ofReal ‖q j‖^2)) atTop
    (𝓝 (2*(K*ENNReal.ofReal ‖f‖^2))):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul (by norm_num:(2:ℝ≥0∞)≠⊤)).continuousAt.tendsto.comp (hA.add hB0)
  have H:=le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=(∫⁻x,(lineHilbertMaximal E f x)^2)) (f:=atTop)) hLim hPt
  rwa [←mul_assoc] at H

theorem actual_hilbert_operator_norm_density_receiver (n:ℕ)(E:Finset (Ambient (n+1)))(hE:∀v∈E,v≠0)
    (K:ℝ≥0∞)(hK:K≠⊤)
    (hS:∀f:AmbientPacket (n+1),
      (∫⁻x,(lineHilbertMaximal E f x)^2∂volume)≤K*ENNReal.ofReal ‖f.toLp 2‖^2):
    strongOperatorNorm 2 (lineHilbertMaximal E)≤(2*K)^(1/2:ℝ):=by
  apply operatorNorm_two_of_square
  intro f hf hFin
  have hL:MemLp f 2 volume:=by
    rw [memLp_two_iff_integrable_sq_norm hf]
    refine ⟨(hf.norm.aemeasurable.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hEq:(fun x:Ambient (n+1)=>ENNReal.ofReal ‖‖f x‖^2‖)=(fun x=>ENNReal.ofReal (‖f x‖^2)):=by funext x;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rw [hEq]
    exact hFin.lt_top
  let F:=hL.toLp f
  have hEq:=actual_hilbert_finite_ae_congr n E hE hL.coeFn_toLp
  have H:=actual_hilbert_square_density_receiver n E hE K hK hS F
  rw [ambientL2_square] at H
  have hI:(∫⁻x,ENNReal.ofReal (‖F x‖^2))=(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply lintegral_congr_ae;filter_upwards [hL.coeFn_toLp] with x hx;rw [hx]
  rw [hI] at H
  have hO:(∫⁻x,(lineHilbertMaximal E F x)^2)=(∫⁻x,(lineHilbertMaximal E f x)^2):=by
    apply lintegral_congr_ae;filter_upwards [hEq] with x hx;rw [hx]
  rw [hO] at H
  exact ⟨(lineHilbert_finite_strong_two n E hE f hf hFin).1,H⟩

end
end R604
