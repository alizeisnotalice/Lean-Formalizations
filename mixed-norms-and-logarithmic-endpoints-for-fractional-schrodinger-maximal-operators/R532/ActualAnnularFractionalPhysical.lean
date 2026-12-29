module
public import R532.ActualAnnularFractionalPacket
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def fractionalAnnularPhysical (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:LinePacket)(x:ℝ):ℂ:=
  angularEvolution (fractionalPhase α) (fun ξ=>χ (ξ/N)) g (x,T x)

theorem fractionalAnnularPhysical_scale (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:LinePacket)(x:ℝ):
    fractionalAnnularPhysical α N T χ g x=
      fractionalAnnularEvolution α (fun u=>N^α*T (u/N)) χ ((fractionalNormalizedPacket g N hN).toLp 2) (N*x):=by
  let f:LineL2:=(fractionalNormalizedPacket g N hN).toLp 2
  have hFour:(𝓕 f:LineL2)=ᵐ[volume]fun ξ=>(N:ℂ)*angularFourier g (N*ξ):=by
    unfold f
    rw[SchwartzMap.toLp_fourier_eq]
    filter_upwards[SchwartzMap.coeFn_toLp (𝓕 (fractionalNormalizedPacket g N hN)) (by norm_num:(2:ℝ≥0∞)≠0) volume] with ξ hξ
    rw[hξ,fractionalNormalizedPacket_fourier]
  have hF:physicalFrequencyCutoff f χ=ᵐ[volume]fun ξ=>χ ξ*((N:ℂ)*angularFourier g (N*ξ)):=by
    filter_upwards[hFour] with ξ hξ
    unfold physicalFrequencyCutoff
    rw[hξ]
  change _=actualPhaseEvolution (fractionalPhase α) (physicalFrequencyCutoff f χ) (fun _=>1) (N*x,N^α*T (N*x/N))
  rw[actualPhaseEvolution_congr _ _ _ hF,show N*x/N=x by field_simp]
  let F:=fun ξ=>χ (ξ/N)*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ
  have he:∀ξ,physicalPhaseDensity (fractionalPhase α) (fun ξ=>χ ξ*((N:ℂ)*angularFourier g (N*ξ))) (N*x,N^α*T x) ξ=
      (N:ℂ)*F (N*ξ):=by
    intro ξ
    have hP:fractionalPhase α (N*ξ)=N^α*fractionalPhase α ξ:=by
      unfold fractionalPhase
      rw[abs_mul,abs_of_pos hN,Real.mul_rpow hN.le (abs_nonneg _)]
    unfold F physicalPhaseDensity
    dsimp only[Prod.fst,Prod.snd]
    rw[hP,show N*ξ/N=ξ by field_simp,show N*x*ξ+N^α*T x*fractionalPhase α ξ=x*(N*ξ)+T x*(N^α*fractionalPhase α ξ) by ring]
    ring
  unfold actualPhaseEvolution fractionalAnnularPhysical angularEvolution
  simp only[one_mul]
  change (∫ξ,F ξ)=_
  simp_rw[he]
  rw[integral_const_mul,Measure.integral_comp_mul_left F N,abs_of_pos (inv_pos.mpr hN),Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hN.ne']

theorem fractionalPhysical_measurable (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(g:LinePacket):
    Measurable (fractionalAnnularPhysical α N T χ g):=by
  rw[show fractionalAnnularPhysical α N T χ g=(fun x=>fractionalAnnularEvolution α (fun u=>N^α*T (u/N)) χ ((fractionalNormalizedPacket g N hN).toLp 2) (N*x)) from funext (fractionalAnnularPhysical_scale α N hN T χ g)]
  exact (fractionalAnnular_measurable α _ (measurable_const.mul (hT.comp (measurable_id.div_const N))) χ hχ _).comp
    (measurable_const.mul measurable_id)

theorem fractionalPhysical_integrableOn {E:Set ℝ}(hVol:volume E≠⊤)(α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(g:LinePacket)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D):
    IntegrableOn (fun x=>‖fractionalAnnularPhysical α N T χ g x‖) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  let F:=fun ξ=>D*(‖angularFourier g ξ‖/(2*Real.pi))
  have hF:0≤∫ξ,F ξ:=integral_nonneg fun _=>by unfold F;positivity
  apply (integrable_const (∫ξ,F ξ)).mono' (fractionalPhysical_measurable α N hN T hT χ hχ g).norm.aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw[Real.norm_of_nonneg (norm_nonneg _)]
    unfold fractionalAnnularPhysical angularEvolution actualPhaseEvolution
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI:Integrable (angularFourier g):=by
      have he:angularFourier g=(fun ξ=>(𝓕 g) (ξ/(2*Real.pi))):=by
        funext ξ
        rw[angularFourier_eq,SchwartzMap.fourier_coe]
      rw[he]
      exact (𝓕 g).integrable.comp_div Real.two_pi_pos.ne'
    have hG:Integrable F:=(hI.norm.div_const _).const_mul _
    apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hG
    exact ae_of_all _ fun ξ=>by
      change ‖χ (ξ/N)*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ‖≤F ξ
      rw[norm_mul,physicalPhaseDensity_norm]
      exact mul_le_mul_of_nonneg_right (hχD _) (by positivity)
end
end R532
