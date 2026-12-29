module
public import R532.ActualDiagonalAdjointMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform ContDiff SchwartzMap
noncomputable section

theorem diagonal_fractional_strong_mass {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)
    (hpr:p.HolderConjugate r)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,
      (∫x in E,‖fractionalAnnularPhysical α N T χ g x‖)≤
        J*N^(α/(2*p))*(volume.real E)^(1/r)*(∫y,‖g y‖^p)^(1/p):=by
  let q:=2*p/(p-1)
  have hExp:AnnularExponent p q:=Or.inl ⟨hp,hp3,rfl⟩
  obtain ⟨J,hJ,hPower⟩:=diagonal_fractional_physical_power α p q hα hα1 hExp hBroad χ hχ hSupp
  have hExp':p/2-p/q=1/2:=by dsimp[q];field_simp;ring
  obtain ⟨D,hD⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hχ.continuous.continuousOn
  let D':=max 0 D
  have hD':0≤D':=le_max_left _ _
  have hχD:∀ξ,‖χ ξ‖≤D':=by
    intro ξ
    by_cases hx:ξ∈Icc (-2:ℝ) 2
    · exact (hD ξ hx).trans (le_max_right _ _)
    · rw[fractionalAnnular_band χ hSupp ξ hx,norm_zero];exact hD'
  refine ⟨J^(1/p),by positivity,?_⟩
  intro E hE hEV T hT N hN hTime g
  have hN0:0<N:=by linarith
  have hp0:0<p:=by linarith
  have hr0:0<r:=hpr.symm.pos
  let μ:=volume.restrict E
  have : IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  let F:=fractionalAnnularPhysical α N T χ g
  have hM:=fractionalPhysical_measurable α N hN0 T hT χ hχ.continuous.measurable g
  let B:=∫ξ,D'*(‖angularFourier g ξ‖/(2*Real.pi))
  have hB:0≤B:=integral_nonneg fun _=>by dsimp[B];positivity
  have hFB:∀x,‖F x‖≤B:=by
    intro x
    unfold F fractionalAnnularPhysical angularEvolution actualPhaseEvolution
    apply (norm_integral_le_integral_norm _).trans
    have hI:Integrable (angularFourier g):=by
      have he:angularFourier g=(fun ξ=>(𝓕 g) (ξ/(2*Real.pi))):=by
        funext ξ
        rw[angularFourier_eq,SchwartzMap.fourier_coe]
      rw[he]
      exact (𝓕 g).integrable.comp_div Real.two_pi_pos.ne'
    apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) ((hI.norm.div_const _).const_mul D')
    exact ae_of_all _ fun ξ=>by
      change ‖χ (ξ/N)*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ‖≤_
      rw[norm_mul,physicalPhaseDensity_norm]
      exact mul_le_mul_of_nonneg_right (hχD _) (by positivity)
  have hFp:MemLp F (ENNReal.ofReal p) μ:=(memLp_const B).mono' hM.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa only[Real.norm_eq_abs,abs_of_nonneg hB] using hFB x)
  have H:=integral_mul_norm_le_Lp_mul_Lq hpr hFp (show MemLp (fun _ :ℝ=>(1:ℂ)) (ENNReal.ofReal r) μ from memLp_const _)
  simp only[norm_one,mul_one,Real.one_rpow,integral_const,smul_eq_mul] at H
  have hH:=hPower E hE hEV T hT N hN hTime g
  rw[hExp'] at hH
  have hPower':(∫x in E,‖F x‖^p)^(1/p)≤(J*(N^α)^(1/2:ℝ)*(∫y,‖g y‖^p))^(1/p):=
    Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) hH (by positivity)
  have he:(volume.restrict E).real univ=volume.real E:=by unfold Measure.real;rw[Measure.restrict_apply_univ]
  rw[he] at H
  apply H.trans
  refine (mul_le_mul_of_nonneg_right hPower' (Real.rpow_nonneg measureReal_nonneg _)).trans_eq ?_
  rw[Real.mul_rpow (by positivity) (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hJ (Real.rpow_nonneg (Real.rpow_nonneg hN0.le _) _),
    ←Real.rpow_mul (Real.rpow_nonneg hN0.le _),←Real.rpow_mul hN0.le,
    show α*(1/2*(1/p))=α/(2*p) by ring]
  ring
end
end R532
