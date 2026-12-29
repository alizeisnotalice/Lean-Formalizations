module
public import R532.ActualDiagonalSupportHolder
public import R532.ActualAnnularFractionalGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform ContDiff
noncomputable section

theorem diagonal_fractional_sup (α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(f:LineL2)(x:ℝ):
    ‖fractionalAnnularEvolution α T χ f x‖≤D*‖f‖:=by
  let F:=fun ξ=>‖physicalFrequencyCutoff f χ ξ‖/(2*Real.pi)
  have he:F=ᵐ[volume](Ioc (-2:ℝ) 2).indicator F:=by
    filter_upwards[Measure.ae_ne volume (-2:ℝ)] with ξ hξ
    by_cases h:ξ∈Ioc (-2:ℝ) 2
    · simp[h]
    · have H:ξ∉Icc (-2:ℝ) 2:=fun H=>h ⟨lt_of_le_of_ne H.1 (Ne.symm hξ),H.2⟩
      simp[F,h,physicalFrequencyCutoff,fractionalAnnular_band χ hSupp ξ H]
  have H:=norm_integral_le_integral_norm (μ:=volume) (physicalPhaseDensity (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x))
  unfold fractionalAnnularEvolution actualPhaseEvolution
  simp only[one_mul]
  simp_rw[physicalPhaseDensity_norm] at H
  apply H.trans
  change (∫ξ,F ξ)≤_
  rw[integral_congr_ae he,integral_indicator measurableSet_Ioc]
  change (∫ξ,F ξ∂baseν)≤_
  rw[integral_congr_ae (show F=ᵐ[baseν](fun ξ=>‖χ ξ*annularPhysicalInput f ξ‖/(2*Real.pi)) by
    filter_upwards[annularPhysicalInput_ae f] with ξ hξ
    simp[F,physicalFrequencyCutoff,hξ])]
  have hI:Integrable (fun ξ=>D*‖annularPhysicalInput f ξ‖/(2*Real.pi)) baseν:=by
    have : IsFiniteMeasure baseν:=by unfold baseν;infer_instance
    exact (((Lp.memLp (annularPhysicalInput f)).integrable (by norm_num)).norm.const_mul D).div_const _
  have hN:∀ξ,0≤‖χ ξ*annularPhysicalInput f ξ‖/(2*Real.pi):=fun _=>by positivity
  have HB:∀ξ,‖χ ξ*annularPhysicalInput f ξ‖/(2*Real.pi)≤D*‖annularPhysicalInput f ξ‖/(2*Real.pi):=by
    intro ξ
    rw[norm_mul]
    apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
    exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
  apply (integral_mono_of_nonneg (ae_of_all _ hN) hI (ae_of_all _ HB)).trans
  rw[integral_div,integral_const_mul]
  have HH:=frequencyLp_L1 (annularPhysicalInput f)
  have Hf:=annularPhysicalInput_norm f
  apply (div_le_iff₀ Real.two_pi_pos).mpr
  nlinarith only[mul_le_mul_of_nonneg_left HH hD,mul_le_mul_of_nonneg_left Hf (show 0≤2*D by positivity),
      mul_nonneg (show 0≤Real.pi-1 by linarith[Real.two_le_pi]) (show 0≤2*D*‖f‖ by positivity)]

theorem diagonal_large_exponent (p:ℝ)(hp:3<p):
    ∃r,2≤r∧r<3∧r<p∧(1+1/r)/2<1-1/p:=by
  let a:=max 2 (p/(p-2))
  have hp2:0<p-2:=by linarith
  have ha:a<3:=max_lt_iff.mpr ⟨by norm_num,(div_lt_iff₀ hp2).mpr (by linarith)⟩
  let r:=(a+3)/2
  have hA:2≤a:=le_max_left _ _
  have hr:2≤r:=by dsimp[r];linarith
  have hrp:0<r:=by linarith
  have hR:r<3:=by dsimp[r];linarith
  refine ⟨r,hr,hR,by linarith,?_⟩
  have H:p/(p-2)<r:=(show p/(p-2)≤a from le_max_right _ _).trans_lt (by dsimp[r];linarith)
  have H':p<r*(p-2):=(div_lt_iff₀ hp2).mp H
  have H'':1/r<(p-2)/p:=(div_lt_div_iff₀ hrp (by linarith:0<p)).mpr (by nlinarith)
  rw[sub_div,div_self (by linarith:p≠0),show 2/p=2*(1/p) by ring] at H''
  linarith

theorem physicalPNorm_two (f:LineL2):physicalPNorm 2 f=‖f‖:=by
  unfold physicalPNorm physicalPMass
  simp_rw[Real.rpow_two]
  rw[←frequencyL2_norm_sq,←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]

theorem diagonal_fractional_large_mass (α p C₀:ℝ)(hα:0<α)(hα1:α<1)(hp:3<p)(hC₀:1≤C₀)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃A<1-1/p,2/3<A∧∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→
      ∀T:ℝ→ℝ,Measurable T→∀R≥1,(∀x∈E,|T x|≤R)→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      ∀S:Set ℝ,MeasurableSet S→volume S≤ENNReal.ofReal (C₀*R)→
      (∀ᵐ y∂volume,y∈S∨f y=0)→
      (∫x in E,‖fractionalAnnularEvolution α T χ f x‖)≤
        J*R^(1/2-1/p)*physicalPNorm p f*min (volume.real E) ((volume.real E)^A):=by
  obtain ⟨r,hr,hR,hrp,hA⟩:=diagonal_large_exponent p hp
  have hr0:0<r:=by linarith
  have hp0:0<p:=by linarith
  let q:=2*r/(r-1)
  let A:=(1+1/r)/2
  have hE:AnnularExponent r q:=Or.inl ⟨hr,hR,rfl⟩
  have hA':2/3<A:=by
    have H:1/3<1/r:=(div_lt_div_iff₀ (by norm_num) hr0).mpr (by linarith)
    dsimp[A];linarith
  have hq0:0<q:=by dsimp[q];exact div_pos (by positivity) (by linarith)
  have heA:1-1/q=A:=by dsimp[q,A];field_simp;ring
  obtain ⟨B,hB,hMass⟩:=fractional_annular_normalized_mass α r q hα hα1 hE hBroad χ hχ hSupp
  obtain ⟨D,hD⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hχ.continuous.continuousOn
  let D':=max 0 D
  have hD':0≤D':=le_max_left _ _
  have hχD:∀ξ,‖χ ξ‖≤D':=by
    intro ξ
    by_cases hx:ξ∈Icc (-2:ℝ) 2
    · exact (hD ξ hx).trans (le_max_right _ _)
    · rw[fractionalAnnular_band χ hSupp ξ hx,norm_zero];exact hD'
  let J:=max (D'*C₀^(1/2-1/p)) (B*C₀^(1/r-1/p))
  have hJ:0≤J:=le_trans (by positivity:0≤D'*C₀^(1/2-1/p)) (le_max_left _ _)
  refine ⟨A,hA,hA',J,hJ,?_⟩
  intro E hEm hVol T hT R hR1 hTime f hf S hS hV hSupp'
  have hR0:0<R:=by linarith
  have hC0:0<C₀:=by linarith
  obtain ⟨hfR,hRnorm⟩:=diagonal_support_holder f p r hr0 hrp.le hf S hS (C₀*R) (by positivity) hV hSupp'
  obtain ⟨hf2,h2norm⟩:=diagonal_support_holder f p 2 (by norm_num) (by linarith) hf S hS (C₀*R) (by positivity) hV hSupp'
  rw[physicalPNorm_two] at h2norm
  have H:=hMass E hEm hVol T hT R hR1 hTime f hfR
  rw[heA] at H
  have hPN:0≤physicalPNorm p f:=Real.rpow_nonneg (physicalPMass_nonneg _ _) _
  have H1:(∫x in E,‖fractionalAnnularEvolution α T χ f x‖)≤
      J*R^(1/2-1/p)*physicalPNorm p f*(volume.real E)^A:=by
    apply H.trans
    refine (mul_le_mul_of_nonneg_left hRnorm (by positivity:B*R^(1/2-1/r)*(volume.real E)^A≥0)).trans ?_
    rw[Real.mul_rpow hC0.le hR0.le]
    have he:R^(1/2-1/r)*R^(1/r-1/p)=R^(1/2-1/p):=by rw[←Real.rpow_add hR0];congr 1;ring
    calc
      _=(B*C₀^(1/r-1/p))*R^(1/2-1/p)*physicalPNorm p f*(volume.real E)^A:=by rw[←he];ring
      _≤_:=by gcongr;exact le_max_right _ _
  have H2:(∫x in E,‖fractionalAnnularEvolution α T χ f x‖)≤
      J*R^(1/2-1/p)*physicalPNorm p f*volume.real E:=by
    have : IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
    have hI:IntegrableOn (fun x=>‖fractionalAnnularEvolution α T χ f x‖) E:=by
      apply (integrable_const (D'*‖f‖)).mono'
        (fractionalAnnular_measurable α T hT χ hχ.continuous.measurable f).norm.aestronglyMeasurable
      exact ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (norm_nonneg _)];exact diagonal_fractional_sup α T χ hSupp D' hD' hχD f x
    have HH:=integral_mono hI (integrable_const _) (diagonal_fractional_sup α T χ hSupp D' hD' hχD f)
    rw[integral_const,smul_eq_mul] at HH
    rw[Measure.real,Measure.restrict_apply_univ] at HH
    change _≤volume.real E*(D'*‖f‖) at HH
    apply HH.trans
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2norm hD') measureReal_nonneg).trans ?_
    rw[Real.mul_rpow hC0.le hR0.le]
    calc
      _=(D'*C₀^(1/2-1/p))*R^(1/2-1/p)*physicalPNorm p f*volume.real E:=by ring
      _≤_:=by gcongr;exact le_max_left _ _
  rw[mul_min_of_nonneg _ _ (by positivity:J*R^(1/2-1/p)*physicalPNorm p f≥0)]
  exact le_min H2 H1
end
end R532
