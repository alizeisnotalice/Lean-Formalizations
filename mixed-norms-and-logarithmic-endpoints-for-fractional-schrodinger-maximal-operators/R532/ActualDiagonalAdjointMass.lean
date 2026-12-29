module
public import R532.ActualDiagonalPhysicalKernel
public import R532.ActualDiagonalFractionalPhysical
public import R532.ActualCrossingDualNorm

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_adjointScale_eq (A:ActualL2Operator){N:ℝ}(hN:0<N)(s s₀:ℝ)(u:ActualL2):
    actualAdjointScale ((N^(-s):ℝ)•A) N s s₀ u=N^(-s₀)•A.adjoint u:=by
  have hAdj:((N^(-s):ℝ)•A).adjoint u=(N^(-s):ℝ)•A.adjoint u:=by
    apply ext_inner_right ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪u,(N^(-s):ℝ)•A f⟫_ℂ=⟪(N^(-s):ℝ)•A.adjoint u,f⟫_ℂ
    rw [inner_smul_right_eq_smul,inner_smul_left_eq_smul,ContinuousLinearMap.adjoint_inner_left]
  rw [actualAdjointScale,hAdj,smul_smul,←Real.rpow_add hN,show s-s₀+ -s= -s₀ by ring]

theorem diagonalPhysical_adjoint_mass
    {α p q r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hq:q=2*p/(p-1))
    (hpr:p.HolderConjugate r)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃J≥0,∀(N:ℝ)(hN:1≤N),∀(T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→
      ∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B),
      ∀s:ℝ, ActualEndpointAdjointBound
        ((N^(-s):ℝ)•(diagonalPhysicalData (zero_lt_one.trans_le hN) α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator)
        N s (1/p-1/q+α*(1/2-1/p)) r (1-1/q) J:=by
  have hExp:AnnularExponent p q:=Or.inl ⟨hp,hp3,hq⟩
  have hSupp:FractionalAnnularSupport χ:=by
    intro ξ hξ
    by_contra hn
    have hh:=hs (subset_closure (show ξ∈Function.support χ from hn))
    exact hξ hh
  obtain ⟨J,hJ,HM⟩:=fractional_annular_physical_mass α p q hα hα1 hExp hBroad χ hχ hSupp
  refine ⟨J,hJ,?_⟩
  intro N hN T hT ht E hE hEV B hB hχB s
  have hN0:0<N:=zero_lt_one.trans_le hN
  let D:=diagonalPhysicalData hN0 α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  let A:=D.physicalOperator
  let s₁:=1/p-1/q+α*(1/2-1/p)
  let v₁:=1-1/q
  have hq0:0<q:=by rw [hq];exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hq1:1≤q:=by
    rw [hq]
    apply (le_div_iff₀ (by linarith : 0<p-1)).2
    linarith
  have hv:0≤v₁:=by dsimp[v₁];exact sub_nonneg.mpr ((div_le_one hq0).2 hq1)
  have hp0:0<p:=by linarith
  have hr:0<r:=hpr.symm.pos
  intro S hS hSV0 hSV h hh
  intro u
  change eLpNorm' (actualAdjointScale ((N^(-s):ℝ)•A) N s s₁ u:ℝ→ℂ) r volume≤_
  rw [diagonal_adjointScale_eq A hN0 s s₁]
  let L:=J*N^s₁*(volume.real S)^v₁
  have hL:0≤L:=by dsimp[L];positivity
  have hTest(g:SchwartzMap ℝ ℂ):‖⟪A.adjoint u,g.toLp 2 volume⟫_ℂ‖≤L*lpNorm g (ENNReal.ofReal p) volume:=by
    rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
    let F:=fractionalAnnularPhysical α N T χ g
    have hAe:(A (g.toLp 2 volume):ℝ→ℂ)=ᵐ[volume] E.indicator F:=
      diagonalPhysicalData_schwartz_ae hN0 α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB g
    have hUE:(u:ℝ→ℂ)=ᵐ[volume] h:=(actualSupportedTest_memLp hh hS hSV).coeFn_toLp
    have hEq:(∫x:ℝ,⟪u x,(A (g.toLp 2 volume):ActualL2) x⟫_ℂ)=
        ∫x in S∩E,conj (h x)*F x:=by
      rw [←integral_indicator (hS.inter hE)]
      apply integral_congr_ae
      filter_upwards [hAe,hUE] with x hx hu
      rw [hx,hu,RCLike.inner_apply']
      by_cases hxE:x∈E <;> by_cases hxS:x∈S <;> simp [hxE,hxS,hh.2.2,F]
    rw [hEq]
    have Hmass:=HM (S∩E) (hS.inter hE) (ne_top_of_le_ne_top hSV (measure_mono inter_subset_left)) T hT N hN
      (fun x _=>ht x) g
    have hInt:IntegrableOn F (S∩E) volume:=by
      have hL2:MemLp F 2 (volume.restrict (S∩E)):=by
        have hMem:MemLp (A (g.toLp 2 volume):ℝ→ℂ) 2 (volume.restrict (S∩E)):=(Lp.memLp _).restrict _
        have heq:(A (g.toLp 2 volume):ℝ→ℂ)=ᵐ[volume.restrict (S∩E)] F:=by
          filter_upwards [ae_restrict_of_ae hAe,ae_restrict_mem (hS.inter hE)] with x h1 h2
          rw [h1,indicator_of_mem h2.2]
        exact MemLp.congr_norm hMem (hMem.aestronglyMeasurable.congr heq) (heq.mono fun x hx=>congrArg norm hx)
      haveI:IsFiniteMeasure (volume.restrict (S∩E)):=⟨by simpa using (measure_mono inter_subset_left |>.trans_lt hSV.lt_top)⟩
      exact hL2.integrable (by norm_num)
    have hhI:IntegrableOn (fun x=>conj (h x)*F x) (S∩E) volume:=by
      apply hInt.norm.mono' ((Complex.continuous_conj.measurable.comp hh.1).aestronglyMeasurable.mul hInt.aestronglyMeasurable)
      exact ae_of_all _ fun x=>by change ‖conj (h x)*F x‖≤‖F x‖;rw [norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg (F x)) (hh.2.1 x)
    have H0:‖∫x in S∩E,conj (h x)*F x‖≤∫x in S∩E,‖F x‖:=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae hhI.norm hInt.norm
        (ae_of_all _ fun x=>by change ‖conj (h x)*F x‖≤‖F x‖;rw [norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg (F x)) (hh.2.1 x)))
    have hVol:volume.real (S∩E)≤volume.real S:=ENNReal.toReal_mono hSV (measure_mono inter_subset_left)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top
      g.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le,←one_div]
    have hPow:N^(1/p-1/q)*(N^α)^(1/2-1/p)=N^s₁:=by
      rw [←Real.rpow_mul hN0.le,←Real.rpow_add hN0]
    refine H0.trans (Hmass.trans ?_)
    have hV:=Real.rpow_le_rpow measureReal_nonneg hVol hv
    calc
      _=J*(N^(1/p-1/q)*(N^α)^(1/2-1/p))*(volume.real (S∩E))^v₁*(∫x,‖g x‖^p)^(1/p):=by ring
      _=J*N^s₁*(volume.real (S∩E))^v₁*(∫x,‖g x‖^p)^(1/p):=by rw [hPow]
      _≤J*N^s₁*(volume.real S)^v₁*(∫x,‖g x‖^p)^(1/p):=by gcongr
      _=_:=rfl
  have hDual:=actualCrossing_dual_norm hp hpr hL (A.adjoint u) hTest
  have hScale:=Lp.coeFn_smul (N^(-s₁):ℝ) (A.adjoint u)
  refine (eLpNorm'_congr_norm_ae (hScale.mono fun x hx=>congrArg norm hx)).trans_le ?_
  rw [eLpNorm'_const_smul (N^(-s₁):ℝ) hr,←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
  refine (show ENNReal.ofReal (N^(-s₁))*eLpNorm' (A.adjoint u:ℝ→ℂ) r volume≤ENNReal.ofReal (N^(-s₁))*ENNReal.ofReal L by gcongr).trans_eq ?_
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
  congr 1
  unfold L
  calc
    _=(N^(-s₁)*N^s₁)*J*(volume.real S)^v₁:=by ring
    _=_:=by rw [←Real.rpow_add hN0,neg_add_cancel,Real.rpow_zero,one_mul];rfl

end
end R532
