module
public import R532.ActualDiagonalLargeMass
public import R532.ActualAnnularFractionalFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact scaling of the local large-mass estimate from the normalized
angular Fourier convention to the physical frequency N. -/
theorem largeDiagonal_physical_mass {α p C₀:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hC₀:1≤C₀)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃A<1-1/p,2/3<A∧∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,∀S:Set ℝ,MeasurableSet S→
      volume S≤ENNReal.ofReal (C₀*N^(α-1))→(∀x∉S,g x=0)→
      (∫x in E,‖fractionalAnnularPhysical α N T χ g x‖)≤
        J*N^(α*(1/2-1/p))*N^(1/p-1)*(∫y,‖g y‖^p)^(1/p)*
          min (N*volume.real E) ((N*volume.real E)^A):=by
  obtain ⟨A,hA,hA',J,hJ,hMass⟩:=diagonal_fractional_large_mass α p C₀ hα hα1 hp hC₀ hBroad χ hχ hSupp
  let K:=((2*Real.pi)^(p-1))^(1/p)
  refine ⟨A,hA,hA',J*K,by positivity,?_⟩
  intro E hE hEV T hT N hN hTime g S hS hVol hOff
  have hN0:0<N:=by linarith
  have hp0:0<p:=by linarith
  let F:=fractionalPhysicalSet E N
  let T':=fun u=>N^α*T (u/N)
  let f:LineL2:=(fractionalNormalizedPacket g N hN0).toLp 2
  let S':Set ℝ:={y|(2*Real.pi/N)*y∈S}
  have hFm:MeasurableSet F:=(measurable_id.div_const N) hE
  have hFv:volume F≠⊤:=by change volume (fractionalPhysicalSet E N)≠⊤;rw[fractionalPhysicalSet_mass E hE N hN0];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEV
  have hT':Measurable T':=measurable_const.mul (hT.comp (measurable_id.div_const N))
  have hR:1≤N^α:=Real.one_le_rpow hN hα.le
  have hTime':∀u∈F,|T' u|≤N^α:=by
    intro u hu
    unfold T'
    rw[abs_mul,abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    exact (mul_le_mul_of_nonneg_left (hTime (u/N) hu) (Real.rpow_nonneg hN0.le _)).trans_eq (mul_one _)
  have hS'm:MeasurableSet S':=(measurable_const.mul measurable_id) hS
  have ha:0<2*Real.pi/N:=div_pos Real.two_pi_pos hN0
  have hS'V:volume S'≤ENNReal.ofReal (C₀*N^α):=by
    have he:volume S'=ENNReal.ofReal ((2*Real.pi/N)⁻¹)*volume S:=by
      change volume ((fun y:ℝ=>(2*Real.pi/N)*y) ⁻¹' S)=_
      have H:=Measure.map_apply (μ:=volume) (f:=fun y:ℝ=>(2*Real.pi/N)*y) (measurable_const.mul measurable_id) hS
      rw[←H,Real.map_volume_mul_left ha.ne',Measure.smul_apply,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
    rw[he]
    refine (mul_le_mul_right hVol _).trans ?_
    rw[←ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    apply ENNReal.ofReal_le_ofReal
    have hπ:1≤2*Real.pi:=by linarith[Real.two_le_pi]
    have hInv:(2*Real.pi/N)⁻¹≤N:=by
      rw[inv_div]
      apply (div_le_iff₀ Real.two_pi_pos).mpr
      simpa only[mul_one] using mul_le_mul_of_nonneg_left hπ hN0.le
    calc
      _≤N*(C₀*N^(α-1)):=mul_le_mul_of_nonneg_right hInv (by positivity)
      _=C₀*N^α:=by rw[Real.rpow_sub hN0,Real.rpow_one];field_simp
  have hSupp':∀ᵐ y∂volume,y∈S'∨f y=0:=by
    filter_upwards[SchwartzMap.coeFn_toLp (fractionalNormalizedPacket g N hN0) (by norm_num:(2:ℝ≥0∞)≠0) volume] with y hy
    by_cases h:y∈S'
    · exact Or.inl h
    · right
      rw[hy,fractionalNormalizedPacket_apply,hOff _ h,mul_zero]
  have H:=hMass F hFm hFv T' hT' (N^α) hR hTime' f (fractionalNormalizedPacket_memLp g N p hN0 hp0) S' hS'm hS'V hSupp'
  let U:=fun x=>‖fractionalAnnularPhysical α N T χ g x‖
  have he:∀u,‖fractionalAnnularEvolution α T' χ f u‖=U (u/N):=by
    intro u
    have HH:=fractionalAnnularPhysical_scale α N hN0 T χ g (u/N)
    rw[show N*(u/N)=u by field_simp] at HH
    exact congrArg norm HH.symm
  simp_rw[he] at H
  rw[fractionalPhysicalSet_integral E hE N hN0 U] at H
  have hM:volume.real F=N*volume.real E:=by
    unfold Measure.real F
    rw[fractionalPhysicalSet_mass E hE N hN0,ENNReal.toReal_mul,ENNReal.toReal_ofReal hN0.le]
  have hg:physicalPMass p f=(2*Real.pi)^(p-1)*N*(∫y,‖g y‖^p):=fractionalNormalizedPacket_mass g N p hN0
  have hP:0≤∫y,‖g y‖^p:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  unfold physicalPNorm at H
  rw[hM,hg,Real.mul_rpow (by positivity) hP,
    Real.mul_rpow (Real.rpow_nonneg Real.two_pi_pos.le _) hN0.le,
    ←Real.rpow_mul hN0.le] at H
  change (∫x in E,U x)≤_
  apply (mul_le_mul_iff_of_pos_left hN0).mp
  refine H.trans_eq ?_
  have hN':N^(1/p)=N*N^(1/p-1):=by rw[Real.rpow_sub hN0,Real.rpow_one];field_simp
  rw[hN']
  unfold K
  ring
end
end R532
