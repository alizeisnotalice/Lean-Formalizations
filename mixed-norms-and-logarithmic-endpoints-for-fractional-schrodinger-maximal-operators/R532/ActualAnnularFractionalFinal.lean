module
public import R532.ActualAnnularFractionalPhysical
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def fractionalPhysicalSet (E:Set ℝ)(N:ℝ):Set ℝ:={u|u/N∈E}

theorem fractionalPhysicalSet_mass (E:Set ℝ)(hE:MeasurableSet E)(N:ℝ)(hN:0<N):
    volume (fractionalPhysicalSet E N)=ENNReal.ofReal N*volume E:=by
  have he:fractionalPhysicalSet E N=(fun u:ℝ=>N⁻¹*u)⁻¹'E:=by ext u;simp[fractionalPhysicalSet,div_eq_inv_mul]
  have H:=Measure.map_apply (μ:=volume) (f:=fun u:ℝ=>N⁻¹*u) (measurable_const.mul measurable_id) hE
  rw[he,←H,Real.map_volume_mul_left (inv_ne_zero hN.ne')]
  simp[abs_of_pos hN,Measure.smul_apply]

theorem fractionalPhysicalSet_integral (E:Set ℝ)(hE:MeasurableSet E)(N:ℝ)(hN:0<N)(F:ℝ→ℝ):
    ∫u in fractionalPhysicalSet E N,F (u/N)=N*(∫u in E,F u):=by
  have hS:MeasurableSet (fractionalPhysicalSet E N):=(measurable_id.div_const N) hE
  rw[←integral_indicator hS]
  have he:(fractionalPhysicalSet E N).indicator (fun u=>F (u/N))=fun u=>E.indicator F (u/N):=by
    funext u
    by_cases h:u/N∈E <;> simp[fractionalPhysicalSet,h]
  rw[he,Measure.integral_comp_div,abs_of_pos hN,smul_eq_mul,integral_indicator hE]

theorem fractional_annular_physical_mass (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,
      (∫x in E,‖fractionalAnnularPhysical α N T χ g x‖)≤
        J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q)*(∫y,‖g y‖^p)^(1/p):=by
  obtain ⟨J,hJ,hMass⟩:=fractional_annular_normalized_mass α p q hα hα1 hExp hBroad χ hχ hSupp
  refine ⟨J*((2*Real.pi)^(p-1))^(1/p),by positivity,?_⟩
  intro E hE hVol T hT N hN hTime g
  have hN0:0<N:=by linarith
  have hp0:0<p:=by linarith[(annularExponent_bounds hExp).1]
  let F:=fractionalPhysicalSet E N
  let T':=fun u=>N^α*T (u/N)
  let f:LineL2:=(fractionalNormalizedPacket g N hN0).toLp 2
  have hFm:MeasurableSet F:=(measurable_id.div_const N) hE
  have hFv:volume F≠⊤:=by change volume (fractionalPhysicalSet E N)≠⊤;rw[fractionalPhysicalSet_mass E hE N hN0];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVol
  have hT':Measurable T':=measurable_const.mul (hT.comp (measurable_id.div_const N))
  have hR:1≤N^α:=Real.one_le_rpow hN hα.le
  have hTime':∀u∈F,|T' u|≤N^α:=by
    intro u hu
    unfold T'
    rw[abs_mul,abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    exact (mul_le_mul_of_nonneg_left (hTime (u/N) hu) (Real.rpow_nonneg hN0.le _)).trans_eq (mul_one _)
  have H:=hMass F hFm hFv T' hT' (N^α) hR hTime' f (fractionalNormalizedPacket_memLp g N p hN0 hp0)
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
  rw[hM,hg,Real.mul_rpow hN0.le measureReal_nonneg,Real.mul_rpow (by positivity) hP,
    Real.mul_rpow (Real.rpow_nonneg Real.two_pi_pos.le _) hN0.le] at H
  have H':(∫x in E,U x)≤(J*(N^α)^(1/2-1/p)*(N^(1-1/q)*volume.real E^(1-1/q))*
      (((2*Real.pi)^(p-1))^(1/p)*N^(1/p)*(∫y,‖g y‖^p)^(1/p)))/N:=by
    apply (le_div_iff₀ hN0).mpr
    simpa only[mul_comm] using H
  refine H'.trans_eq ?_
  have HN:N^(1-1/q)*N^(1/p)/N=N^(1/p-1/q):=by
    rw[←Real.rpow_add hN0]
    conv_lhs=>enter[2];rw[←Real.rpow_one N]
    rw[←Real.rpow_sub hN0]
    congr 1;ring
  calc
    _=(N^(1-1/q)*N^(1/p)/N)*(J*((2*Real.pi)^(p-1))^(1/p)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q)*(∫y,‖g y‖^p)^(1/p)):=by ring
    _=_:=by rw[HN];ring

theorem fractional_annular_physical_weak (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀T:ℝ→ℝ,Measurable T→∀N≥1,(∀x,|T x|≤1)→∀g:LinePacket,∀t>0,
      volume {x|t<‖fractionalAnnularPhysical α N T χ g x‖}≤
      ENNReal.ofReal ((J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(∫y,‖g y‖^p)^(1/p)/t)^q):=by
  obtain ⟨J,hJ,hMass⟩:=fractional_annular_physical_mass α p q hα hα1 hExp hBroad χ hχ hSupp
  obtain ⟨D,hD⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hχ.continuous.continuousOn
  let B:=max 0 D
  have hB:0≤B:=le_max_left _ _
  have hχB:∀ξ,‖χ ξ‖≤B:=by
    intro ξ
    by_cases hx:ξ∈Icc (-2:ℝ) 2
    · exact (hD ξ hx).trans (le_max_right _ _)
    · rw[fractionalAnnular_band χ hSupp ξ hx,norm_zero];exact hB
  refine ⟨J,hJ,?_⟩
  intro T hT N hN hTime g t ht
  have hN0:0<N:=by linarith
  let K:=J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(∫y,‖g y‖^p)^(1/p)
  have hK:0≤K:=by unfold K;positivity
  have hq:1<q:=(annularExponent_bounds hExp).2.2
  have H:=annular_weak_of_mass (E:=Set.univ) MeasurableSet.univ (fractionalAnnularPhysical α N T χ g)
    (fractionalPhysical_measurable α N hN0 T hT χ hχ.continuous.measurable g)
    (fun S hSub hSm hFin=>fractionalPhysical_integrableOn hFin α N hN0 T hT χ hχ.continuous.measurable g B hB hχB) q K hq hK
    (fun S hSub hSm hFin=>(hMass S hSm hFin T hT N hN (fun x _=>hTime x) g).trans_eq (by unfold K;ring)) t ht
  simpa[K] using H
end
end R532
