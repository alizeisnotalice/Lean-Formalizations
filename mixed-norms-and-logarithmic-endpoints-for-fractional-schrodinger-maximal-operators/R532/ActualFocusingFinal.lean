module
public import R532.ActualFocusingLargeMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFocusing_mass_large {α p q₀:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hq:3<q₀):
    ActualFocusingMass α p (p*q₀/3):=by
  let q:ℝ:=p*q₀/3
  let χ:=actualFocusingCutoff
  obtain ⟨J,hJ,hMass⟩:=actualFocusing_normalized_large_mass hα hα1 hp hq
  have he:3/(p*q₀)=1/q:=by unfold q;field_simp [show p≠0 by linarith,show q₀≠0 by linarith]
  simp_rw [he] at hMass
  refine ⟨J*((2*Real.pi)^(p-1))^(1/p),by positivity,?_⟩
  intro E hE hVol T hT N hN hTime g
  change (∫x in E,‖actualPhysicalAnnularOperator α N T χ g x‖)≤_
  simp_rw [actualPhysicalAnnularOperator_eq]
  change (∫x in E,‖fractionalAnnularPhysical α N T χ g x‖)≤J*((2*Real.pi)^(p-1))^(1/p)*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q)*(∫y,‖g y‖^p)^(1/p)
  have hN0:0<N:=by linarith
  have hp0:0<p:=by linarith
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
  change (∫u in F,‖fractionalAnnularEvolution α T' χ f u‖)≤_ at H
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


theorem actualFocusing_full_strong_large {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpq:p<q):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  let q₀:=3*(1+q/p)/2
  have hq₀:3<q₀:=by
    have h:= (one_lt_div (by linarith:0<p)).mpr hpq
    unfold q₀;linarith
  have he:p*q₀/3=(p+q)/2:=by unfold q₀;field_simp [show p≠0 by linarith] <;> ring
  exact actualFocusing_full_strong_of_mass hα hα1 (by linarith) hpq.le (by rw [he];linarith)
    (by rw [he];linarith) (actualFocusing_mass_large hα hα1 hp hq₀)

theorem actualFocusing_full_strong {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p<q)(hq:2*p/(p-1)<q):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  rcases lt_trichotomy p 3 with h|h|h
  · exact actualFocusing_full_strong_small hα hα1 hp h hpq.le hq
  · subst p;exact actualFocusing_full_strong_cubic hα hα1 hpq
  · exact actualFocusing_full_strong_large hα hα1 h hpq
end
end R532
