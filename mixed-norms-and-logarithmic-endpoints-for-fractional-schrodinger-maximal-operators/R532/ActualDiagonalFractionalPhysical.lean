module
public import R532.ActualDiagonalFractionalGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform SchwartzMap
noncomputable section

theorem diagonal_fractional_physical_power (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)(hBroad:FullAnnularBroadLaw)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,
      (∫x in E,‖fractionalAnnularPhysical α N T χ g x‖^p)≤
        J*(N^α)^(p/2-p/q)*(∫y,‖g y‖^p):=by
  obtain ⟨J,hJ,hMass⟩:=diagonal_fractional_annular_power α p q hα hα1 hExp hBroad χ hχ hSupp
  refine ⟨J*(2*Real.pi)^(p-1),by positivity,?_⟩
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
  let U:=fun x=>‖fractionalAnnularPhysical α N T χ g x‖^p
  have he:∀u,‖fractionalAnnularEvolution α T' χ f u‖^p=U (u/N):=by
    intro u
    have HH:=fractionalAnnularPhysical_scale α N hN0 T χ g (u/N)
    rw[show N*(u/N)=u by field_simp] at HH
    exact congrArg (fun z:ℂ=>‖z‖^p) HH.symm
  simp_rw[he] at H
  rw[fractionalPhysicalSet_integral E hE N hN0 U] at H
  rw[fractionalNormalizedPacket_mass g N p hN0] at H
  change (∫x in E,U x)≤_
  apply (mul_le_mul_iff_of_pos_left hN0).mp
  exact H.trans_eq (by ring)
end
end R532
