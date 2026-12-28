module
public import R552.ActualDiskAnalyticZeros
public import R552.ActualDiskFactorPhase
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Function
open scoped ENNReal ComplexConjugate BigOperators

theorem phaseUnit_nat_mul (n:ℕ)(t:ℝ):phaseUnit ((n:ℝ)*t)=phaseUnit t^n:=by
  unfold phaseUnit
  push_cast
  rw [mul_assoc,←Complex.exp_natCast_mul]

theorem phaseUnit_finset_sum {ι:Type*}(S:Finset ι)(f:ι→ℝ):phaseUnit (∑i∈S,f i)=∏i∈S,phaseUnit (f i):=by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phaseUnit_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,phaseUnit_add,ih]

theorem phaseUnit_re (t:ℝ):(phaseUnit t).re=Real.cos t:=by simp [phaseUnit,Complex.exp_ofReal_mul_I_re]

/-- Counts actual analytic interior and boundary zeros with full multiplicities.
The continuous phase is lifted only for the genuinely zero-free residual;
boundary-root factors retain a signed real amplitude and half-turn phase. -/
theorem actual_disk_zero_order_count {f:ℂ→ℂ}{R:ℝ}(hR:1<R)
    (hf:AnalyticOnNhd ℂ f (Metric.closedBall 0 R))(hn:∃z∈Metric.closedBall (0:ℂ) R,f z≠0):
    ∃ S:Finset ℂ,∃ m:ℂ→ℕ,
      (∀z∈Metric.closedBall 0 R,analyticOrderAt f z=(m z:ℕ∞)) ∧ (∀z,z∉S→m z=0) ∧
      (∀z∈S,0<m z) ∧
      ((∑z∈S,m z*phaseFactorWeight z):ℕ∞)≤({z:ℂ|‖z‖=1 ∧ (f z).re=0}:Set ℂ).encard:=by
  classical
  obtain ⟨S,m,g,hS,hOrder,hOutside,hg,hgn,hEq⟩:=actual_analytic_disk_zeros (zero_lt_one.trans hR) hf hn
  let U:=Metric.ball (0:ℂ) R
  have hUN:U.Nonempty:=⟨0,by simp [U,zero_lt_one.trans hR]⟩
  letI : ContractibleSpace U := (convex_ball (0:ℂ) R).contractibleSpace hUN
  have hsc:IsSimplyConnected U:=inferInstanceAs (SimplyConnectedSpace U)
  have h0:0∉g '' U:=by
    rintro ⟨z,hz,h⟩
    exact hgn z (Metric.ball_subset_closedBall hz) h
  obtain ⟨L,hL,hExp⟩:=Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball (hg.continuousOn.mono Metric.ball_subset_closedBall) h0
  have hz (t:ℝ):phaseUnit t∈U:=by
    change dist (phaseUnit t) 0<R
    rwa [dist_zero_right,phaseUnit_norm]
  have hLphase:Continuous (fun t:ℝ=>(L (phaseUnit t)).im):=Complex.continuous_im.comp
    (hL.comp_continuous (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) hz)
  let ψ (t:ℝ):ℝ:=(L (phaseUnit t)).im+∑z∈S,(m z:ℝ)*phaseFactor z t
  have hψ:Continuous ψ:=hLphase.add (continuous_finsetSum _ fun z hz=> (phaseFactor_continuous z).const_mul _)
  let W:ℕ:=∑z∈S,m z*phaseFactorWeight z
  have hgain:ψ (2*Real.pi)=ψ 0+(W:ℝ)*Real.pi:=by
    unfold ψ W
    have hperiod:phaseUnit (2*Real.pi)=phaseUnit 0:=by simpa only [zero_add] using phaseUnit_period 0
    rw [hperiod]
    push_cast
    simp only [phaseFactor_gain,mul_add,Finset.sum_add_distrib,mul_assoc,Finset.sum_mul]
    ring
  have hzero (t:ℝ)(ht:t∈Ico (0:ℝ) (2*Real.pi))(hcos:Real.cos (ψ t)=0):(f (Circle.exp t:ℂ)).re=0:=by
    rw [←phaseUnit_coe]
    choose a ha using fun z:ℂ=>phaseFactor_representation z t
    have hG:g (phaseUnit t)=(Real.exp ((L (phaseUnit t)).re):ℂ)*phaseUnit (L (phaseUnit t)).im:=by
      have hE:=hExp (hz t)
      change Complex.exp (L (phaseUnit t))=g (phaseUnit t) at hE
      rw [←hE]
      let w:=L (phaseUnit t)
      change Complex.exp w=(Real.exp w.re:ℂ)*phaseUnit w.im
      rw [phaseUnit,Complex.ofReal_exp,←Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    rw [hEq (Metric.ball_subset_closedBall (hz t))]
    dsimp only
    rw [hG]
    simp_rw [ha,mul_pow]
    rw [Finset.prod_mul_distrib]
    simp_rw [←phaseUnit_nat_mul]
    rw [←phaseUnit_finset_sum]
    have hh:(Real.exp (L (phaseUnit t)).re:ℂ)*phaseUnit (L (phaseUnit t)).im*
      ((∏x∈S,(a x:ℂ)^m x)*phaseUnit (∑x∈S,(m x:ℝ)*phaseFactor x t))=
      ((Real.exp (L (phaseUnit t)).re*(∏x∈S,(a x)^m x):ℝ):ℂ)*phaseUnit (ψ t):=by
      unfold ψ
      rw [phaseUnit_add]
      push_cast
      ring
    rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phaseUnit_re,hcos,mul_zero]
  refine ⟨S,m,hOrder,hOutside,(fun z hz=>(hS z hz).2),?_⟩
  have H:=actual_disk_phase_count f ψ W hψ.continuousOn hgain hzero
  simpa only [W,Nat.cast_sum,Nat.cast_mul] using H

end R552
