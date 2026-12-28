module
public import R552.ActualDiskAuxiliaryE
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

/-- Complex algebra of the actual boundary equation, including the conjugate
division in the J equation; no sign of δ is required. -/
theorem actual_disk_DN_complex_algebra {M T K D R:ℂ}{a b P S δ:ℝ}
    (hM:M≠0)(hT:T≠0)(hTheta:T=1-M⁻¹)(hD:D=((b*δ*P:ℝ):ℂ))
    (hR:R=K*M-conj K*(M-1)+D)
    (hK:2*K.re=b*P-1-a*S):
    ∃g:ℂ,K-R/M=g-D ∧
      R/(M^2*T)-(1+(S:ℂ))=g+conj g/((‖T‖^2:ℝ):ℂ)-((b*(1+2*δ)*P:ℝ):ℂ)+(((a-1)*S:ℝ):ℂ):=by
  let g:ℂ:=(conj K+D)*T
  have hT' : T=(M-1)/M:=by rw[hTheta];field_simp[hM]
  have hnorm:T*conj T=((‖T‖^2:ℝ):ℂ):=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hnorm0:((‖T‖^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hT))
  have hg:conj g/((‖T‖^2:ℝ):ℂ)=(K+D)/T:=by
    unfold g
    rw[map_mul,map_add,Complex.conj_conj,hD,Complex.conj_ofReal,←hnorm]
    have hTc:conj T≠0:=by intro h;exact hT (by simpa using congrArg (starRingEnd ℂ) h)
    field_simp[hT,hTc]
  have hKT:K+conj K=((2*K.re:ℝ):ℂ):=by
    apply Complex.ext <;> simp[Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] <;> ring
  refine⟨g,?_,?_⟩
  · rw[hR]
    unfold g
    rw[hT']
    field_simp[hM]
    ring
  · rw[hg,hR]
    have H:R/(M^2*T)-(1+(S:ℂ))=g+(K+D)/T-(K+conj K+2*D+1+(S:ℂ)):=by
      rw[hR]
      unfold g
      rw[hT']
      have hMn:M-1≠0:=fun h=>hT (by rw[hT',h,zero_div])
      field_simp[hM,hMn]
      ring
    rw[←hR,H,hKT,hK,hD]
    push_cast
    ring

theorem actual_disk_DN_real_algebra {M T K D R:ℂ}{a b P S δ:ℝ}
    (hM:M≠0)(hT:T≠0)(hTheta:T=1-M⁻¹)(hD:D=((b*δ*P:ℝ):ℂ))
    (hR:R=K*M-conj K*(M-1)+D)(hK:2*K.re=b*P-1-a*S):
    (R/(M^2*T)-(1+(S:ℂ))).re-(1+(‖T‖^2)⁻¹)/2*(2*(K-R/M).re)=
      b*(δ*(‖T‖^2)⁻¹-(1+δ))*P+(a-1)*S:=by
  obtain ⟨g,hg,hJ⟩:=actual_disk_DN_complex_algebra hM hT hTheta hD hR hK
  rw[hJ,hg,hD]
  have he:(conj g/((‖T‖^2:ℝ):ℂ)).re=g.re/(‖T‖^2):=by rw[Complex.div_ofReal_re,Complex.conj_re]
  simp only[Complex.add_re,Complex.sub_re,Complex.ofReal_re,he]
  ring

/-- Actual boundary logarithmic derivative of E=F/(M sqrt I). -/
theorem actual_disk_E_log_derivative {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}{z:ℂ}
    (hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)(hz:‖z‖=1)
    (hM:AnalyticAt ℂ M z)(hn:M z≠0):
    z*deriv (diskAuxiliaryE α p r I M) z/diskAuxiliaryE α p r I M z=
      diskK α p r z-z*deriv M z/M z:=by
  have hF:=diskAnalyticPower_hasDerivAt α p r (z:=z)
    (fun t ht=>by rw[hz,mul_one];exact hα t ht)
    (by rw[hz,mul_one,abs_of_pos hr0];exact hr1)
  have HD:=((hF.div hM.differentiableAt.hasDerivAt hn).div_const (Real.sqrt I:ℂ)).deriv
  have HD':deriv (diskAuxiliaryE α p r I M) z=_:=HD
  rw[HD']
  unfold diskAuxiliaryE
  unfold diskK
  have hFn:=diskAnalyticPower_ne_zero α p r z
  have hS:((Real.sqrt I:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hI).ne'
  field_simp[hFn,hn,hS] <;> ring

/-- Genuine boundary J derivative using its exact zero-free analytic extension
and equality Θ=JW, including the derivative equality at the boundary. -/
theorem actual_disk_J_log_derivative {α:Multiset ℂ}{M J:ℂ→ℂ}
    (hα:∀t∈α,‖t‖<1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hJ:AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hDen:∀z:ℂ,‖z‖≤1→M z≠0)
    (hJn:∀z:ℂ,‖z‖≤1→J z≠0)
    (hEq:∀z:ℂ,‖z‖≤1→diskThetaExtended M z=J z*diskBlaschke α z)
    {z:ℂ}(hz:‖z‖=1):
    z*deriv J z/J z=(z*deriv M z)/(M z^2*diskThetaExtended M z)-(1+(diskPoissonSum α z:ℂ)):=by
  have hZ:z∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hz]
  have hT:AnalyticOnNhd ℂ (diskThetaExtended M) (Metric.closedBall 0 1):=fun w hw=>
    analyticAt_const.sub ((hM w hw).inv (hDen w (by simpa[Metric.mem_closedBall,dist_zero_right] using hw)))
  have hW:=diskBlaschke_analytic hα
  have hD:=actual_closed_disk_deriv_eq_of_eqOn hT (fun w hw=>(hJ w hw).mul (hW w hw)) hEq z hz
  have hMn:=hDen z hz.le
  have hT' :=((hasDerivAt_const z (1:ℂ)).sub ((hM z hZ).differentiableAt.hasDerivAt.inv hMn)).deriv
  have hT'':deriv (diskThetaExtended M) z=deriv M z/(M z)^2:=by
    change deriv ((fun _ :ℂ=>1)-M⁻¹) z=_
    rw[hT']
    ring
  have hWn:diskBlaschke α z≠0:=by rw[←norm_ne_zero_iff,diskBlaschke_norm_one hα hz];norm_num
  have hJn':J z≠0:=hJn z hz.le
  have hThetaN:diskThetaExtended M z≠0:=by rw[hEq z hz.le];exact mul_ne_zero hJn' hWn
  have hJ':HasDerivAt J (deriv J z) z:=(hJ z hZ).differentiableAt.hasDerivAt
  have hW':=diskBlaschke_hasDerivAt hα hz
  have hVal:=hJ'.mul hW'
  rw[hT'',hVal.deriv] at hD
  have hn:z≠0:=by intro h;simp[h] at hz
  rw[hEq z hz.le]
  apply (eq_sub_iff_add_eq).mpr
  calc
    _= z*(deriv J z*diskBlaschke α z+J z*((1+(diskPoissonSum α z:ℂ))/z*diskBlaschke α z))/(J z*diskBlaschke α z):=by
      field_simp[hn,hWn,hJn'] <;> ring
    _=_:=by rw[←hD];field_simp[hMn,hWn,hJn'] <;> ring

theorem actual_disk_DN_equation {α:Multiset ℂ}{p r I:ℝ}{M J:ℂ→ℂ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hJ:AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hDen:∀z:ℂ,‖z‖≤1→M z≠0)
    (hJn:∀z:ℂ,‖z‖≤1→J z≠0)
    (hEq:∀z:ℂ,‖z‖≤1→diskThetaExtended M z=J z*diskBlaschke α z)
    (hNorm:∀z:ℂ,‖z‖=1→‖J z‖=‖diskThetaExtended M z‖)
    {δ:ℝ}
    (hRM:∀z:ℂ,‖z‖=1→z*deriv M z=diskK α p r z*M z-conj (diskK α p r z)*(M z-1)+
      ((1+(α.card:ℝ)*p/2:ℝ):ℂ)*(δ:ℂ)*(poissonKernel 0 (r:ℂ) z:ℂ)):
    diskDNEquation J (fun z=>(z*deriv J z/J z).re)
      (fun z=>2*(z*deriv (diskAuxiliaryE α p r I M) z/diskAuxiliaryE α p r I M z).re)
       (poissonKernel 0 (r:ℂ)) (diskPoissonSum α) (p/2) (1+(α.card:ℝ)*p/2) δ:=by
  intro z hz
  have hZ:z∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hz]
  have hT:diskThetaExtended M z≠0:=by
    rw[hEq z hz.le]
    exact mul_ne_zero (hJn z hz.le) (by rw[←norm_ne_zero_iff,diskBlaschke_norm_one hα hz];norm_num)
  dsimp only
  rw[actual_disk_E_log_derivative (p:=p) hI hα hr0 hr1 hz (hM z hZ) (hDen z hz.le),
    actual_disk_J_log_derivative hα hM hJ hDen hJn hEq hz,hNorm z hz]
  apply actual_disk_DN_real_algebra (hDen z hz.le) hT rfl rfl _ (diskK_re_poisson hα hr0 hr1 hz)
  simpa only[Complex.ofReal_mul,mul_assoc] using hRM z hz
end R552
