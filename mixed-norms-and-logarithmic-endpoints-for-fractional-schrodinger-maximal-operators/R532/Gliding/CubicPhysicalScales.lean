module
public import R532.Gliding.CubicDerivative

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem cubicPacketLambda_pos {α a N:ℝ}(ha:0<a)(hN:0<N):0<cubicPacketLambda α a N:=by unfold cubicPacketLambda;positivity

theorem cubicPacketScales {α a N:ℝ}(hα:0<α)(ha:0<a)(hN:0<N):
    let lam:=cubicPacketLambda α a N
    let h:=cubicPacketH α a N
    let r:=cubicPacketR α a N
    let v:=cubicPacketV α N
    0<lam ∧ 0<h ∧ 0<r ∧ 0<v ∧ h*N=lam ∧ h*lam=r ∧ lam^3=a*N^α ∧
    h*v=α*lam*N^(α-1)/N ∧ v/h=α*N^α/lam ∧ r/v=a/(α*lam) :=by
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  have hlam:0<lam:=cubicPacketLambda_pos ha hN
  have hh:0<h:=div_pos hlam hN
  have hr:0<r:=by unfold r cubicPacketR;positivity
  have hv:0<v:=by unfold v cubicPacketV;positivity
  have hc:lam^3=a*N^α:=by
    unfold lam cubicPacketLambda
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have hPow:N^(α-1)*N=N^α:=by
    conv_lhs=>rhs;rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show α-1+1=α by ring]
  refine ⟨hlam,hh,hr,hv,?_,?_,hc,?_,?_,?_⟩
  · unfold cubicPacketH;field_simp
  · unfold cubicPacketH cubicPacketR;ring
  · unfold cubicPacketH cubicPacketV;ring
  · unfold cubicPacketV cubicPacketH
    rw [← hPow];field_simp
  · unfold cubicPacketR cubicPacketV
    change lam^2/N/(α*N^(α-1))=a/(α*lam)
    have hnPow:0<N^(α-1):=by positivity
    field_simp [hN.ne',hα.ne',hlam.ne',hnPow.ne']
    rw [hc,← hPow]
    ring

theorem cubicPacket_sqrt_scale {α a N:ℝ}(ha:0<a)(hN:0<N):
    N^(α/6)/Real.sqrt (cubicPacketLambda α a N)=a^(-1/6:ℝ):=by
  unfold cubicPacketLambda
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/3:ℝ)*(1/2)=1/6 by norm_num,
    Real.mul_rpow ha.le (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le,show α*(1/6)=α/6 by ring,
    show (-1/6:ℝ)=-(1/6) by ring,Real.rpow_neg ha.le]
  field_simp [(Real.rpow_pos_of_pos ha (1/6)).ne',(Real.rpow_pos_of_pos hN (α/6)).ne']

theorem cubicPacket_b_ratio {α a N X σ t x:ℝ}(hα:0<α)(ha:0<a)(hN:0<N):
    let lam:=cubicPacketLambda α a N
    let h:=cubicPacketH α a N
    let r:=cubicPacketR α a N
    let v:=cubicPacketV α N
    |cubicLinear α N h X σ t x| /lam=|x+v*t-(X+v*σ)| /r:=by
  obtain ⟨hlam,hh,hr,hv,_,hR,_,_,_,_⟩:=cubicPacketScales hα ha hN
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  change |cubicLinear α N h X σ t x|/lam=|x+v*t-(X+v*σ)|/r
  unfold cubicLinear
  rw [abs_div,abs_of_pos hh]
  change |x-X+v*(t-σ)| /h/lam=|x+v*t-(X+v*σ)| /r
  rw [show x-X+v*(t-σ)=x+v*t-(X+v*σ) by ring,div_div,hR]

theorem cubicPacket_c_ratio {α a N σ t:ℝ}(hα:0<α)(ha:0<a)(hN:0<N):
    cubicQuadratic α N (cubicPacketLambda α a N) σ t=(t-σ)/a*cubicPacketLambda α a N:=by
  obtain ⟨hlam,_,_,_,_,_,hc,_,_,_⟩:=cubicPacketScales hα ha hN
  let lam:=cubicPacketLambda α a N
  unfold cubicQuadratic
  change (t-σ)*N^α/lam^2=(t-σ)/a*lam
  have hC:lam^3=a*N^α:=hc
  have H: (t-σ)*N^α*a=(t-σ)*lam^3:=by rw [hC];ring
  calc
    _=(t-σ)*(a*N^α)/(a*lam^2):=by field_simp [ha.ne',hlam.ne'] <;> ring
    _=(t-σ)*lam^3/(a*lam^2):=by rw [hC]
    _=_:=by field_simp [ha.ne',hlam.ne'] <;> ring

theorem cubicPacket_c_negative {α a N σ t:ℝ}(hα:0<α)(ha:0<a)(hN:0<N)(hσ:a≤σ)(hσ':σ≤2*a)
    (ht:-2*a≤t)(ht':t≤0):
    let lam:=cubicPacketLambda α a N
    lam≤|cubicQuadratic α N lam σ t| ∧ |cubicQuadratic α N lam σ t|≤4*lam:=by
  let lam:=cubicPacketLambda α a N
  have hlam:0<lam:=cubicPacketLambda_pos ha hN
  change lam≤|cubicQuadratic α N lam σ t| ∧ |cubicQuadratic α N lam σ t|≤4*lam
  rw [cubicPacket_c_ratio hα ha hN,abs_mul,abs_div,abs_of_pos ha,abs_of_pos hlam,abs_of_nonpos (by linarith)]
  have H₁:1≤ -(t-σ)/a:=(one_le_div ha).mpr (by linarith)
  have H₂:-(t-σ)/a≤4:=(div_le_iff₀ ha).mpr (by linarith)
  exact ⟨le_mul_of_one_le_left hlam.le H₁,mul_le_mul_of_nonneg_right H₂ hlam.le⟩

end
end R532
