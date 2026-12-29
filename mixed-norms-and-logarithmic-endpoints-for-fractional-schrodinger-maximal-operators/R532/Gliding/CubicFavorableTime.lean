module
public import R532.Gliding.CubicHarmonicSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def cubicDelayConstant (α:ℝ):ℝ:=1/α+Real.pi

theorem cubicPhase_round (z:ℝ):∃Δ:ℝ, |Δ|≤Real.pi ∧ ∃k:ℤ,z+Δ=2*Real.pi*k:=by
  let k:ℤ:=⌊z/(2*Real.pi)+1/2⌋
  let Δ:=2*Real.pi*(k:ℝ)-z
  have hp:0<2*Real.pi:=by positivity
  have h₁:(k:ℝ)≤z/(2*Real.pi)+1/2:=Int.floor_le _
  have h₂:z/(2*Real.pi)+1/2<(k:ℝ)+1:=Int.lt_floor_add_one _
  have H₁:=mul_le_mul_of_nonneg_left h₁ hp.le
  have H₂:=mul_lt_mul_of_pos_left h₂ hp
  have hEq:2*Real.pi*(z/(2*Real.pi)+1/2)=z+Real.pi:=by field_simp <;> ring
  rw [hEq] at H₁ H₂
  refine ⟨Δ,abs_le.mpr ?_,k,?_⟩
  · unfold Δ;exact ⟨by linarith only [H₂],by linarith only [H₁]⟩
  · unfold Δ;ring

theorem cubicFavorableTime {α a N X σ x:ℝ}(hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N)
    (hx:|x-X|≤cubicPacketR α a N/2):
    ∃t:ℝ,
      |t-σ|≤cubicDelayConstant α*a/cubicPacketLambda α a N ∧
      |cubicLinear α N (cubicPacketH α a N) X σ t x|≤α*Real.pi/cubicPacketLambda α a N∧
      |cubicQuadratic α N (cubicPacketLambda α a N) σ t|≤cubicDelayConstant α ∧
      Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)=1:=by
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  let d:=x-X
  obtain ⟨hlam₀,hh,hr,hv,hhN,hR,hCube,_,hvH,hrv⟩:=cubicPacketScales hα ha hN
  have hPow:0<N^α:=by positivity
  have hvl:0<v:=hv
  have hhl:0<h:=hh
  have hll:0<lam:=hlam₀
  have hNv:N^α/v=N/α:=by
    unfold v cubicPacketV
    have H:N^(α-1)*N=N^α:=by
      conv_lhs=>rhs;rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN,show α-1+1=α by ring]
    rw [← H]
    field_simp [hα.ne',(Real.rpow_pos_of_pos hN (α-1)).ne'] <;> ring
  obtain ⟨Δ,hΔ,k,hPhase⟩:=cubicPhase_round ((1-1/α)*N*d)
  let t:=σ-d/v+Δ/N^α
  have hT:t-σ= -d/v+Δ/N^α:=by unfold t;ring
  have hD:|d/v|≤a/(2*α*lam):=by
    rw [abs_div,abs_of_pos hv]
    calc
      _≤(r/2)/v:=div_le_div_of_nonneg_right hx hv.le
      _=(r/v)/2:=by ring
      _=_:=by rw [hrv];ring
  have hInv:(N^α)⁻¹=a/lam^3:=by
    have H:lam^3=a*N^α:=hCube
    rw [H];field_simp
  have hD':|Δ/N^α|≤Real.pi*a/lam^3:=by
    rw [abs_div,abs_of_pos hPow,div_eq_mul_inv,hInv]
    exact (mul_le_mul_of_nonneg_right hΔ (by positivity)).trans_eq (by ring)
  have hL:|t-σ|≤cubicDelayConstant α*a/lam:=by
    rw [hT,show -d/v=-(d/v) by ring]
    have H:=abs_add_le (-(d/v)) (Δ/N^α)
    rw [abs_neg] at H
    refine H.trans ((add_le_add hD hD').trans ?_)
    have hA:a/(2*α*lam)≤a/(α*lam):=by gcongr;linarith
    have hB:Real.pi*a/lam^3≤Real.pi*a/lam:=div_le_div_of_nonneg_left (by positivity) hlam₀ (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg lam)])
    unfold cubicDelayConstant
    exact (add_le_add hA hB).trans_eq (by ring)
  have hb:cubicLinear α N h X σ t x=α*Δ/lam:=by
    unfold cubicLinear
    rw [hT]
    change (d+v*(-d/v+Δ/N^α))/h=_
    calc
      _=(v/h)*(Δ/N^α):=by field_simp [hvl.ne',hhl.ne',hPow.ne'] <;> ring
      _=_:=by
        change v/h=α*N^α/lam at hvH
        rw [hvH];field_simp [hPow.ne',hll.ne'] <;> ring
  have hc:|cubicQuadratic α N lam σ t|≤cubicDelayConstant α:=by
    rw [cubicPacket_c_ratio hα ha hN,abs_mul,abs_of_pos hlam₀,abs_div,abs_of_pos ha]
    calc
      _≤(cubicDelayConstant α*a/lam)/a*lam:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL ha.le) hlam₀.le
      _=_:=by field_simp [ha.ne',hll.ne']
  have hCar:cubicCarrier α N X σ t x=2*Real.pi*k:=by
    unfold cubicCarrier
    rw [hT]
    change N*d+(-d/v+Δ/N^α)*N^α=_
    calc
      _=N*d-d*(N^α/v)+Δ:=by field_simp [hPow.ne',hv.ne'];ring
      _=(1-1/α)*N*d+Δ:=by rw [hNv];ring
      _=_:=hPhase
  refine ⟨t,hL,?_,hc,?_⟩
  · rw [hb,abs_div,abs_of_pos hlam₀,abs_mul,abs_of_pos hα]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hα.le) hlam₀.le
  · rw [hCar]
    convert Complex.exp_int_mul_two_pi_mul_I k using 1
    push_cast;ring

end
end R532
