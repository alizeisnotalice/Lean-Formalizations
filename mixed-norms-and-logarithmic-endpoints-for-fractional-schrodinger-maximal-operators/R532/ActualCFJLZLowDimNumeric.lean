module
public import R532.ActualCFJLZLowDimGlobal

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem lowdim_numeric_finish {K H lam M Mg P C D u d step δ:ℝ}
    (hK:0<K)(hH:0<H)(hl:0≤lam)(hM:0≤M)(hMg:0≤Mg)(hP:0<P)(hC:0≤C)
    (hMass:M/P≤Mg)
    (h:(K^(-u/2)*lam)^2*(Mg*H^(-(d+step)))^(2/3:ℝ)≤
      C*(K/Real.sqrt H)^D*H^(-2*(d/3)+δ)):
    lam^2*M^(2/3:ℝ)≤C*P^(2/3:ℝ)*K^(D+u)*H^(-D/2+2*step/3+δ):=by
  have hPow: (M/P)^(2/3:ℝ)≤Mg^(2/3:ℝ):=Real.rpow_le_rpow (div_nonneg hM hP.le) hMass (by norm_num)
  have hLeft:(K^(-u/2)*lam)^2*((M/P)*H^(-(d+step)))^(2/3:ℝ)≤
    (K^(-u/2)*lam)^2*(Mg*H^(-(d+step)))^(2/3:ℝ):=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (div_nonneg hM hP.le) (Real.rpow_nonneg hH.le _))
        (mul_le_mul_of_nonneg_right hMass (Real.rpow_nonneg hH.le _)) (by norm_num)) (sq_nonneg _)
  have hBoth:=hLeft.trans h
  rw [mul_pow,←Real.rpow_mul_natCast hK.le,show (-u/2)*((2:ℕ):ℝ)= -u by push_cast;ring,
    Real.mul_rpow (div_nonneg hM hP.le) (Real.rpow_nonneg hH.le _),Real.div_rpow hM hP.le,
    ←Real.rpow_mul hH.le,Real.div_rpow hK.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ←Real.rpow_mul hH.le] at hBoth
  let F:=K^u*P^(2/3:ℝ)*H^((d+step)*(2/3))
  have hF:0≤F:=by unfold F;positivity
  have H':=mul_le_mul_of_nonneg_left hBoth hF
  have hCancel1:K^u*K^(-u)=1:=by rw [←Real.rpow_add hK,add_neg_cancel,Real.rpow_zero]
  have hCancel2:H^((d+step)*(2/3))*H^(-(d+step)*(2/3))=1:=by
    rw [←Real.rpow_add hH,show (d+step)*(2/3)+ -(d+step)*(2/3)=0 by ring,Real.rpow_zero]
  have hP0:0<P^(2/3:ℝ):=Real.rpow_pos_of_pos hP _
  have hLeftEq:F*(K^(-u)*lam^2*(M^(2/3:ℝ)/P^(2/3:ℝ)*H^(-(d+step)*(2/3))))=lam^2*M^(2/3:ℝ):=by
    unfold F
    calc
      _=(K^u*K^(-u))*(H^((d+step)*(2/3))*H^(-(d+step)*(2/3)))*(P^(2/3:ℝ)/P^(2/3:ℝ))*lam^2*M^(2/3:ℝ):=by ring
      _=_:=by rw [hCancel1,hCancel2,div_self hP0.ne'];ring
  rw [hLeftEq] at H'
  apply H'.trans_eq
  unfold F
  simp only [div_eq_mul_inv]
  rw [←Real.rpow_neg hH.le (1*2⁻¹*D)]
  calc
    _=C*P^(2/3:ℝ)*(K^u*K^D)*(H^((d+step)*(2/3))*H^(-(1/2*D))*H^(-2*(d/3)+δ)):=by ring
    _=_:=by rw [←Real.rpow_add hK,←Real.rpow_add hH,←Real.rpow_add hH];congr 2 <;> ring

theorem lowdim_numeric_finish_d0 {K H lam M Mg P C D step:ℝ}
    (hK:0<K)(hH:0<H)(hl:0≤lam)(hM:0≤M)(hMg:0≤Mg)(hP:0<P)(hC:0≤C)(hMass:M/P≤Mg)
    (h:lam^2*(Mg*H^(-step))^(2/3:ℝ)≤C*(K/Real.sqrt H)^D):
    lam^2*M^(2/3:ℝ)≤C*P^(2/3:ℝ)*K^D*H^(-D/2+2*step/3):=by
  have H:=lowdim_numeric_finish (u:=0) (d:=0) (δ:=0) hK hH hl hM hMg hP hC hMass (by simpa using h)
  simpa using H

theorem lowdim_numeric_eventual (b L D₀ c₀ C r u:ℝ)(hb:0<b)(hL:0<L)(hD₀:0<D₀)(hC:0≤C)
    (hGap:u+2*c₀<b*D₀/3):
    ∀ᶠK:ℝ in atTop,∀H D:ℝ,0<H→K^b/L≤H→
      C*(Real.log (2*K))^r*K^(D+u)*H^(-D₀/3)<K^(D-2*c₀):=by
  let C':ℝ:=C*L^(D₀/3)
  have hSmall:=eventual_log_power_lt_rpow (C'*(2:ℝ)^ (|r|)+1) r (b*D₀/3-u-2*c₀) (by linarith)
  filter_upwards [hSmall,eventually_ge_atTop (Real.exp 1)] with K hSmall hK H D hH hHK
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hLK:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  have hLk:0<Real.log K:=by linarith
  have hLog:Real.log (2*K)≤2*Real.log K:=by
    rw [Real.log_mul (show (2:ℝ)≠0 by norm_num) hK0.ne']
    have H:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at H
    linarith
  have hLog0:0<Real.log (2*K):=Real.log_pos (by nlinarith only [show 1≤K from (Real.one_le_exp (by norm_num :0≤(1:ℝ))).trans hK])
  have hLogPow:(Real.log (2*K))^r≤(2:ℝ)^ (|r|)*(Real.log K)^r:=by
    by_cases hr:0≤r
    · have H:=Real.rpow_le_rpow hLog0.le hLog hr
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hLk.le] at H
      simpa [abs_of_nonneg hr] using H
    · have H:Real.log K≤Real.log (2*K):=Real.log_le_log hK0 (by linarith)
      have h1:=Real.rpow_le_rpow_of_nonpos hLk H (le_of_not_ge hr)
      exact h1.trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num) (abs_nonneg r)) (Real.rpow_nonneg hLk.le r)))
  have hHp:H^(-D₀/3)≤(K^b/L)^(-D₀/3):=Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hK0 _) hL) hHK (by linarith)
  have he:(K^b/L)^(-D₀/3)=L^(D₀/3)*K^(-b*D₀/3):=by
    rw [Real.div_rpow (Real.rpow_nonneg hK0.le _) hL.le,←Real.rpow_mul hK0.le,div_eq_mul_inv,←Real.rpow_neg hL.le]
    rw [show b*(-D₀/3)= -b*D₀/3 by ring,show -(-D₀/3)=D₀/3 by ring]
    ring
  rw [he] at hHp
  calc
    _≤(C'*(2:ℝ)^ (|r|))*(Real.log K)^r*K^(D+u-b*D₀/3):=by
      unfold C'
      rw [Real.rpow_sub hK0]
      have H:=mul_le_mul (mul_le_mul_of_nonneg_left hLogPow hC) hHp (Real.rpow_nonneg hH.le _) (by positivity :0≤C*((2:ℝ)^ (|r|)*(Real.log K)^r))
      have HH:=mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hK0.le (D+u))
      rw [show -b*D₀/3= -(b*D₀/3) by ring,Real.rpow_neg hK0.le (b*D₀/3)] at HH
      convert HH using 1 <;> ring
    _<(K^(b*D₀/3-u-2*c₀))*K^(D+u-b*D₀/3):=by
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hK0 _)
      have H:0≤(Real.log K)^r:=Real.rpow_nonneg hLk.le _
      exact (mul_le_mul_of_nonneg_right (by linarith) H).trans_lt hSmall
    _=_:=by rw [←Real.rpow_add hK0];congr 1;ring

end R532.CFJLZSelection
