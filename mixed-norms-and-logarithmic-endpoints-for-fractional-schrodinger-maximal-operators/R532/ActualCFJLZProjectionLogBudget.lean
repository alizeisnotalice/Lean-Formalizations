module
public import R532.ActualCFJLZProjectionSupport

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projection_double_log_bound {K Cn Cl p L:ℝ}(hK:Real.exp 1≤K)
    (hCn:0<Cn)(hCl:0<Cl)(hp:0≤p)(hL:0<L)(N:ℕ)
    (hN:(N:ℝ)+2≤Cn*Real.log K)(hLoss:L≤Cl*(Real.log K)^p):
    2*(2*(N+2:ℝ)*L)≤(4*Cn*Cl)*(Real.log K)^(p+1):=by
  have hLog:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  calc
    _ ≤ 2*(2*(Cn*Real.log K)*(Cl*(Real.log K)^p)):=by gcongr
    _=4*Cn*Cl*((Real.log K)^p*(Real.log K)^(1:ℝ)):=by rw [Real.rpow_one];ring
    _=_:=by rw [←Real.rpow_add (by linarith:0<Real.log K)]

theorem projection_incidence_log_bound {K Cn Cl p L F:ℝ}(hK:Real.exp 1≤K)
    (hCn:0<Cn)(hCl:0<Cl)(hp:0≤p)(hL:0<L)(hF:1≤F)(N m:ℕ)
    (hN:(N:ℝ)+2≤Cn*Real.log K)(hLoss:L≤Cl*(Real.log K)^p):
    let D₂:=2*(N+2:ℝ)*L
    (2*D₂)^(3/2:ℝ)*(2*D₂*2*(F*(((2*(m:ℝ)+1)^2*5)*2))) ≤ 
      ((4*Cn*Cl)^(5/2:ℝ)*(2*(F*(((2*(m:ℝ)+1)^2*5)*2))))*(Real.log K)^((p+1)*(5/2:ℝ)):=by
  dsimp
  let B:=2*(2*(N+2:ℝ)*L)
  let A:=4*Cn*Cl
  let C:=2*(F*(((2*(m:ℝ)+1)^2*5)*2))
  have hB:0<B:=by unfold B;positivity
  have hA:0<A:=by unfold A;positivity
  have hC:0≤C:=by unfold C;positivity
  have hLog:0<Real.log K:=by
    have H:=Real.log_le_log (Real.exp_pos _) hK
    rw [Real.log_exp] at H
    linarith
  have H:=projection_double_log_bound hK hCn hCl hp hL N hN hLoss
  change B≤A*(Real.log K)^(p+1) at H
  change B^(3/2:ℝ)*(B*2*(F*(((2*(m:ℝ)+1)^2*5)*2)))≤ A^(5/2:ℝ)*C*(Real.log K)^((p+1)*(5/2:ℝ))
  calc
    _=C*(B^(3/2:ℝ)*B^(1:ℝ)):=by unfold C;rw [Real.rpow_one];ring
    _=C*B^(5/2:ℝ):=by rw [←Real.rpow_add hB];norm_num
    _≤C*(A*(Real.log K)^(p+1))^(5/2:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le H (by norm_num)) hC
    _=_:=by rw [Real.mul_rpow hA.le (Real.rpow_nonneg hLog.le _),←Real.rpow_mul hLog.le];ring

end R532.CFJLZSelection
