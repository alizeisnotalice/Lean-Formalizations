module
public import R532.ActualWWGlobalCoarseBuild

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Literally the WW incidence quantity (discrete area normalization).
This is definitionally equal to wwIncidenceQuantity in the final shared
project; minimal imports keep this independent check light. -/
def wwGlobalQuantity (d t Γ M N:ℝ):ℝ:=Real.sqrt (M^3*d^t/Γ)*N

theorem wwGlobalQuantity_nonneg {d t Γ M N:ℝ}(hN:0≤N):0≤wwGlobalQuantity d t Γ M N:=
  mul_nonneg (Real.sqrt_nonneg _) hN

theorem wwGlobalQuantity_sq {d t Γ M N:ℝ}(hd:0<d)(hΓ:0<Γ)(hM:0≤M):
    (wwGlobalQuantity d t Γ M N)^2=M^3*d^t/Γ*N^2:=by
  unfold wwGlobalQuantity
  rw [mul_pow,Real.sq_sqrt (by positivity)]

/-- A generic dimensionally exact change of scale; all the row and
line counts and both gamma constants are retained. -/
theorem wwGlobal_quantity_transfer {d D t Γ Γc M Mc N Nc L P G Z:ℝ}
    (hd:0<d)(hD:0<D)(hΓ:0<Γ)(hΓc:0<Γc)
    (hM:0≤M)(hMc:0≤Mc)(hN:0≤N)(hNc:0≤Nc)
    (hL:0≤L)(hP:0≤P)(hG:0≤G)(hZ:0≤Z)
    (hMR:M≤L*Mc)(hNR:N≤P*Nc)(hGR:Γc≤G*Γ)
    (hScale:L^3*P^2*G*(d/D)^t≤Z^2):
    wwGlobalQuantity d t Γ M N≤Z*wwGlobalQuantity D t Γc Mc Nc:=by
  have hM3:M^3≤(L*Mc)^3:=pow_le_pow_left₀ hM hMR 3
  have hN2:N^2≤(P*Nc)^2:=pow_le_pow_left₀ hN hNR 2
  have hPow:d^t=D^t*(d/D)^t:=by
    rw [Real.div_rpow hd.le hD.le]
    field_simp [(Real.rpow_pos_of_pos hD t).ne']
  have hGdiv:1/Γ≤G/Γc:=by
    apply (div_le_div_iff₀ hΓ hΓc).mpr
    simpa [mul_comm] using hGR
  have hA:M^3*d^t/Γ*N^2≤(L*Mc)^3*d^t*(G/Γc)*(P*Nc)^2:=by
    calc
      _=M^3*d^t*(1/Γ)*N^2:=by ring
      _≤_:=mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hd.le _)) hGdiv (by positivity) (by positivity))
        hN2 (by positivity) (by positivity)
  have hB:(L*Mc)^3*d^t*(G/Γc)*(P*Nc)^2=
      (L^3*P^2*G*(d/D)^t)*(Mc^3*D^t/Γc*Nc^2):=by rw [hPow];ring
  have hC:(wwGlobalQuantity d t Γ M N)^2≤(Z*wwGlobalQuantity D t Γc Mc Nc)^2:=by
    rw [wwGlobalQuantity_sq hd hΓ hM,mul_pow,wwGlobalQuantity_sq hD hΓc hMc]
    exact hA.trans (hB.le.trans (mul_le_mul_of_nonneg_right hScale (by positivity)))
  exact le_of_sq_le_sq hC (mul_nonneg hZ (wwGlobalQuantity_nonneg hNc))

/-- Case B scalar bookkeeping, with the physical area gain factored out. -/
theorem wwGlobal_caseB_quantity {d D t s Γ Γc M Mc N Nc L P G A:ℝ}
    (hd:0<d)(hD:0<D)(hΓ:0<Γ)(hΓc:0<Γc)
    (hM:0≤M)(hMc:0≤Mc)(hN:0≤N)(hNc:0≤Nc)
    (hL:0≤L)(hP:0≤P)(hG:0≤G)(hA:0≤A)
    (hMR:M≤(L*(d/D)^(-s))*Mc)(hNR:N≤(P*(d/D)^(-t))*Nc)
    (hGR:Γc≤G*Γ)(hBudget:L^3*P^2*G≤A^2):
    wwGlobalQuantity d t Γ M N≤(A*(d/D)^(-(t+3*s)/2))*wwGlobalQuantity D t Γc Mc Nc:=by
  let x:=d/D
  have hx:0<x:=div_pos hd hD
  apply wwGlobal_quantity_transfer hd hD hΓ hΓc hM hMc hN hNc
    (mul_nonneg hL (Real.rpow_nonneg hx.le _)) (mul_nonneg hP (Real.rpow_nonneg hx.le _))
    hG (mul_nonneg hA (Real.rpow_nonneg hx.le _)) hMR hNR hGR
  change (L*x^(-s))^3*(P*x^(-t))^2*G*x^t≤(A*x^(-(t+3*s)/2))^2
  repeat rw [mul_pow]
  have hE:(x^(-s))^3*(x^(-t))^2*x^t=(x^(-(t+3*s)/2))^2:=by
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,
      ←Real.rpow_add hx,←Real.rpow_add hx]
    congr 1
    push_cast
    ring
  calc
    _=(L^3*P^2*G)*((x^(-s))^3*(x^(-t))^2*x^t):=by ring
    _≤A^2*((x^(-s))^3*(x^(-t))^2*x^t):=mul_le_mul_of_nonneg_right hBudget (by positivity)
    _=_:=by rw [hE]

/-- Case C (3.98), after the true hereditary coarse angular bound.
The parameter b is min(t,2-t), so t+b≤2. -/
theorem wwGlobal_caseC_quantity {d D t b Γ Γc M Mc N Nc L P G A density:ℝ}
    (hd:0<d)(hdD:d≤D)(hΓ:0<Γ)(hΓc:0<Γc)(hDensity:0<density)
    (htb:t+b≤2)
    (hM:0≤M)(hMc:0≤Mc)(hN:0≤N)(hNc:0≤Nc)
    (hL:0≤L)(hP:0≤P)(hG:0≤G)(hA:0≤A)
    (hMR:M≤(L*density*(d/D)^(-1:ℝ))*Mc)(hNR:N≤(P*(d/D)^(-t))*Nc)
    (hGR:Γc≤(G/density*(d/D)^(1-b))*Γ)(hBudget:L^3*P^2*G≤A^2):
    wwGlobalQuantity d t Γ M N≤(A*density*(d/D)^(-2:ℝ))*wwGlobalQuantity D t Γc Mc Nc:=by
  have hD:0<D:=hd.trans_le hdD
  let x:=d/D
  have hx:0<x:=div_pos hd hD
  have hx1:x≤1:=(div_le_one hD).mpr hdD
  apply wwGlobal_quantity_transfer hd hD hΓ hΓc hM hMc hN hNc
    (mul_nonneg (mul_nonneg hL hDensity.le) (Real.rpow_nonneg hx.le _)) (mul_nonneg hP (Real.rpow_nonneg hx.le _))
    (mul_nonneg (div_nonneg hG hDensity.le) (Real.rpow_nonneg hx.le _))
    (mul_nonneg (mul_nonneg hA hDensity.le) (Real.rpow_nonneg hx.le _)) hMR hNR hGR
  change (L*density*x^(-1:ℝ))^3*(P*x^(-t))^2*(G/density*x^(1-b))*x^t≤(A*density*x^(-2:ℝ))^2
  repeat rw [mul_pow]
  have hE:(x^(-1:ℝ))^3*(x^(-t))^2*x^(1-b)*x^t≤(x^(-2:ℝ))^2:=by
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,
      ←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_ge hx hx1
    push_cast
    linarith
  calc
    _=(L^3*P^2*G)*density^2*((x^(-1:ℝ))^3*(x^(-t))^2*x^(1-b)*x^t):=by field_simp [hDensity.ne'] <;> ring
    _≤A^2*density^2*((x^(-2:ℝ))^2):=mul_le_mul (mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)) hE (by positivity) (by positivity)
    _=_:=by ring

/-- Exact gain comparison in each branch after genuine induction at
the narrower scale, with the physical dense-parent lower bound. -/
theorem wwGlobal_transport_finisher {Qfine Qcoarse Ufine Ucoarse Z H c D d e Loss:ℝ}
    (hQc:0≤Qcoarse)(hZ:0<Z)(hH:0<H)(hc:0≤c)(hD:0<D)(hd:0<d)(hLoss:0≤Loss)
    (hQ:Qfine≤Z*Qcoarse)(hInd:c*D^e*Qcoarse≤Ucoarse)(hDense:H*Ucoarse≤Ufine)
    (hGain:Loss*d^e*Z≤D^e*H):
    c*Loss*d^e*Qfine≤Ufine:=by
  have hL:0≤Loss*d^e:=mul_nonneg hLoss (Real.rpow_nonneg hd.le e)
  calc
    _≤c*(Loss*d^e)*(Z*Qcoarse):=by rw [mul_assoc c Loss];exact mul_le_mul_of_nonneg_left hQ (mul_nonneg hc hL)
    _=c*(Loss*d^e*Z)*Qcoarse:=by ring
    _≤c*(D^e*H)*Qcoarse:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGain hc) hQc
    _=H*(c*D^e*Qcoarse):=by ring
    _≤H*Ucoarse:=mul_le_mul_of_nonneg_left hInd hH.le
    _≤Ufine:=hDense

end
end R532.OS29
