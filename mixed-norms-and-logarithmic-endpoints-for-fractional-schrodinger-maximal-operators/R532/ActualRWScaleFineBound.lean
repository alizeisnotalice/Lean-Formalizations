module
public import R532.ActualRWScaleConstants

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwScale_fine_high_bound {A δ M L C S K Pold Pnew:ℝ}
    (hA:0≤A)(hδ:0<δ)(hM:0<M)(hL:1≤L)(hS:0≤S)(hK:K≤L)
    (hP:0≤Pnew)
    (hMass:1/(δ*M)≤C^2*δ*Pold)
    (k:ℕ)(hPts:Pold≤L^k*Pnew):
    A*K*S/(δ*(M/L^k))≤A*C^2*S*L^(2*k+1)*δ*Pnew:=by
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hLpow:0<L^k:=pow_pos hL0 _
  have hF:0≤A*S:=by positivity
  have hM' :1/(δ*M)≤C^2*δ*(L^k*Pnew):=hMass.trans
    (mul_le_mul_of_nonneg_left hPts (by positivity))
  calc
    _=A*S*K*(L^k*(1/(δ*M))):=by field_simp [hδ.ne',hM.ne',hLpow.ne'] <;> ring
    _≤A*S*L*(L^k*(1/(δ*M))):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hF) (by positivity)
    _≤A*S*L*(L^k*(C^2*δ*(L^k*Pnew))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM' hLpow.le) (by positivity)
    _=_:=by rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add];ring

theorem rwScale_relation_mass {Pold Pnew Rold Rnew M:ℕ}{L:ℕ}(hL:0<L)(k:ℕ)
    (hCard:Rold=Pold*M)(hP:Pnew≤Pold)(hLoss:Rold≤L^k*Rnew):
    (Pnew:ℝ)*((M:ℝ)/(L:ℝ)^k)≤Rnew:=by
  have hP':(Pnew:ℝ)≤Pold:=by exact_mod_cast hP
  have hLoss':(Rold:ℝ)≤(L:ℝ)^k*Rnew:=by exact_mod_cast hLoss
  have hCard':(Rold:ℝ)=(Pold:ℝ)*M:=by exact_mod_cast hCard
  have hL':0<(L:ℝ)^k:=by positivity
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hL').2
  calc
    _≤(Pold:ℝ)*M:=mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg _)
    _≤_:=by rw [←hCard'];exact hLoss'.trans_eq (mul_comm _ _)

end
end R532
