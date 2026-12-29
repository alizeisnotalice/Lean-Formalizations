module
public import R532.ActualWWAnisotropicPackets

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Discrete version of the true WW main incidence expression
(area divided by the physical cell area). -/
def wwIncidenceQuantity (d t Γ M N:ℝ):ℝ:=Real.sqrt (M^3*d^t/Γ)*N

theorem wwIncidenceQuantity_nonneg {d t Γ M N:ℝ}(hN:0 ≤ N):
    0 ≤ wwIncidenceQuantity d t Γ M N:=mul_nonneg (Real.sqrt_nonneg _) hN

theorem ww_actual_packet_quantity {D h t β Γ M N μ k Q L:ℝ}
    (hD:0 < D)(hD1:D ≤ 1)(hh:0 < h)(ht:β ≤ t)(hΓ:0 < Γ)
    (hM:0 ≤ M)(hN:0 ≤ N)(hμ:0 < μ)(hk:0 ≤ k)(hQ:0 ≤ Q)(hL:1 ≤ L)
    (hRet:M ≤ 2*L*μ*k)(hRetN:N ≤ L*Q):
    wwIncidenceQuantity (D*h) t Γ M N ≤
      4*L^3*μ*wwIncidenceQuantity h t (2*Γ/(μ*D^β)) k Q:=by
  let G:=2*Γ/(μ*D^β)
  have hDP:0 < D^β:=Real.rpow_pos_of_pos hD _
  have hGP:0 < G:=by dsimp[G];positivity
  have hRtD:D^t ≤ D^β:=Real.rpow_le_rpow_of_exponent_ge hD hD1 ht
  have hdP:0 < D*h:=mul_pos hD hh
  have hL0:0 ≤ L:=by linarith
  have hS: M^3*(D*h)^t/Γ ≤
      (4*L^2*μ)^2*(k^3*h^t/G):=by
    have h₁:M^3 ≤ (2*L*μ*k)^3:=pow_le_pow_left₀ hM hRet _
    have h₂:(D*h)^t ≤ D^β*h^t:=by
      rw[Real.mul_rpow hD.le hh.le]
      exact mul_le_mul_of_nonneg_right hRtD (Real.rpow_nonneg hh.le _)
    calc
      _ ≤ (2*L*μ*k)^3*(D^β*h^t)/Γ:=div_le_div_of_nonneg_right
        (mul_le_mul h₁ h₂ (Real.rpow_nonneg hdP.le _) (by positivity)) hΓ.le
      _ = 16*L^3*μ^2*(k^3*h^t/G):=by dsimp[G];field_simp [hΓ.ne',hμ.ne',hDP.ne'] <;> ring
      _ ≤ _:=by
        have h₃:16*L^3*μ^2 ≤ (4*L^2*μ)^2:=by
          have H:=mul_le_mul_of_nonneg_left hL (show 0 ≤ 16*L^3*μ^2 by positivity)
          nlinarith only [H]
        exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  have hRoot:Real.sqrt (M^3*(D*h)^t/Γ) ≤ 4*L^2*μ*Real.sqrt (k^3*h^t/G):=by
    have H:=Real.sqrt_le_sqrt hS
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 4*L^2*μ)] at H
  dsimp[wwIncidenceQuantity]
  change Real.sqrt (M^3*(D*h)^t/Γ)*N ≤ 4*L^3*μ*(Real.sqrt (k^3*h^t/G)*Q)
  calc
    _ ≤ (4*L^2*μ*Real.sqrt (k^3*h^t/G))*(L*Q):=
      mul_le_mul hRoot hRetN hN (by positivity)
    _=_:=by ring

/-- Exact narrow-case induction step on one actual line-parameter
parent, with the recursion used only at the strictly smaller scale.
The remaining global proof must produce this smaller-scale premise;
it is not used as the final incidence theorem. -/
theorem ww_actual_anisotropic_recursive (n m:ℕ)(q:GridPoint){s A C t K β Γ ρ β₀ B e c:ℝ}{M:ℕ}
    (hM:0 < M)(hβ:0 ≤ β)(hβ1:β ≤ 1)(hβ₀:0 ≤ β₀)(hβ₀₁:β₀ ≤ 1)(hB:0 ≤ B)
    (hβt:β ≤ t)(hΓ:0 < Γ)(hc:0 ≤ c)
    (D:NiceConfig (n+m) s A C M)(hP:∀p∈D.P,coarseLabel m p=q)
    (hKT:wwPointKT (delta (n+m)) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta (n+m)) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta (n+m)) β₀ B (D.rows p))
    (hRec:∀μ k:ℕ,0 < μ → 0 < k → ∀D':NiceConfig m 0 1 (C+2) k,
      wwPointKT (delta m) t K D'.P →
      (∀p∈D'.P,wwRowKT (delta m) β (2*Γ/((μ:ℝ)*(delta n)^β)) (D'.rows p)) →
      (∀p∈D'.P,wwRowCoarse (max ρ (delta m)) (delta m) β₀ (4*B*((Nat.log 2 M:ℝ)+1)) (D'.rows p)) →
      c*(delta m)^e*wwIncidenceQuantity (delta m) t (2*Γ/((μ:ℝ)*(delta n)^β)) k D'.P.card ≤ (D'.U.card:ℝ)):
    c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M D.P.card ≤
      (4*((Nat.log 2 M:ℝ)+1)^3)*(D.U.card:ℝ):=by
  obtain ⟨μ,k,hμ,hk,D',hP',hM',hU',hKT',hRow',hCoarse'⟩:=
    ww_actual_anisotropic_packets n m q hM hβ hβ1 hβ₀ hβ₀₁ hB D hP hKT hRow hCoarse
  have hL:1 ≤ (Nat.log 2 M:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 M)]
  have hRet:(M:ℝ) ≤ 2*((Nat.log 2 M:ℝ)+1)*μ*k:=by exact_mod_cast hM'
  have hPReal:(D.P.card:ℝ) ≤ ((Nat.log 2 M:ℝ)+1)*D'.P.card:=by exact_mod_cast hP'
  have H:=ww_actual_packet_quantity (delta_pos n) (delta_le_one n) (delta_pos m) hβt hΓ
    (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) D.P.card)
    (by exact_mod_cast hμ : 0 < (μ:ℝ)) (Nat.cast_nonneg (α:=ℝ) k)
    (Nat.cast_nonneg (α:=ℝ) D'.P.card) hL hRet hPReal
  rw[←delta_add] at H
  have hR:=hRec μ k hμ hk D' hKT' hRow' hCoarse'
  have hU:(μ:ℝ)*D'.U.card ≤ D.U.card:=by exact_mod_cast hU'
  calc
    _ ≤ c*(delta m)^e*(4*((Nat.log 2 M:ℝ)+1)^3*(μ:ℝ)*wwIncidenceQuantity (delta m) t
          (2*Γ/((μ:ℝ)*(delta n)^β)) k D'.P.card):=
      mul_le_mul_of_nonneg_left H (mul_nonneg hc (Real.rpow_nonneg (delta_pos m).le _))
    _ = (4*((Nat.log 2 M:ℝ)+1)^3)*(μ:ℝ)*(c*(delta m)^e*wwIncidenceQuantity (delta m) t
          (2*Γ/((μ:ℝ)*(delta n)^β)) k D'.P.card):=by ring
    _ ≤ (4*((Nat.log 2 M:ℝ)+1)^3)*(μ:ℝ)*D'.U.card:=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ _:=by rw[mul_assoc];exact mul_le_mul_of_nonneg_left hU (by positivity)

end
end R532.OS29
