module
public import R532.ActualWWSelectedLocal
public import R532.ActualWWInductionCorrection

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 9000000

/-- Terminal positive case on the genuine selected rows and same
physical labels. The RW theorem is used at the asserted positive
exponent and its true actual full grid. -/
theorem ww_actual_terminal_selected {w N M b:ℕ}{C K Γ t u A₀ L₀ cT ε target:ℝ}
    (D:NiceConfig (w*N) 0 1 C M)(H:WWUniformGridShade D)
    (hw:0  <  w)(hN:0  <  N)(hb:b ≤ N)(hM:0  <  M)
    (hu:0 ≤ u)(hA:1 ≤ A₀)(hL:1 ≤ L₀)(hΓ:1 ≤ Γ)(hcT:0 < cT)(hT:0 ≤ target)
    (hMass:(M:ℝ)*D.P.card ≤ L₀*(wwLeafProduct H.g N:ℝ)*H.P.card)
    (hSlope:wwDyadicTailSlope N (wwActualOneProfile H.g) 0 ≤ u)
    (hLocal:∀p ∈ H.P,∀q ∈ wwNodeSet (2^w) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^w)^(N-b)=q)
      (R.card:ℝ)=(delta (w*(N-b)))^(-u)  ∧ 
      ∀a r:ℝ,delta (w*N) ≤ r → r ≤ delta (w*b) → 
        ((R.filter (fun i:ℕ=>|delta (w*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ A₀*(r/delta (w*b))^u*R.card)
    (hKT:wwPointKT (delta (w*N)) t K D.P)
    (hRow:∀p ∈ D.P,wwRowKT (delta (w*N)) (min t (2-t)) Γ (D.rows p))
    (hRec:∀E:NiceConfig (w*N) u (5*A₀*(delta (w*b))^(-u)) C (wwLeafProduct H.g N),
      wwPointKT (delta (w*N)) t K E.P → 
      (wwLeafProduct H.g N:ℝ) ≤ (delta (w*N))^(-u) → 
      (wwLeafProduct H.g N:ℝ)*(delta (w*N))^(min t (2-t)) ≤ Γ → 
      cT*(delta (w*N))^(2*ε)*wwIncidenceQuantity (delta (w*N)) t Γ (wwLeafProduct H.g N) E.P.card ≤ E.U.card)
    (hGain:target*L₀^2 ≤ cT*(delta (w*N))^(2*ε)):
    target*wwIncidenceQuantity (delta (w*N)) t Γ M D.P.card ≤ D.U.card:=by
  obtain ⟨E,hEP,hEU,hRows⟩:=ww_actual_uniform_terminal_config H hb hu hA hLocal
  have hSub:E.P ⊆ D.P:=hEP.symm ▸ H.P_sub
  have hMSub:wwLeafProduct H.g N ≤ M:=by
    obtain ⟨p,hp⟩:=E.P_pos
    exact (E.row_card p hp).symm.le.trans ((Finset.card_le_card (hRows p hp)).trans_eq (D.row_card p (hSub hp)))
  have hΓE:=ww_actual_gamma_total E (wwLeafProduct_pos _ _) (fun p hp=>wwRowKT_sub (hRow p (hSub hp)) (hRows p hp))
  have hMup:=ww_actual_uniform_terminal_count hw hN H hSlope
  have hRec':=hRec E (wwPointKT_subset hKT hSub) hMup hΓE
  have hQ:=ww_actual_mass_quantity (t:=t) (delta_pos (w*N)) (zero_lt_one.trans_le hΓ)
    (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) D.P.card)
    (Nat.cast_nonneg (α:=ℝ) (wwLeafProduct H.g N)) (Nat.cast_nonneg (α:=ℝ) E.P.card)
    hL (by exact_mod_cast hMSub) (by exact_mod_cast Finset.card_le_card hSub) (by rwa[hEP])
  calc
    _ ≤ target*(L₀^2*wwIncidenceQuantity (delta (w*N)) t Γ (wwLeafProduct H.g N) E.P.card):=mul_le_mul_of_nonneg_left hQ hT
    _ ≤ cT*(delta (w*N))^(2*ε)*wwIncidenceQuantity (delta (w*N)) t Γ (wwLeafProduct H.g N) E.P.card:=
      (by convert mul_le_mul_of_nonneg_right hGain (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _)) using 1 <;> ring)
    _ ≤ _:=hRec'.trans (by exact_mod_cast Finset.card_le_card hEU)

/-- Sparse terminal estimate needs only actual two-ends, not the
false small-s no-two-ends assertion. -/
theorem ww_actual_terminal_sparse {n M:ℕ}{C K Γ t ρ ρ' β B target:ℝ}
    (D:NiceConfig n 0 1 C M)(hM:0 < M)(hC:1 ≤ C)(hK:1 ≤ K)(hΓ:1 ≤ Γ)(ht:0 ≤ t)(ht2:t ≤ 2)
    (hρ:delta n ≤ ρ')(hρ1:ρ' ≤ 1)(hρup:ρ ≤ ρ')(hSmall:B*ρ'^β ≤ 1/2)
    (hKT:wwPointKT (delta n) t K D.P)
    (hRows:∀p ∈ D.P,wwRowCoarse ρ (delta n) β B (D.rows p))
    (hT:0 ≤ target)(hGain:target*(12*C*K/ρ'*Real.sqrt M) ≤ 1):
    target*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ D.U.card:=by
  have hPair:=ww_actual_sparse_pair_count hM hC hK ht hρ hρ1 hSmall D hKT
    (fun p hp a r hr=>hRows p hp a r (hρup.trans hr))
  have hQ:=ww_actual_sparse_scalar (delta_pos _) ((delta_pos _).trans_le hρ) hρ1 hC hK ht ht2 hΓ
    (by exact_mod_cast hM) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (ww_actual_point_total D.P D.P_box hKT) hPair
  calc
    _ ≤ target*(12*C*K/ρ'*Real.sqrt M*(D.U.card:ℝ)):=mul_le_mul_of_nonneg_left hQ hT
    _ ≤ _:=by rw[←mul_assoc];exact mul_le_of_le_one_left (Nat.cast_nonneg _) hGain

end
end R532.OS29
