module
public import R532.ActualOS23BlockPenalty

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3800000

theorem os23_general_step_potential {r q u X Y K G:ℝ}{l:ℕ}
    (hq:0≤q)(hX:0<X)(hY:0<Y)(hK:0<K)(_hG:0<G)
    (hProduct:q*u≤K*r)(hBlock:G≤u*(Y/X)^l):
    (G/K)*(q/Y^l)≤r/X^l:=by
  have hh:G*q≤K*r*(Y/X)^l:=by
    calc
      _ ≤ (u*(Y/X)^l)*q:=mul_le_mul_of_nonneg_right hBlock hq
      _ = (q*u)*(Y/X)^l:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hProduct (by positivity)
  apply (mul_le_mul_iff_of_pos_right (show 0<K*X^l*Y^l by positivity)).mp
  calc
    _ = G*q*X^l:=by field_simp
    _ ≤ (K*r*(Y/X)^l)*X^l:=mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _:=by rw [div_pow];field_simp

theorem os23_state_cast_fields {n n' k:ℕ}{s t R:ℝ}
    (S:OS23BalancedState n k s t R)(h:n=n'):
    let T:OS23BalancedState n' k s t R:=h ▸ S
    T.A=S.A ∧ T.Loss=S.Loss ∧ T.C=S.C ∧ T.D.U=S.D.U ∧ T.D.P=S.D.P ∧ T.N=S.N ∧ T.ratio=S.ratio:=by
  cases h
  simp

/-- All blocks share the single depth m for ancestor slopes. The actual
normalized tube-count product pays once for the terminal ancestor count,
even when some individual blocks are unstable. -/
theorem os23_iterate {m J k:ℕ}{s t σ e W R K Λ Cmax:ℝ}{aMax bMax l:ℕ}
    (hk:m≤k)(hs : 0 ≤ s)(hs1:s≤1)(hR:0<R)(hRK:R≤K)(hK:4≤K)(hJ:(2*J+1:ℝ)≤K)
    (hΛ:1≤Λ)(hGrow:(delta m)^(-(t-σ))≤Λ^l)
    (hAt:os23SignedProjectionAt m s t σ e W)
    (hRegAbs:R≤(delta m)^(-e))(hAabs:K^(aMax+21)*Λ≤(delta m)^(-e))
    (hMassAbs:K^(bMax+37)*Λ≤(delta m)^(-e))
    (hCk:2*Cmax+1≤K)(hW:2*Cmax≤W):
    ∀j a b:ℕ,∀ S:OS23BalancedState (k+m*j) m s t R,
      a+12*j≤aMax→b+11*j≤bMax→S.A≤K^a→S.Loss≤K^b→S.C+4*j+2≤Cmax→
      S.D.U.card≤2^J→S.D.P.card≤2^J→
      (((delta m)^(-(t-σ)))/(K^(bMax+77+18*l)*Λ^2))^j/(3/delta m)^l≤
        S.ratio/(S.N:ℝ)^l:=by
  let g:ℝ:=(delta m)^(-(t-σ))/(K^(bMax+77+18*l)*Λ^2)
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hΛp:0<Λ:=by linarith
  have hg:0<g:=div_pos (Real.rpow_pos_of_pos (delta_pos m) _) (by positivity)
  intro j
  induction j with
  | zero =>
      intro a b S _ _ _ _ _ _ _
      have hN:=S.ancestor_count (by omega : m≤k+m*0)
      have hNpos:0<(S.N:ℝ):=by exact_mod_cast S.N_pos
      have hR:=S.ratio_ge_one
      change g^0/(3/delta m)^l≤S.ratio/(S.N:ℝ)^l
      rw [pow_zero]
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hNpos.le hN _)).trans ?_
      exact div_le_div_of_nonneg_right hR (by positivity)
  | succ j ih =>
      intro a b S ha hb hSA hSB hSC hU hP
      have he:k+m*(j+1)=(k+m*j)+m:=by rw [Nat.mul_succ,←Nat.add_assoc]
      -- Use an ordinary reindexing equality once; the mathematical state
      -- is identical, including its exact ratio and ancestor count.
      let S':OS23BalancedState ((k+m*j)+m) m s t R:=he ▸ S
      have hField:=os23_state_cast_fields S he
      change S'.A=S.A ∧ S'.Loss=S.Loss ∧ S'.C=S.C ∧ S'.D.U=S.D.U ∧ S'.D.P=S.D.P ∧ S'.N=S.N ∧ S'.ratio=S.ratio at hField
      obtain ⟨hFA,hFL,hFC,hFU,hFP,hFN,hFr⟩:=hField
      have hS'A:S'.A≤K^a:=by rwa [hFA]
      have hS'B:S'.Loss≤K^b:=by rwa [hFL]
      have hS'C:S'.C+4*(j+1:ℕ)+2≤Cmax:=by rwa [hFC]
      have hS'U:S'.D.U.card≤2^J:=by rwa [hFU]
      have hS'P:S'.D.P.card≤2^J:=by rwa [hFP]
      obtain ⟨T,hTA,hTC,hTL,hTU,hTP,hNlow,M,hM,D,hDreg,hDm,hRatio,I,hIp,hIN,hIbox,hINC,hSub,hRows⟩:=
        os23_balanced_step (show m≤k+m*j by omega) hs hs1 hR hK hJ S' hS'U hS'P
      have hTA':T.A≤K^(a+12):=by rw [hTA,pow_add];gcongr
      have hTL':T.Loss≤K^(b+11):=by
        rw [hTL]
        calc
          _ ≤ K*K*K^b*K^9:=by gcongr <;> linarith [S'.Loss_pos]
          _ = _:=by rw [pow_add];ring
      have hTC':T.C+4*(j:ℝ)+2≤Cmax:=by rw [hTC];push_cast at hS'C;linarith
      have hAmax:T.A≤K^aMax:=hTA'.trans (pow_le_pow_right₀ hK1 (by omega))
      have hBmax:S'.Loss≤K^bMax:=hS'B.trans (pow_le_pow_right₀ hK1 (by omega))
      have hDmass:(delta m)^(-t)/K^(bMax+17)≤D.P.card:=by
        apply le_trans _ hDm
        apply div_le_div_of_nonneg_left (Real.rpow_nonneg (delta_pos m).le _) (by positivity [S'.Loss_pos])
        calc
          _ ≤ K*K*K^bMax*K^15:=by gcongr <;> linarith [S'.Loss_pos]
          _ = _:=by rw [pow_add];ring
      have hCD:S'.C+2≤Cmax:=by push_cast at hS'C; nlinarith [Nat.cast_nonneg (α:=ℝ) j]
      have hC0:0≤S'.C+2:=by linarith [S'.C_ge]
      have hBlock:=os23_penalty_block (a := aMax) (b := bMax) (l := l) hs1 hC0 hK hΛ S'.N_pos T.N_pos hM hGrow
        (show 0≤T.A by linarith [T.A_ge]) hAmax (by linarith) hAt hRegAbs hAabs hMassAbs
        D hDreg hDmass I hIp hIN hIbox hINC hSub hRows hNlow (by linarith)
      have hG:0<(delta m)^(-(t-σ))/(K^(bMax+56+18*l)*Λ^2):=div_pos (Real.rpow_pos_of_pos (delta_pos m) _) (by positivity)
      have hPot:=os23_general_step_potential (l:=l) (show 0≤T.ratio by linarith [T.ratio_ge_one])
        (show 0<(S'.N:ℝ) by exact_mod_cast S'.N_pos) (show 0<(T.N:ℝ) by exact_mod_cast T.N_pos)
        (show 0<K^21 by positivity) hG hRatio hBlock
      have hPot':g*(T.ratio/(T.N:ℝ)^l)≤ S'.ratio/(S'.N:ℝ)^l:=by
        have heG:g=((delta m)^(-(t-σ))/(K^(bMax+56+18*l)*Λ^2))/K^21:=by
          dsimp [g]
          rw [show bMax+77+18*l=(bMax+56+18*l)+21 by omega,pow_add];field_simp
        rwa [heG]
      have hh:=ih (a+12) (b+11) T (by omega) (by omega) hTA' hTL' hTC' (hTU.trans hS'U) (hTP.trans hS'P)
      change g^j/(3/delta m)^l≤T.ratio/(T.N:ℝ)^l at hh
      change g^(j+1)/(3/delta m)^l≤S.ratio/(S.N:ℝ)^l
      have hEq:S'.ratio/(S'.N:ℝ)^l=S.ratio/(S.N:ℝ)^l:=by rw [hFN,hFr]
      rw [←hEq,pow_succ]
      calc
        _ = g*(g^j/(3/delta m)^l):=by ring
        _ ≤ g*(T.ratio/(T.N:ℝ)^l):=mul_le_mul_of_nonneg_left hh hg.le
        _ ≤ _:=hPot'

end
end R532.OS29
