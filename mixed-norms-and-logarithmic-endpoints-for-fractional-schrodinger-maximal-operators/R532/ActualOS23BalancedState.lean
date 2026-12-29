module
public import R532.ActualOS23StableBlock

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- An actual balanced configuration, retaining the fixed resolution k.
No product or local projection conclusion is a field. -/
structure OS23BalancedState (n k:ℕ)(s t Kreg:ℝ) where
  A : ℝ
  C : ℝ
  Loss : ℝ
  H : ℕ
  N : ℕ
  D : NiceConfig n s A C (H*N)
  A_ge : 1≤A
  C_ge : 0≤C
  Loss_pos : 0<Loss
  H_pos : 0<H
  N_pos : 0<N
  reg : regularCover n t Kreg D.P
  mass : (delta n)^(-t)/Loss≤D.P.card
  image_card : ∀p∈D.P,((D.rows p).image (os23Ancestor n k)).card=N
  fibre_card : ∀p∈D.P,∀z∈(D.rows p).image (os23Ancestor n k),
    ((D.rows p).filter fun T=>os23Ancestor n k T=z).card=H

def OS23BalancedState.ratio {n k:ℕ}{s t Kreg:ℝ}(S:OS23BalancedState n k s t Kreg):ℝ:=
    (S.D.U.card:ℝ)/(S.H*S.N:ℕ)

theorem OS23BalancedState.ratio_ge_one {n k:ℕ}{s t Kreg:ℝ}(S:OS23BalancedState n k s t Kreg):1≤S.ratio:=by
  obtain ⟨p,hp⟩:=S.D.P_pos
  have hM:0<((S.H*S.N:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos S.H_pos S.N_pos
  apply (le_div_iff₀ hM).2
  rw [one_mul]
  exact_mod_cast ((S.D.row_card p hp).symm.le.trans (Finset.card_le_card (S.D.row_sub p hp)))

theorem os23_ancestor_range {n k:ℕ}(hk:k≤n){T:TubeLabel}(h:|gridX (delta n) T|≤1):
    |os23SlopeReal k (os23Ancestor n k T)|≤1:=by
  change |gridX (delta k) (coarseLabel (n-k) T)|≤1
  apply coarse_slope_general
  simpa [show k+(n-k)=n by omega] using h

theorem OS23BalancedState.ancestor_count {n k:ℕ}{s t Kreg:ℝ}
    (S:OS23BalancedState n k s t Kreg)(hk:k≤n):(S.N:ℝ)≤3/delta k:=by
  obtain ⟨p,hp⟩:=S.D.P_pos
  let I:=(S.D.rows p).image (os23Ancestor n k)
  have hI:∀z∈I,|delta k*(z:ℝ)-0|≤1:=by
    intro z hz
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
    simpa [os23SlopeReal] using os23_ancestor_range hk (S.D.row_inc p hp T hT).2
  have h:=integer_interval_count (delta k) (delta_pos k) 0 1 (by norm_num) I hI
  rw [show I.card=S.N from S.image_card p hp] at h
  refine h.trans ?_
  apply (le_div_iff₀ (delta_pos k)).2
  have hh:(2*1/delta k+1)*delta k=2+delta k:=by field_simp [(delta_pos k).ne'] <;> ring
  rw [hh];linarith [delta_le_one k]

theorem os23_initial_balance {n k M J:ℕ}{s t A C R B K:ℝ}
    (hA:1≤A)(hC:0≤C)(hB:0<B)(hK:4≤K)(hJ:(2*J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig n s A C M)(hU:D.U.card≤2^J)
    (hReg:regularCover n t R D.P)(hMass:(delta n)^(-t)/B≤D.P.card):
    ∃ S:OS23BalancedState n k s t R,S.A=A*K^3 ∧ S.C=C∧S.Loss=B*K^2∧
      S.D.U=D.U ∧ S.D.P⊆D.P ∧ S.ratio≤K^3*((D.U.card:ℝ)/M):=by
  obtain ⟨p,hp⟩:=D.P_pos
  have hMJ:M≤2^J:=by rw [←D.row_card p hp];exact (Finset.card_le_card (D.row_sub p hp)).trans hU
  obtain ⟨Q,hQ,hQp,hQc,V,H,N,hH,hN,hRetention,hV⟩:=os23_balance_rows D.P D.P_pos D.rows (os23Ancestor n k) J M hM D.row_card hMJ
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hj:(J+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  have h8:8*(J+1:ℝ)≤K^3:=by
    calc
      _ ≤ 8*K:=by gcongr
      _ ≤ _:=by nlinarith [mul_nonneg hKp.le (show 0≤K^2-8 by nlinarith)]
  have hRows:(M:ℝ)≤K^3*((H*N:ℕ):ℝ):=
    (by exact_mod_cast hRetention : (M:ℝ)≤8*(J+1:ℝ)*((H*N:ℕ):ℝ)).trans
      (mul_le_mul_of_nonneg_right h8 (by positivity))
  have hNC:∀q∈Q,slopeNC (delta n) s (A*K^3) (V q):=by
    intro q hq
    apply slopeNC_subset (hV q hq).1 (by linarith) (fun r hr=>(delta_pos n).le.trans hr) _ (D.row_nc q (hQ hq))
    rwa [D.row_card q (hQ hq),(hV q hq).2.1]
  let D':NiceConfig n s (A*K^3) C (H*N):={
    P:=Q,U:=D.U,rows:=V,P_pos:=hQp,P_box:=fun q hq=>D.P_box q (hQ hq),
    row_sub:=fun q hq=>(hV q hq).1.trans (D.row_sub q (hQ hq)),
    row_card:=fun q hq=>(hV q hq).2.1,row_nc:=hNC,
    row_inc:=fun q hq T hT=>D.row_inc q (hQ hq) T ((hV q hq).1 hT)}
  have hQmass:(delta n)^(-t)/(B*K^2)≤Q.card:=by
    have hh:(D.P.card:ℝ)≤K^2*Q.card:=hQc.trans (by gcongr)
    have hb:=hMass.trans hh
    apply (div_le_iff₀ (by positivity)).2
    have ht:0<(delta n)^(-t):=Real.rpow_pos_of_pos (delta_pos n) _
    have hh':(delta n)^(-t)≤K^2*Q.card*B:=(div_le_iff₀ hB).1 hb
    exact hh'.trans_eq (by ring)
  let S:OS23BalancedState n k s t R:={
    A:=A*K^3,C:=C,Loss:=B*K^2,H:=H,N:=N,D:=D',
    A_ge:=one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hK1),C_ge:=hC,Loss_pos:=by positivity,H_pos:=hH,N_pos:=hN,
    reg:=regular_cover_subset hQ hReg,mass:=hQmass,image_card:=fun q hq=>(hV q hq).2.2.1,
    fibre_card:=fun q hq=>(hV q hq).2.2.2}
  refine ⟨S,rfl,rfl,rfl,rfl,hQ,?_⟩
  change (D.U.card:ℝ)/((H*N:ℕ):ℝ)≤K^3*(D.U.card/M)
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hHN:0<((H*N:ℕ):ℝ):=by positivity
  apply (mul_le_mul_iff_of_pos_right (mul_pos hM' hHN)).mp
  calc
    _ = (D.U.card:ℝ)*M:=by field_simp
    _ ≤ (D.U.card:ℝ)*(K^3*((H*N:ℕ):ℝ)):=by gcongr
    _ = _:=by field_simp <;> ring

end
end R532.OS29
