module
public import R532.ActualOS23RegularRetention

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def NiceConfig.restrictPoints {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)
    (P:Finset GridPoint)(hP:P.Nonempty)(hSub:P⊆D.P):NiceConfig n s A C M:={
  P:=P,U:=D.U,rows:=D.rows,P_pos:=hP,P_box:=fun p hp=>D.P_box p (hSub hp),
  row_sub:=fun p hp=>D.row_sub p (hSub hp),row_card:=fun p hp=>D.row_card p (hSub hp),
  row_nc:=fun p hp=>D.row_nc p (hSub hp),row_inc:=fun p hp=>D.row_inc p (hSub hp) }

theorem os23_regular_rich_config {n m M:ℕ}{s t A C K L:ℝ}
    (hK:0<K)(hL:0<L)(D:NiceConfig (n+m) s A C M)
    (hReg:regularCover (n+m) t K D.P)
    (hMass:(delta (n+m))^(-t)/L≤D.P.card):
    ∃ D':NiceConfig (n+m) s A C M,D'.U=D.U∧D'.rows=D.rows∧D'.P⊆D.P∧
      ((delta n)^(-t))/(2*K*L)≤((D'.P.image (coarseLabel m)).card:ℝ) ∧
      regularCover (n+m) t K D'.P ∧
      ∀q∈D'.P.image (coarseLabel m),((delta m)^(-t))/(2*K*L)≤((pointFiber m D'.P q).card:ℝ):=by
  let Q:=D.P.image (coarseLabel m)
  let b:ℝ:=(D.P.card:ℝ)/(2*(Q.card:ℝ))
  let S:=os23RichPoints m D.P b
  have hSc:(D.P.card:ℝ)≤2*(S.card:ℝ):=os23_rich_points_mass m D.P D.P_pos
  have hSp:S.Nonempty:=Finset.card_pos.mp (by
    have hh:0<(D.P.card:ℝ):=by exact_mod_cast D.P_pos.card_pos
    have h:=hh.trans_le hSc
    exact_mod_cast (show 0<(S.card:ℝ) by linarith))
  have hSub:S⊆D.P:=Finset.filter_subset _ _
  let D':=D.restrictPoints S hSp hSub
  have hRg:regularCover (n+m) t K S:=regular_cover_subset hSub hReg
  have hQrg:regularCover n t K Q:=regular_cover_coarse hReg
  have hQc:(Q.card:ℝ)≤K*(delta n)^(-t):=regular_cover_root_count (fun q hq=>by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact coarseLabel_box_general n m (D.P_box p hp)) hQrg
  have hSfiber:∀q,((pointFiber m S q).card:ℝ)≤K*(delta m)^(-t):=by
    intro q
    simpa only [show n+m-n=m by omega] using regular_cover_fiber (j:=n) (by omega) hRg q
  have hSupper:(S.card:ℝ)≤(S.image (coarseLabel m)).card*(K*(delta m)^(-t)):=by
    rw [Finset.card_eq_sum_card_image (coarseLabel m) S,Nat.cast_sum]
    calc
      _ ≤ ∑_q∈S.image (coarseLabel m),K*(delta m)^(-t):=Finset.sum_le_sum fun q _=>hSfiber q
      _ = _:=by simp
  have he:(delta (n+m))^(-t)=(delta n)^(-t)*(delta m)^(-t):=by
    rw [delta_add,Real.mul_rpow (delta_pos n).le (delta_pos m).le]
  have hdN:0<(delta n)^(-t):=Real.rpow_pos_of_pos (delta_pos n) _
  have hdM:0<(delta m)^(-t):=Real.rpow_pos_of_pos (delta_pos m) _
  have hPcard:((delta n)^(-t)*(delta m)^(-t))≤L*(D.P.card:ℝ):=by
    rw [←he]
    exact ((div_le_iff₀ hL).mp hMass).trans_eq (by ring)
  have hCoarse:((delta n)^(-t))/(2*K*L)≤(S.image (coarseLabel m)).card:=by
    have hh:(delta n)^(-t)*(delta m)^(-t)≤(S.image (coarseLabel m)).card*(2*K*L*(delta m)^(-t)):=by
      calc
        _ ≤ L*(D.P.card:ℝ):=hPcard
        _ ≤ L*(2*S.card):=by gcongr
        _ ≤ L*(2*((S.image (coarseLabel m)).card*(K*(delta m)^(-t)))):=by gcongr
        _ = _:=by ring
    apply (div_le_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_of_pos_right hdM).mp
    simpa [mul_assoc] using hh
  have hFine:((delta m)^(-t))/(2*K*L)≤b:=by
    have hQp:0<(Q.card:ℝ):=by exact_mod_cast (D.P_pos.image _).card_pos
    have hh:(delta m)^(-t)*(2*Q.card)≤(D.P.card:ℝ)*(2*K*L):=by
      calc
        _ ≤ (delta m)^(-t)*(2*(K*(delta n)^(-t))):=by gcongr
        _ = 2*K*((delta n)^(-t)*(delta m)^(-t)):=by ring
        _ ≤ 2*K*(L*(D.P.card:ℝ)):=by gcongr
        _ = _:=by ring
    dsimp [b]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact hh
  refine ⟨D',rfl,rfl,hSub,hCoarse,hRg,?_⟩
  intro q hq
  have hh:=os23_rich_fibre m D.P b q hq
  change _≤((pointFiber m S q).card:ℝ)
  rw [hh.1]
  exact hFine.trans hh.2

end
end R532.OS29
