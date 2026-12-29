module
public import R532.ActualWWUniformProjectedRows

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- True finite incidence regularization: exact selected row degree,
a global maximum column degree controlled by its average after
selection, and explicit two logarithmic mass losses. This is the
discrete content of WW Lemma 2.24. -/
theorem ww_actual_incidence_regularize {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (I:Finset (X×Y))(hI:I.Nonempty):
    ∃R⊆I,∃m μ:ℕ,0 < m ∧ 0 < μ ∧ R.Nonempty ∧ 
      I.card ≤ 4*(Nat.log 2 (I.image Prod.fst).card+1)*(Nat.log 2 (I.image Prod.snd).card+1)*R.card ∧ 
      (∀p∈R.image Prod.fst,(R.filter (fun e=>e.1=p)).card=m) ∧ 
      (∀q∈R.image Prod.snd,(R.filter (fun e=>e.2=q)).card ≤ μ) ∧ 
      μ*(R.image Prod.snd).card ≤ 2*(Nat.log 2 (I.image Prod.snd).card+1)*R.card:=by
  classical
  let P:=I.image Prod.fst
  let U:=I.image Prod.snd
  have hc:∀q∈U,(I.filter (fun e=>e.2=q)).card ≤ P.card:=by
    intro q hq
    let S:=I.filter (fun e=>e.2=q)
    have hInj:Set.InjOn Prod.fst (↑S:Set (X×Y)):=by
      intro a ha b hb he
      exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    rw [←Finset.card_image_of_injOn hInj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  obtain ⟨T,hT,k,hk,hRet,hTC⟩:=ww_uniform_fiber_dyadic I Prod.snd P.card hc
  let μ:=2^k
  have hμ:0 < μ:=by dsimp[μ];positivity
  have hTpos:T.Nonempty:=Finset.card_pos.mp (by
    have H:=Finset.card_pos.mpr hI
    by_contra! h
    rw [show T.card=0 by omega,mul_zero] at hRet
    omega)
  have hr:∀p∈T.image Prod.fst,(T.filter (fun e=>e.1=p)).card ≤ U.card:=by
    intro p hp
    let S:=T.filter (fun e=>e.1=p)
    have hInj:Set.InjOn Prod.snd (↑S:Set (X×Y)):=by
      intro a ha b hb he
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
    rw [←Finset.card_image_of_injOn hInj]
    exact Finset.card_le_card (Finset.image_subset_image ((Finset.filter_subset _ _).trans hT))
  obtain ⟨R,hR,l,hl,hRet',hRC⟩:=ww_uniform_fiber_dyadic T Prod.fst U.card hr
  let m:=2^l
  have hm:0 < m:=by dsimp[m];positivity
  have hRpos:R.Nonempty:=Finset.card_pos.mp (by
    have H:=Finset.card_pos.mpr hTpos
    by_contra! h
    rw [show R.card=0 by omega,mul_zero] at hRet'
    omega)
  have hMass:I.card ≤ 4*(Nat.log 2 P.card+1)*(Nat.log 2 U.card+1)*R.card:=by
    exact (hRet.trans (Nat.mul_le_mul_left _ hRet')).trans_eq (by ring)
  have hC:∀q∈R.image Prod.snd,(R.filter (fun e=>e.2=q)).card ≤ μ:=by
    intro q hq
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hR)).trans_eq
      (hTC q (Finset.image_subset_image hR hq))
  have hSum:T.card=(T.image Prod.snd).card*μ:=by
    rw [Finset.card_eq_sum_card_image Prod.snd T]
    exact Finset.sum_const_nat hTC
  have hAvg:μ*(R.image Prod.snd).card ≤ 2*(Nat.log 2 U.card+1)*R.card:=by
    calc
      _ ≤ μ*(T.image Prod.snd).card:=Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_subset_image hR))
      _=T.card:=by rw [hSum,Nat.mul_comm]
      _ ≤ _:=hRet'
  exact ⟨R,hR.trans hT,m,μ,hm,hμ,hRpos,hMass,hRC,hC,hAvg⟩

end
end R532
