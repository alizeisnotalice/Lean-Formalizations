module
public import R532.ActualRWBadPrune

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwScale_two_logb (n:ℕ):
    Real.logb 2 (1/rwScale 2 n)=(n:ℝ):=by
  unfold rwScale
  push_cast
  rw [one_div,inv_inv,Real.logb_pow]
  have h:Real.logb 2 2=1:=by unfold Real.logb; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  rw [h,mul_one]

/-- Actual local low-dimensional multiplicity refinement, Ren–Wang
Lemma 4.11. True fine cubes in a translated Δ-square, actual ball
counting and actual intersecting tubes; each original row has real
Euclidean relative density and degree between M and BM. The conclusion
retains at least half of all original points and at least half of
each retained point's originally assigned tubes, and every surviving
tube meets at most the explicit logarithmic number of restricted
incidences. No geometric overlap conclusion is assumed. -/
theorem rw_actual_lemma411 (n:ℕ){Δ s K:ℝ}(hΔ:rwScale 2 n ≤ Δ)(hs0:0 ≤ s)(hs1:s ≤ 1)(hK:1≤K)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(M B:ℕ)(hM:0<M)(hB:1≤B)
    (o:ℝ×ℝ)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hLocal:∀p∈P,rwCell (rwScale 2 n) p⊆Icc o.1 (o.1+Δ) ×ˢ Icc o.2 (o.2+Δ))
    (hInc:∀x∈R,x.1∈P∧rwIncident (rwScale 2 n) x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hPG:rwLocalKatzTaoCount P (rwScale 2 n) Δ s K)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) (rwScale 2 n) s K)
    (hRow:∀p∈P,M≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤B*M):
    ∃P'⊆P,∃R'⊆R,P.card≤2*P'.card∧
      (∀x∈R',x.1∈P')∧
      (∀p∈P',(rwTubeRow R p).card≤2*(rwTubeRow R' p).card)∧
      ∀t∈R'.image Prod.snd,(rwTubeDegree R' t:ℝ)≤
        2400*(B:ℝ)*K^2*(1+Real.logb 2 (1/rwScale 2 n)):=by
  have hK0:0≤K:=zero_le_one.trans hK
  have hδ:=rwScale_pos (by norm_num : 0<(2:ℕ)) n
  have hPG':rwKatzTaoCount P (rwScale 2 n) s K:=rwLocalKatzTao_global hδ hΔ hs0 hK0 P o hLocal hPG
  have hMmax:0≤(B:ℝ)*M:=by positivity
  have hE:=rw_actual_pair_energy n hs0 hs1 hK hMmax P R hP hInc hT hPG' hTG
    (fun p hp=>by exact_mod_cast (hRow p hp).2)
  rw [rwTupleEnergy_eq R P (fun x hx=>(hInc x hx).1)] at hE
  let H:ℝ:=2400*(B:ℝ)*K^2*(n+1)
  have hH:0<H:=by dsimp[H];positivity
  have hBad:((rwBadIncidences R H).card:ℝ)≤(M:ℝ)*P.card/4:=by
    refine (rwBadIncidences_card R hH).trans ?_
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
    dsimp[H]
    have hB0:0<(B:ℝ):=by exact_mod_cast (show 0<B from hB)
    have hKpos:0<K:=zero_lt_one.trans_le hK
    have hn:0<(n:ℝ)+1:=by positivity
    field_simp [hB0.ne',hKpos.ne',hn.ne'] <;> ring
  obtain ⟨P',hp',R',hr',hPcount,hPoint,hRows,hTdeg⟩:=
    rwGood_prune hM (fun x hx=>(hInc x hx).1) (fun p hp=>(hRow p hp).1) hH hBad
  refine ⟨P',hp',R',hr',hPcount,hPoint,hRows,?_⟩
  intro t ht
  rw [rwScale_two_logb]
  exact (hTdeg t ht).trans_eq (by dsimp[H];ring)

end
end R532
