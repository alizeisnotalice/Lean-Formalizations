module
public import R532.ActualRWCoarseRichness

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact single-scale richness gain from the *actual* high-low bound,
the actual dyadic richness refinement, an input lower restricted count,
and a given previously established coarser unrestricted count bound.
This is the quantitative high/low dichotomy of RW Prop. 4.4, prior to
the induction across all scales. -/
theorem rw_rich_highlow_step:
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀S:ℕ,0<S→
      ∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),R.Nonempty→∀P:Finset (ℤ×ℤ),∀M C:ℝ,0<M→0≤C→
      (∀x∈R,x.1∈P∧rwIncident δ x.1 x.2)→
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      (P.card:ℝ)*M≤R.card→
      (∀t∈R.image Prod.snd,(rwCoarseTubePointCount P δ S t:ℝ)≤C)→
      ∃R'⊆R,R'.Nonempty∧R.card≤(Nat.log 2 P.card+1)*R'.card∧
        ∀t∈R'.image Prod.snd,(rwTubePointCount P δ t:ℝ)≤
          A*(Nat.log 2 P.card+1)*(S:ℝ)/(δ*M)+B*C/(S:ℝ):=by
  obtain ⟨a,b,ha,hb,H⟩:=rw_actual_closed_high_low
  refine ⟨8*a^2,4*b,by positivity,by positivity,?_⟩
  intro δ hδ S hS R hR P M C hM hC hInc hP hT hMass hCoarse
  obtain ⟨R',hR',r,hr,hR'ne,hLoss,hRich⟩:=rw_rich_refinement hδ R hR P hInc
  let T:=R'.image Prod.snd
  let K:ℝ:=Nat.log 2 P.card+1
  have hK:0<K:=by dsimp[K];positivity
  have hS0:0<(S:ℝ):=by exact_mod_cast hS
  have hTpos:0<(T.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (hR'ne.image _)
  have hPpos:0<(P.card:ℝ):=by
    obtain ⟨x,hx⟩:=hR
    exact_mod_cast Finset.card_pos.mpr ⟨x.1,(hInc x hx).1⟩
  let J:=rwClosedFineIncidences P T (fun _=>1) δ
  have hJ₁:(r:ℝ)*T.card≤J:=rwRich_fine_lower R' P δ r (fun t ht=>(hRich t ht).1)
  have hJ₀:0≤J:=(by positivity : 0≤(r:ℝ)*T.card).trans hJ₁
  have hR'J:(R'.card:ℝ)≤J:=rwRestricted_incidence_card hδ R' P T
    (fun x hx=>⟨(hInc x (hR' hx)).1,Finset.mem_image_of_mem _ hx,(hInc x (hR' hx)).2⟩)
  have hPr:(P.card:ℝ)*M≤K*J:=hMass.trans ((by dsimp[K]; exact_mod_cast hLoss : (R.card:ℝ)≤K*R'.card).trans
    (mul_le_mul_of_nonneg_left hR'J hK.le))
  let V:=rwClosedCoarseIncidences P T (fun _=>1) δ S
  have hV:V≤C*T.card:=rwCoarseIncidences_bound P T δ S C
    (fun t ht=>hCoarse t (Finset.image_subset_image hR' ht))
  have H₁:=H δ hδ S hS P T (fun _=>1) (fun _ _=>zero_le_one) hP
    (fun t ht=>hT t (Finset.image_subset_image hR' ht))
  simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H₁
  let X:=a*Real.sqrt ((S:ℝ)/δ*T.card*P.card)
  let Y:=b/(S:ℝ)*(C*T.card)
  have hXY:J≤X+Y:=H₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (by positivity)))
  have hRbound:(r:ℝ)≤4*a^2*K*(S:ℝ)/(δ*M)+2*b*C/(S:ℝ):=by
    by_cases hHi:J≤2*X
    · have hJ2:J^2≤(2*X)^2:=pow_le_pow_left₀ hJ₀ hHi 2
      have hX2:(2*X)^2=4*a^2*((S:ℝ)/δ*T.card*P.card):=by
        dsimp[X]
        have hs:=Real.sq_sqrt (show 0≤(S:ℝ)/δ*T.card*P.card by positivity)
        rw [show (2*(a*Real.sqrt ((S:ℝ)/δ*T.card*P.card)))^2=
          4*a^2*(Real.sqrt ((S:ℝ)/δ*T.card*P.card))^2 by ring,hs]
      rw [hX2] at hJ2
      have hMul:=mul_le_mul hPr hJ₁ (by positivity) (by positivity : 0≤K*J)
      have hMul':((r:ℝ)*M)*(P.card*T.card)≤K*J^2:=by nlinarith only [hMul]
      have hNum:((r:ℝ)*M)*(P.card*T.card)≤
          (4*a^2*K*(S:ℝ)/δ)*(P.card*T.card):=hMul'.trans
        ((mul_le_mul_of_nonneg_left hJ2 hK.le).trans_eq (by ring))
      have hCan:=le_of_mul_le_mul_right hNum (mul_pos hPpos hTpos)
      have hR':(r:ℝ)≤4*a^2*K*(S:ℝ)/(δ*M):=by
        rw [div_mul_eq_div_div]
        exact (le_div_iff₀ hM).2 hCan
      exact hR'.trans (le_add_of_nonneg_right (by positivity))
    · have hLow:J≤2*Y:=by linarith only [hXY,lt_of_not_ge hHi]
      have hN:(r:ℝ)*T.card≤(2*b*C/(S:ℝ))*T.card:=
        hJ₁.trans (hLow.trans_eq (by dsimp[Y];ring))
      exact (le_of_mul_le_mul_right hN hTpos).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨R',hR',hR'ne,hLoss,?_⟩
  intro t ht
  have ht':(rwTubePointCount P δ t:ℝ)≤2*r:=by exact_mod_cast (hRich t ht).2.le
  apply ht'.trans
  change (2*(r:ℝ))≤8*a^2*K*(S:ℝ)/(δ*M)+4*b*C/(S:ℝ)
  exact (mul_le_mul_of_nonneg_left hRbound (show 0≤(2:ℝ) by norm_num)).trans_eq (by ring)

end
end R532
