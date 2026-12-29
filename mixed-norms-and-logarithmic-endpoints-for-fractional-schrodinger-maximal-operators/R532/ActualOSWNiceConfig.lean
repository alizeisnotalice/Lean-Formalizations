module
public import R532.ActualOSWNiceDensity

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

theorem oswNiceLabels_card_bound (n:ℕ):(R532.oswStripLabels n).card ≤ 2^(2*n+5):=by
  let k:=2^n
  have hk:0 < k:=by positivity
  have hEq:(R532.oswStripLabels n).card=(2*k+1)*(8*k+1):=by
    unfold R532.oswStripLabels
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
    have h1:((k:ℤ)+1-(-(k:ℤ))).toNat=2*k+1:=by omega
    have h2:(4*(k:ℤ)+1-(-4*(k:ℤ))).toNat=8*k+1:=by omega
    change ((k:ℤ)+1-(-(k:ℤ))).toNat *
      (4*(k:ℤ)+1-(-4*(k:ℤ))).toNat=_
    rw [h1,h2]
  rw [hEq,show 2*n+5=n+n+5 by omega,pow_add,pow_add]
  change (2*k+1)*(8*k+1) ≤ (k*k)*32
  calc
    _ ≤ (3*k)*(9*k):=Nat.mul_le_mul (by omega) (by omega)
    _ = 27*(k*k):=by ring
    _ ≤ _:=by omega

/-- True finite OSW physical chart becomes actual exact-row OS29
nice configuration on a grid of eightfold finer resolution. Tube
union never increases, and the logarithmic point loss is explicit. -/
theorem oswNiceChart_configuration {n:ℕ}{s t e:ℝ}
    (hs:0 ≤ s) (hs1:s ≤ 1) (ht:0 ≤ t) (ht2:t ≤ 2) (he:0 ≤ e)
    (D:R532.OSWStripConfig s t e n):
    ∃M:ℕ,0 < M ∧ ∃E:NiceConfig (n+3) s (16*(delta n)^(-e)) 8 M,
      pointNC (delta (n+3)) t (256*(delta n)^(-e)*(2*n+6)) E.P ∧ 
      (E.U.card:ℝ) ≤ (D.P.biUnion D.F).card:=by
  let B:ℝ:=(delta n)^(-e)
  have hB:1 ≤ B:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith)
  have hW:∀p∈D.P,0<(D.F p).card ∧ (D.F p).card ≤ 2^(2*n+5):=fun p hp=>
    ⟨(D.rowNonempty p hp).card_pos,(Finset.card_le_card (D.rowLabels p hp)).trans (oswNiceLabels_card_bound n)⟩
  obtain ⟨P,hP,hP0,hPmass,M,hM,hSize⟩:=uniform_cardinality_bucket D.P D.nonempty (fun p=>(D.F p).card) (2*n+5) hW
  have hP':∀p∈D.P,∃V:Finset TubeLabel,∀hp:p∈P,V⊆D.F p ∧ V.card=M:=by
    intro p hp;by_cases hp':p∈P
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (hSize p hp').1
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun h=>False.elim (hp' h)⟩
  have hRows':∀p:ℂ,∃V:Finset TubeLabel,∀hp:p∈P,V⊆D.F p ∧ V.card=M:=by
    intro p;by_cases hp:p∈P
    · exact hP' p (hP hp)
    · exact ⟨∅,fun hh=>False.elim (hp hh)⟩
  choose V hV using hRows'
  let f:=oswNiceChartPoint n D.v
  let g:=oswNiceChartTube n
  let Q:=P.image f
  let Q₀:=D.P.image f
  let U:=(D.P.biUnion D.F).image g
  have hf:Set.InjOn f D.P:=oswNiceChart_injOn D.P (by
    intro x hx y hy hne
    simpa only [rwMulti_delta_rw] using D.separated x hx y hy hne)
  let rep:GridPoint → ℂ:=fun p=>if hp:p∈Q then (Finset.mem_image.mp hp).choose else 0
  have hRep:∀p∈Q,rep p∈P ∧ f (rep p)=p:=by
    intro p hp
    simp only [rep,dif_pos hp]
    exact (Finset.mem_image.mp hp).choose_spec
  let rows:=fun p=>(V (rep p)).image g
  have hQcard:Q.card=P.card:=Finset.card_image_of_injOn (hf.mono hP)
  have hQ₀card:Q₀.card=D.P.card:=Finset.card_image_of_injOn hf
  have hRowCard:∀p∈Q,(rows p).card=M:=by
    intro p hp
    unfold rows
    rw [Finset.card_image_of_injective _ (oswNiceChart_tube_inj n)]
    exact (hV (rep p) (hRep p hp).1).2
  have hRowNC:∀p∈Q,slopeNC (delta (n+3)) s (16*B) (rows p):=by
    intro p hp
    let x:=rep p
    have hx:P.Nonempty:=hP0
    have hxP:x∈P:=(hRep p hp).1
    have hxD:x∈D.P:=hP hxP
    have hOrig:slopeNC (delta (n+3)) s (8*B) ((D.F x).image g):=by
      apply oswNiceChart_slopeNC hs hs1 hB
      intro u r hr hr1
      have h:=D.slopeGrowth x hxD u r (by rwa [←rwMulti_delta_rw]) hr1
      change (((D.F x).filter (fun q:TubeLabel=>|gridX (delta n) q-u|≤r)).card:ℝ)≤ B*r^s*(D.F x).card
      dsimp only [gridX,B]
      rw [rwMulti_delta_rw n]
      exact h
    have hSub:rows p⊆(D.F x).image g:=Finset.image_subset_image (hV x hxP).1
    have hMass:(((D.F x).image g).card:ℝ) ≤ 2*(rows p).card:=by
      rw [Finset.card_image_of_injective _ (oswNiceChart_tube_inj n),hRowCard p hp]
      exact_mod_cast (hSize x hxP).2.le
    have h:=slopeNC_subset hSub (by positivity : 0 ≤ 8*B) (fun r hr=>(delta_pos _).le.trans hr) hMass hOrig
    simpa only [show 8*B*2=16*B by ring] using h
  let E:NiceConfig (n+3) s (16*B) 8 M:=
    {
      P:=Q
      U:=U
      rows:=rows
      P_pos:=hP0.image _
      P_box:=fun p hp=>by
        rw [←(hRep p hp).2]
        exact oswNiceChart_box (D.box (hP (hRep p hp).1))
      row_sub:=fun p hp T hT=>by
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hT
        exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨rep p,hP (hRep p hp).1,(hV (rep p) (hRep p hp).1).1 hq⟩,rfl⟩
      row_card:=hRowCard
      row_nc:=hRowNC
      row_inc:=fun p hp T hT=>by
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hT
        have hq':q∈D.F (rep p):=(hV (rep p) (hRep p hp).1).1 hq
        have hqL:=D.rowLabels _ (hP (hRep p hp).1) hq'
        rw [←(hRep p hp).2]
        exact ⟨oswNiceChart_incidence hqL (D.incidence _ (hP (hRep p hp).1) _ hq'),oswNiceChart_tube_slope hqL⟩ }
  have hNC:pointNC (delta (n+3)) t (256*B) Q₀:=by
    apply oswNiceChart_pointNC ht ht2 hB D.P
    · intro x hx y hy hne
      simpa only [rwMulti_delta_rw] using D.separated x hx y hy hne
    · intro z r hr hr1
      have h:=D.pointGrowth z r (by rwa [←rwMulti_delta_rw]) hr1
      simpa only [←rwMulti_delta_rw] using h
  have hQsub:Q⊆Q₀:=Finset.image_subset_image hP
  have hQL:((Q₀.card:ℕ):ℝ) ≤ (2*(n:ℝ)+6)*Q.card:=by
    rw [hQcard,hQ₀card]
    have H:=hPmass
    push_cast at H
    convert H using 1 <;> ring
  refine ⟨M,hM,E,?_,?_⟩
  · exact pointNC_subset hQsub (by positivity : 0 ≤ 256*B) (fun r hr=>(delta_pos _).le.trans hr) hQL hNC
  · exact_mod_cast (Finset.card_image_le : U.card ≤ (D.P.biUnion D.F).card)

end
end R532.OS29
