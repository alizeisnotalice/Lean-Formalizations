module
public import R532.ActualABCAsymBSGMetric
public import R532.ActualABCProductRobustSubsets
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1700000

variable {α β ι:Type*}
def abcRectHigh (A:Finset α)(C:Finset ι)(Ac:ι→Finset α)(p:ℝ):Finset α:=
  A.filter (fun a=> p*(C.card:ℝ)/2≤((C.filter (fun c=>a∈Ac c)).card:ℝ))

theorem abcRect_high_mass (A:Finset α)(C:Finset ι)(Ac:ι→Finset α){p:ℝ}
    (hp:0≤p)(hAc:∀c∈C,Ac c⊆A)(hAcard:∀c∈C,p*(A.card:ℝ)≤(Ac c).card):
    p*(A.card:ℝ)*C.card/2≤∑c∈C,((Ac c∩abcRectHigh A C Ac p).card:ℝ):=by
  let H:=abcRectHigh A C Ac p
  let D(a:α):ℝ:=(C.filter (fun c=>a∈Ac c)).card
  have hsum:∑a∈A,D a=∑c∈C,((Ac c).card:ℝ):=by
    simp only[D,bsgCard_filter_real]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    have he:A.filter (fun a=>a∈Ac c)=Ac c:=by ext a;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hAc c hc h,h⟩⟩
    rw[←bsgCard_filter_real,he]
  have hsumH:∑a∈H,D a=∑c∈C,((Ac c∩H).card:ℝ):=by
    simp only[D,bsgCard_filter_real]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw[←bsgCard_filter_real]
    have he:H.filter (fun a=>a∈Ac c)=Ac c∩H:=by ext a;simp only[Finset.mem_filter,Finset.mem_inter,and_comm]
    rw[he]
  have hLow:p*(A.card:ℝ)*C.card≤∑a∈A,D a:=by
    rw[hsum]
    calc
      _=∑c∈C,p*(A.card:ℝ):=by simp[nsmul_eq_mul];ring
      _≤_:=Finset.sum_le_sum hAcard
  have hSmall:∑a∈A.filter (fun a=>¬p*(C.card:ℝ)/2≤D a),D a≤p*(A.card:ℝ)*C.card/2:=by
    calc
      _≤∑a∈A.filter (fun a=>¬p*(C.card:ℝ)/2≤D a),p*(C.card:ℝ)/2:=
        Finset.sum_le_sum (fun a ha=>(lt_of_not_ge (Finset.mem_filter.mp ha).2).le)
      _≤∑a∈A,p*(C.card:ℝ)/2:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)
      _=_:=by simp[nsmul_eq_mul];ring
  have hSplit:=Finset.sum_filter_add_sum_filter_not A (fun a=>p*(C.card:ℝ)/2≤D a) D
  change ∑a∈H,D a+_=_ at hSplit
  rw[hsumH] at hSplit
  linarith only[hLow,hSmall,hSplit]

/-- Pair of directions with real large simultaneous rectangle overlap,
outside any quantitatively small exceptional set of direction pairs. -/
theorem abcRect_pair_select (A:Finset α)(B:Finset β)(C:Finset ι)
    (hA:A.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)
    (Ac:ι→Finset α)(Bc:ι→Finset β){p:ℝ}(hp:0<p)
    (hAc:∀c∈C,Ac c⊆A)(hBc:∀c∈C,Bc c⊆B)
    (hAcard:∀c∈C,p*(A.card:ℝ)≤(Ac c).card)
    (hBcard:∀c∈C,p*(B.card:ℝ)≤(Bc c).card)
    (Bad:Finset (ι×ι))(hBad:(Bad.card:ℝ)≤p^4*(C.card:ℝ)^2/16):
    ∃c∈C,∃c'∈C,(c,c')∉Bad ∧
      p^4*(A.card:ℝ)/16≤((Ac c∩Ac c'∩abcRectHigh A C Ac p).card:ℝ)∧
      p^4*(B.card:ℝ)/16≤((Bc c∩Bc c').card:ℝ):=by
  let H:=abcRectHigh A C Ac p
  let E(z:α×β)(c:ι):Prop:=z.1∈Ac c∩H ∧ z.2∈Bc c
  let Z:=A×ˢB
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hb:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hc:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
  have hMass:p^2*(A.card:ℝ)*B.card*C.card/2≤bsgEdgeCount Z C E:=by
    have hS:∑c∈C,((bsgNbrA Z E c).card:ℝ)=bsgEdgeCount Z C E:=by
      simp only[bsgNbrA,bsgEdgeCount,bsgNbrB,bsgCard_filter_real]
      exact Finset.sum_comm
    rw[←hS]
    have he:∀c∈C,bsgNbrA Z E c=(Ac c∩H)×ˢBc c:=by
      intro c hc
      ext z
      simp only[bsgNbrA,Z,E,Finset.mem_filter,Finset.mem_product,Finset.mem_inter]
      constructor
      · rintro ⟨_,h⟩;exact h
      · intro h;exact ⟨⟨hAc c hc h.1.1,hBc c hc h.2⟩,h⟩
    have hU:∑c∈C,((bsgNbrA Z E c).card:ℝ)≥∑c∈C,(p*(B.card:ℝ))*((Ac c∩H).card:ℝ):=by
      apply Finset.sum_le_sum
      intro c hcm
      rw[he c hcm,Finset.card_product,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hBcard c hcm) (by positivity)
    rw[←Finset.mul_sum] at hU
    have HH:=mul_le_mul_of_nonneg_left (abcRect_high_mass A C Ac hp.le hAc hAcard) (show 0≤p*(B.card:ℝ) by positivity)
    nlinarith only[hU,HH]
  have hCS:(bsgEdgeCount Z C E)^2≤(Z.card:ℝ)*∑q∈C×ˢC,((bsgCommonA Z E q.1 q.2).card:ℝ):=by
    rw[bsgCommon_sum,bsgEdgeCount]
    exact sq_sum_le_card_mul_sum_sq
  have hZ:(Z.card:ℝ)=(A.card:ℝ)*B.card:=by simp[Z,Finset.card_product]
  have hLower:p^4*(A.card:ℝ)*B.card*(C.card:ℝ)^2/4≤∑q∈C×ˢC,((bsgCommonA Z E q.1 q.2).card:ℝ):=by
    apply le_of_mul_le_mul_left _ (show 0<(A.card:ℝ)*B.card by positivity)
    rw[hZ] at hCS
    have HH:=pow_le_pow_left₀ (show 0≤p^2*(A.card:ℝ)*B.card*C.card/2 by positivity) hMass 2
    nlinarith only[HH,hCS]
  let F(q:ι×ι):ℝ:=((bsgCommonA Z E q.1 q.2).card:ℝ)
  have hF:∀q∈C×ˢC,F q=((Ac q.1∩Ac q.2∩H).card:ℝ)*(Bc q.1∩Bc q.2).card:=by
    intro q hq
    have hq1: q.1∈C:=(Finset.mem_product.mp hq).1
    have hq2: q.2∈C:=(Finset.mem_product.mp hq).2
    have he:bsgCommonA Z E q.1 q.2=(Ac q.1∩Ac q.2∩H)×ˢ(Bc q.1∩Bc q.2):=by
      ext z
      simp only [bsgCommonA,Z,E,Finset.mem_filter,Finset.mem_product,Finset.mem_inter]
      constructor
      · rintro ⟨_,h1,h2⟩;exact ⟨⟨⟨h1.1.1,h2.1.1⟩,h1.1.2⟩,h1.2,h2.2⟩
      · rintro ⟨⟨⟨h1,h2⟩,hH⟩,hb1,hb2⟩
        exact ⟨⟨hAc _ hq1 h1,hBc _ hq1 hb1⟩,⟨⟨h1,hH⟩,hb1⟩,⟨⟨h2,hH⟩,hb2⟩⟩
    simp[F,he,Finset.card_product]
  by_contra hn
  push_neg at hn
  have hUpper:∑q∈C×ˢC,F q≤(A.card:ℝ)*B.card*(Bad.card:ℝ)+p^4*(A.card:ℝ)*B.card*(C.card:ℝ)^2/16:=by
    have hEach:∀q∈C×ˢC,F q≤(if q∈Bad then (A.card:ℝ)*B.card else 0)+p^4*(A.card:ℝ)*B.card/16:=by
      intro q hq
      have h1:((Ac q.1∩Ac q.2∩H).card:ℝ)≤A.card:=by
        exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left.trans Finset.inter_subset_left).trans (hAc _ (Finset.mem_product.mp hq).1))
      have h2:((Bc q.1∩Bc q.2).card:ℝ)≤B.card:=by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hBc _ (Finset.mem_product.mp hq).1))
      rw[hF q hq]
      by_cases hbad:q∈Bad
      · rw[if_pos hbad]
        exact (mul_le_mul h1 h2 (by positivity) ha.le).trans (le_add_of_nonneg_right (by positivity))
      · rw[if_neg hbad,zero_add]
        obtain ⟨q1,q2⟩:=q
        obtain ⟨hq1,hq2⟩:=Finset.mem_product.mp hq
        specialize hn q1 hq1 q2 hq2 hbad
        by_cases hn1:p^4*(A.card:ℝ)/16≤((Ac q1∩Ac q2∩abcRectHigh A C Ac p).card:ℝ)
        · have HH:=mul_le_mul h1 (hn hn1).le (by positivity) ha.le
          nlinarith only[HH]
        · have HH:=mul_le_mul (lt_of_not_ge hn1).le h2 (by positivity) (by positivity)
          nlinarith only[HH]
    refine (Finset.sum_le_sum hEach).trans ?_
    rw[Finset.sum_add_distrib,←Finset.sum_filter]
    simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
    have HH:((((C×ˢC).filter (fun q=>q∈Bad)).card:ℝ))≤Bad.card:=by exact_mod_cast Finset.card_le_card (show (C×ˢC).filter (fun q=>q∈Bad)⊆Bad from fun q hq=>(Finset.mem_filter.mp hq).2)
    nlinarith only[mul_le_mul_of_nonneg_right HH (show 0≤(A.card:ℝ)*B.card by positivity)]
  have H1:=mul_le_mul_of_nonneg_left hBad (show 0≤(A.card:ℝ)*B.card by positivity)
  have H2:0<p^4*(A.card:ℝ)*B.card*(C.card:ℝ)^2:=by positivity
  change p^4*(A.card:ℝ)*B.card*(C.card:ℝ)^2/4≤∑q∈C×ˢC,F q at hLower
  linarith only[hLower,hUpper,H1,H2]
end
end R532
