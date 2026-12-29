module
public import R532.ActualABCStrongRectangles
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 2000000

theorem abc_strong_collisions_total {d K p:ℝ}(hd:0<d)(hK:0<K)(hp:0<p)
    (A X B C:Finset ℝ)(hA:A.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)
    (Ac Bc:ℝ→Finset ℝ)(hAc:∀c∈C,Ac c⊆A)(hBc:∀c∈C,Bc c⊆B)
    (hBcard:∀c∈C,p*(B.card:ℝ)≤(Bc c).card)
    (hX:X⊆abcRectHigh A C Ac p)(hXcard:p^4*(A.card:ℝ)/32≤X.card)
    (hSep:∀a∈X,∀b∈X,a≠b→d≤|a-b|)
    (hSmall:∀c∈C,spN d (Ac c+abcDil c (Bc c))≤K*A.card):
    (p^8/(128*K))*(X.card:ℝ)*(B.card:ℝ)^2*C.card≤
      ∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ):=by
  let F(c:ℝ):=∑b∈B,∑b'∈B,((X.filter fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')).card:ℝ)
  let Xc(c:ℝ):=X∩Ac c
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hb:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hc:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
  have hx:0<(X.card:ℝ):=(by positivity:0<p^4*(A.card:ℝ)/32).trans_le hXcard
  have hMass:p*(X.card:ℝ)*C.card/2≤∑c∈C,((Xc c).card:ℝ):=by
    have hA:∀a∈X,p*(C.card:ℝ)/2≤((C.filter (fun c=>a∈Ac c)).card:ℝ):=fun a ha=>(Finset.mem_filter.mp (hX ha)).2
    have H:=Finset.sum_le_sum hA
    simp only[Finset.sum_const,nsmul_eq_mul,bsgCard_filter_real] at H
    rw[Finset.sum_comm] at H
    have he:∀c,(∑a∈X,if a∈Ac c then (1:ℝ) else 0)=((Xc c).card:ℝ):=by
      intro c
      rw[←bsgCard_filter_real]
      have he:X.filter (fun a=>a∈Ac c)=Xc c:=by ext a;simp only[Xc,Finset.mem_filter,Finset.mem_inter]
      rw[he]
    simp_rw[he] at H
    nlinarith only[H]
  have hF:∀c∈C, (p*(B.card:ℝ))^2*((Xc c).card:ℝ)^2≤K*(A.card:ℝ)*F c:=by
    intro c hcm
    have hN:=abc_collision_square (Xc c×ˢBc c) (fun r=>spFloor d (r.1+c*r.2))
    rw[Finset.card_product,Nat.cast_mul,abc_projection_bins] at hN
    let D:= (abcCollision (Xc c×ˢBc c) (fun r=>spFloor d (r.1+c*r.2))).card
    have hSub:Xc c+abcDil c (Bc c)⊆Ac c+abcDil c (Bc c):=Finset.add_subset_add_right Finset.inter_subset_right
    have hS:((spGrid d (Xc c+abcDil c (Bc c))).card:ℝ)≤K*A.card:=
      ((by unfold spN spGrid;exact_mod_cast Finset.card_le_card (Finset.image_subset_image (f:=spFloor d) hSub)) :((spGrid d (Xc c+abcDil c (Bc c))).card:ℝ) ≤ spN d (Ac c+abcDil c (Bc c))).trans (hSmall c hcm)
    have hN':(((Xc c).card:ℝ)*(Bc c).card)^2≤K*A.card*D:=hN.trans (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _))
    have hD:(D:ℝ)≤F c:=by
      have hs:∀a∈Xc c,∀b∈Xc c,a≠b→d≤|a-b|:=fun a ha b hb hne=>hSep a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hne
      refine (abc_collision_difference_bound hd (Xc c) (Bc c) hs c).trans ?_
      have hEach:∀b,∀b',(( (Xc c).filter (fun a=>∃x∈Xc c,spFloor d (x+c*b)=spFloor d (a+c*b'))).card:ℝ)
          ≤((X.filter (fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b'))).card:ℝ):=by
        intro b b'
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ha,⟨x,hx,he⟩⟩:=Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp ha).1,x,(Finset.mem_inter.mp hx).1,he⟩
      calc
        _≤∑b∈Bc c,∑b'∈Bc c,((X.filter fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')).card:ℝ):=
          Finset.sum_le_sum (fun b hb=>Finset.sum_le_sum (fun b' hb'=>hEach b b'))
        _≤∑b∈Bc c,∑b'∈B,((X.filter fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')).card:ℝ):=
          Finset.sum_le_sum (fun b hb=>Finset.sum_le_sum_of_subset_of_nonneg (hBc c hcm) (fun _ _ _=>by positivity))
        _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (hBc c hcm) (fun _ _ _=>Finset.sum_nonneg (fun _ _=>by positivity))
    have hB2:=pow_le_pow_left₀ (show 0≤p*(B.card:ℝ) by positivity) (hBcard c hcm) 2
    refine (mul_le_mul_of_nonneg_right hB2 (sq_nonneg ((Xc c).card:ℝ))).trans ?_
    rw[mul_comm,pow_two,pow_two]
    have HH:=mul_le_mul_of_nonneg_left hD (show 0≤K*(A.card:ℝ) by positivity)
    nlinarith only[hN',HH]
  have hCS:(∑c∈C,((Xc c).card:ℝ))^2≤(C.card:ℝ)*∑c∈C,((Xc c).card:ℝ)^2:=sq_sum_le_card_mul_sum_sq
  have hS:p^2*(X.card:ℝ)^2*C.card/4≤∑c∈C,((Xc c).card:ℝ)^2:=by
    have H:=pow_le_pow_left₀ (show 0≤p*(X.card:ℝ)*C.card/2 by positivity) hMass 2
    apply le_of_mul_le_mul_right _ hc
    nlinarith only[H,hCS]
  have hTot:=Finset.sum_le_sum hF
  rw[←Finset.mul_sum,←Finset.mul_sum] at hTot
  have hLow:(p^8/(128*K))*(X.card:ℝ)*(B.card:ℝ)^2*C.card≤∑c∈C,F c:=by
    apply le_of_mul_le_mul_left _ (show 0<K*(A.card:ℝ) by positivity)
    have H:=mul_le_mul_of_nonneg_left hS (show 0≤(p*(B.card:ℝ))^2 by positivity)
    have HH:=mul_le_mul_of_nonneg_right hXcard (show 0≤p^4*(X.card:ℝ)*(B.card:ℝ)^2*C.card/4 by positivity)
    have he:(K*(A.card:ℝ))*((p^8/(128*K))*(X.card:ℝ)*(B.card:ℝ)^2*C.card)=
      p^8*(A.card:ℝ)*(X.card:ℝ)*(B.card:ℝ)^2*C.card/128:=by field_simp
    rw[he]
    nlinarith only[H,HH,hTot]
  have hEq:∑c∈C,F c=∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ):=by
    unfold F
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b' hb'
    simp only[abcGoodC,bsgCard_filter_real]
    rw[Finset.sum_comm]
  exact hLow.trans_eq hEq
end
end R532
