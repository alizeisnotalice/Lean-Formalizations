module
public import R532.ActualABCCollision

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def abcDil (c:ℝ)(B:Finset ℝ):Finset ℝ := B.image fun b=>c*b

def abcGoodC (d:ℝ)(X C:Finset ℝ)(a b b':ℝ):Finset ℝ :=
  C.filter fun c => ∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')

theorem abc_projection_bins (d c:ℝ)(X B:Finset ℝ) :
    (X×ˢB).image (fun p=>spFloor d (p.1+c*p.2))=spGrid d (X+abcDil c B) := by
  ext j
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hp
    exact Finset.mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨a,ha,c*b,Finset.mem_image_of_mem _ hb,rfl⟩,rfl⟩
  · rintro h
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨a,ha,v,hv,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

/-- Count the full original collision relation with an injective
reparametrization that forgets the first x only after the fixed-bin
translated grid map is shown injective. -/
theorem abc_collision_difference_bound {d:ℝ}(hd:0<d)(X B:Finset ℝ)
    (hSep:∀a∈X,∀b∈X,a≠b→d≤|a-b|)(c:ℝ):
    ((abcCollision (X×ˢB) (fun p=>spFloor d (p.1+c*p.2))).card:ℝ)
      ≤ ∑b∈B,∑b'∈B,((X.filter fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')).card:ℝ) := by
  let S := abcCollision (X×ˢB) (fun p=>spFloor d (p.1+c*p.2))
  let R (q:ℝ×ℝ) := X.filter fun a=>∃x∈X,spFloor d (x+c*q.1)=spFloor d (a+c*q.2)
  let T := (B×ˢB).biUnion (fun q=>(R q).image (fun a=>(q,a)))
  let f : (ℝ×ℝ)×(ℝ×ℝ)→(ℝ×ℝ)×ℝ:=fun p=>((p.1.2,p.2.2),p.2.1)
  have hMap : ∀p∈S,f p∈T := by
    intro p hp
    obtain ⟨hpair,he⟩:=Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hpair
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp h1
    obtain ⟨ha',hb'⟩:=Finset.mem_product.mp h2
    exact Finset.mem_biUnion.mpr ⟨(p.1.2,p.2.2),Finset.mem_product.mpr ⟨hb,hb'⟩,Finset.mem_image.mpr
      ⟨p.2.1,Finset.mem_filter.mpr ⟨ha',p.1.1,ha,he⟩,rfl⟩⟩
  have hInject : Set.InjOn f (↑S:Set ((ℝ×ℝ)×(ℝ×ℝ))) := by
    rintro ⟨⟨x,b⟩,a,b'⟩ hp ⟨⟨y,e⟩,u,e'⟩ hq he
    change ((b,b'),a)=((e,e'),u) at he
    injection he with h1 h2
    injection h1 with h3 h4
    subst e;subst e';subst u
    have hp':( (x,b),(a,b'))∈S := hp
    have hq':( (y,b),(a,b'))∈S := hq
    obtain ⟨hpx,hpe⟩:=Finset.mem_filter.mp hp'
    obtain ⟨hqx,hqe⟩:=Finset.mem_filter.mp hq'
    have hx:= (Finset.mem_product.mp (Finset.mem_product.mp hpx).1).1
    have hy:= (Finset.mem_product.mp (Finset.mem_product.mp hqx).1).1
    have hxy: x=y := abc_shift_floor_inj hd X hSep (c*b) hx hy (hpe.trans hqe.symm)
    subst y; rfl
  have hST : S.card≤T.card := Finset.card_le_card_of_injOn f hMap hInject
  have hDis : (↑(B×ˢB) : Set (ℝ×ℝ)).PairwiseDisjoint (fun q=>(R q).image (fun a=>(q,a))) := by
    intro q hq q' hq' hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨a,ha,e⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,e'⟩:=Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (e.trans e'.symm))
  have hT : T.card = ∑q∈B×ˢB,(R q).card := by
    rw [show T=(B×ˢB).biUnion (fun q=>(R q).image (fun a=>(q,a))) from rfl,Finset.card_biUnion hDis]
    apply Finset.sum_congr rfl
    intro q hq
    exact Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)
  have hh:(S.card:ℝ)≤T.card:=by exact_mod_cast hST
  rw [hT,Nat.cast_sum,Finset.sum_product] at hh
  exact hh

/-- Average collision transfer across all original c and b-pairs. -/
theorem abc_difference_total {d K:ℝ}(hd:0<d)(hK:0<K)(A X B C:Finset ℝ)
    (hX:X⊆A)(hA:A.Nonempty)(hhalf:(A.card:ℝ)/2≤X.card)
    (hSep:∀a∈X,∀b∈X,a≠b→d≤|a-b|)
    (hSmall:∀c∈C,spN d (A+abcDil c B)≤K*A.card):
    ((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(2*K)
      ≤ ∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ) := by
  let F(c:ℝ):=∑b∈B,∑b'∈B,((X.filter fun a=>∃x∈X,spFloor d (x+c*b)=spFloor d (a+c*b')).card:ℝ)
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hx : 0 < (X.card:ℝ) := by linarith
  have hF(c:ℝ)(hc:c∈C) : ((X.card:ℝ)*(B.card:ℝ)^2)/(2*K) ≤ F c := by
    have hN := abc_collision_square (X×ˢB) (fun p=>spFloor d (p.1+c*p.2))
    rw [Finset.card_product,Nat.cast_mul,abc_projection_bins] at hN
    let D := (abcCollision (X×ˢB) (fun p=>spFloor d (p.1+c*p.2))).card
    have hSub : X+abcDil c B⊆A+abcDil c B := Finset.add_subset_add_right hX
    have hSmallX : ((spGrid d (X+abcDil c B)).card:ℝ)≤K*A.card := by
      have hSub' : spGrid d (X+abcDil c B)⊆spGrid d (A+abcDil c B) := Finset.image_subset_image hSub
      have hC : ((spGrid d (X+abcDil c B)).card:ℝ) ≤ ((spGrid d (A+abcDil c B)).card:ℝ) := by exact_mod_cast Finset.card_le_card hSub'
      exact hC.trans (hSmall c hc)
    have hN' : ((X.card:ℝ)*B.card)^2 ≤ K*A.card*D :=
      hN.trans (mul_le_mul_of_nonneg_right hSmallX (Nat.cast_nonneg _))
    have hD : (D:ℝ)≤F c := abc_collision_difference_bound hd X B hSep c
    have hBnd : ((X.card:ℝ)*B.card)^2 ≤ 2*K*X.card*D := by
      have h1 : K*(A.card:ℝ) ≤ 2*K*X.card := by nlinarith only [mul_le_mul_of_nonneg_left (show (A.card:ℝ)≤2*X.card by linarith) hK.le]
      exact hN'.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
    apply le_trans _ hD
    apply (div_le_iff₀ (by positivity : 0<2*K)).2
    apply le_of_mul_le_mul_right _ hx
    nlinarith only [hBnd]
  have hSum:=Finset.sum_le_sum (fun c hc=>hF c hc)
  simp only [Finset.sum_const,nsmul_eq_mul] at hSum
  have hEq:∑c∈C,F c=∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ):=by
    unfold F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b' hb'
    simp only [abcGoodC,bsgCard_filter_real]
    rw [Finset.sum_comm]
  rw [hEq] at hSum
  linarith only [hSum,show ((X.card:ℝ)*(B.card:ℝ)^2*C.card)/(2*K)=(C.card:ℝ)*((X.card:ℝ)*(B.card:ℝ)^2/(2*K)) by ring]

end
end R532
