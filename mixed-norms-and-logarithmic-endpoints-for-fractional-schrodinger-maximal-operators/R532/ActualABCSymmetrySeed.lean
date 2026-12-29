module
public import R532.ActualABCSymmetry

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1200000

/-- Every actual collision of a restricted original rectangular graph
has an injective encoding in a genuine symmetry fiber of A. -/
theorem abc_restricted_collision_sym (A B:Finset ℤ)(R:Finset (ℤ×ℤ))(hR:R⊆A×ˢB):
    ((abcCollision R (fun p=>p.1+p.2)).card:ℝ)≤
      ∑q∈B×ˢB,((abcSymFiber A (q.1-q.2)).card:ℝ):=by
  let S:=abcCollision R (fun p=>p.1+p.2)
  let T:=(B×ˢB).biUnion (fun q=>(abcSymFiber A (q.1-q.2)).image (fun a=>(q,a)))
  let f:((ℤ×ℤ)×(ℤ×ℤ))→(ℤ×ℤ)×ℤ:=fun p=>((p.1.2,p.2.2),p.1.1)
  have hMap:∀p∈S,f p∈T:=by
    intro p hp
    obtain ⟨hPair,he⟩:=Finset.mem_filter.mp hp
    have h1:=Finset.mem_product.mp (hR (Finset.mem_product.mp hPair).1)
    have h2:=Finset.mem_product.mp (hR (Finset.mem_product.mp hPair).2)
    refine Finset.mem_biUnion.mpr ⟨(p.1.2,p.2.2),Finset.mem_product.mpr ⟨h1.2,h2.2⟩,
        Finset.mem_image.mpr ⟨p.1.1,?_,rfl⟩⟩
    simp only [abcSymFiber,Finset.mem_filter]
    refine ⟨h1.1,?_⟩
    change p.1.1+p.1.2=p.2.1+p.2.2 at he
    have hval:p.1.1+(p.1.2-p.2.2)=p.2.1:=by omega
    rw[hval];exact h2.1
  have hInj:Set.InjOn f (↑S:Set ((ℤ×ℤ)×(ℤ×ℤ))) := by
    rintro ⟨⟨a,b⟩,a',b'⟩ hp ⟨⟨x,y⟩,x',y'⟩ hq he
    change ((b,b'),a)=((y,y'),x) at he
    injection he with h1 h2
    injection h1 with h3 h4
    subst y;subst y';subst x
    have hp':((a,b),(a',b'))∈S:=hp
    have hq':((a,b),(x',b'))∈S:=hq
    have hpe:= (Finset.mem_filter.mp hp').2
    have hqe:= (Finset.mem_filter.mp hq').2
    change a+b=a'+b' at hpe
    change a+b=x'+b' at hqe
    have hxx:a'=x':=by omega
    subst x';rfl
  have hST:S.card≤T.card:=Finset.card_le_card_of_injOn f hMap hInj
  have hDis:(↑(B×ˢB):Set (ℤ×ℤ)).PairwiseDisjoint
      (fun q=>(abcSymFiber A (q.1-q.2)).image (fun a=>(q,a))) :=by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,e⟩:=Finset.mem_image.mp hz
    obtain ⟨b,hb,e'⟩:=Finset.mem_image.mp hz'
    exact hne (congrArg Prod.fst (e.trans e'.symm))
  have hT:T.card=∑q∈B×ˢB,(abcSymFiber A (q.1-q.2)).card:=by
    unfold T
    rw[Finset.card_biUnion hDis]
    apply Finset.sum_congr rfl
    intro q hq
    exact Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)
  rw[hT] at hST
  exact_mod_cast hST

/-- Actual initial popular-difference graph for asymmetric BSG. The
density is d²/(2K) without an assumption comparing |A| and |B|. -/
theorem abc_restricted_sym_seed (A B:Finset ℤ)(hA:A.Nonempty)(hB:B.Nonempty)
    (R:Finset (ℤ×ℤ))(hR:R⊆A×ˢB){d K:ℝ}(hd:0<d)(hK:0<K)
    (hDense:d*(A.card:ℝ)*B.card≤R.card)
    (hSmall:((R.image (fun p=>p.1+p.2)).card:ℝ)≤K*A.card):
    ∃E⊆B×ˢB,(d^2/(2*K))*(B.card:ℝ)^2≤(E.card:ℝ) ∧
      ∀p∈E,p.1-p.2∈abcSym A (d^2/(2*K)):=by
  let τ:=d^2/(2*K)
  let E:Finset (ℤ×ℤ):=(B×ˢB).filter (fun p=>τ*(A.card:ℝ)≤((abcSymFiber A (p.1-p.2)).card:ℝ))
  have ha:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hτ:0<τ:=by dsimp[τ];positivity
  have hCS:=abc_collision_square R (fun p=>p.1+p.2)
  have hColl:=abc_restricted_collision_sym A B R hR
  let M:=∑q∈B×ˢB,((abcSymFiber A (q.1-q.2)).card:ℝ)
  have hL:2*τ*(A.card:ℝ)*(B.card:ℝ)^2≤M:=by
    have hD:=pow_le_pow_left₀ (by positivity : 0≤d*(A.card:ℝ)*B.card) hDense 2
    have hUp:((R.card:ℝ))^2≤K*(A.card:ℝ)*M:=hCS.trans
      (mul_le_mul hSmall hColl (Nat.cast_nonneg _) (by positivity))
    have hL':d^2*(A.card:ℝ)^2*(B.card:ℝ)^2≤K*(A.card:ℝ)*M:=by nlinarith only [hD,hUp]
    apply le_of_mul_le_mul_right _ (mul_pos hK ha)
    dsimp[τ]
    have hEq:2*(d^2/(2*K))*(A.card:ℝ)*(B.card:ℝ)^2*(K*A.card)
      =d^2*(A.card:ℝ)^2*(B.card:ℝ)^2:=by field_simp [hK.ne']
    rw[hEq]
    nlinarith only [hL']
  have hUp:M≤(A.card:ℝ)*E.card+τ*(A.card:ℝ)*(B.card:ℝ)^2:=by
    have hEach:∀p∈B×ˢB,((abcSymFiber A (p.1-p.2)).card:ℝ)≤
      (if p∈E then (A.card:ℝ) else 0)+τ*(A.card:ℝ):=by
      intro p hp
      by_cases he:p∈E
      · rw[if_pos he]
        have H:((abcSymFiber A (p.1-p.2)).card:ℝ)≤A.card:=by exact_mod_cast abcSymFiber_le A (p.1-p.2)
        linarith only [H,show 0≤τ*(A.card:ℝ) by positivity]
      · rw[if_neg he,zero_add]
        exact (lt_of_not_ge (fun h=>he (Finset.mem_filter.mpr ⟨hp,h⟩))).le
    refine (Finset.sum_le_sum hEach).trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.sum_filter,show (B×ˢB).filter (fun p=>p∈E)=E by
      ext p;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩]
    simp [nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
    ring
  refine ⟨E,Finset.filter_subset _ _,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ha
    change (A.card:ℝ)*(τ*(B.card:ℝ)^2)≤_
    linarith only [hUp,hL]
  · intro p hp
    exact abcSym_mem_of_fiber A hA hτ _ (Finset.mem_filter.mp hp).2

end
end R532
