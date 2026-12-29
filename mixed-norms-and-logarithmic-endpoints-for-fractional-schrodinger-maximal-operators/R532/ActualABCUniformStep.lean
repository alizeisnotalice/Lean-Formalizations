module
public import R532.ActualABCDyadicFibers

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1500000
variable {G:Type*}[AddCommGroup G]

/-- Retaining actual entire difference fibers gives a dense uniform graph
and a new popular-symmetry set without any balance of the cardinalities. -/
theorem abc_uniform_step (A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hτ1:τ≤1)(hSym:B⊆abcSym A τ):
    ∃F⊆B×ˢB, F.Nonempty ∧
      (τ^2/2)/(Nat.log 2 B.card+1:ℕ)*(B.card:ℝ)^2≤F.card ∧
      abcDiffImage F⊆abcSym A (τ^2/2) ∧
      ∀z∈abcDiffImage F,(F.card:ℝ)/(2*(abcDiffImage F).card)≤(abcDiffFiber F z).card:=by
  obtain ⟨E,hE,hEd,hEs⟩:=abcSym_difference_graph A B hA hB hτ hτ1 hSym
  have hBpos:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hEn:E.Nonempty:=Finset.card_pos.mp (by exact_mod_cast ((by positivity:0<(τ^2/2)*(B.card:ℝ)^2).trans_le hEd))
  obtain ⟨F,hFE,hFd,hFn,hFu⟩:=abc_diff_dyadic_uniform B E hE hEn
  refine ⟨F,hFE.trans hE,hFn,?_,?_,hFu⟩
  · calc
      _=(τ^2/2*(B.card:ℝ)^2)/(Nat.log 2 B.card+1:ℕ):=by ring
      _≤(E.card:ℝ)/(Nat.log 2 B.card+1:ℕ):=div_le_div_of_nonneg_right hEd (by positivity)
      _≤_:=hFd
  · intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    exact hEs p (hFE hp)

/-- Cardinality growth from a dense graph follows by the injection in each
literal fiber. This bound applies to the initial seed as well. -/
theorem abc_diff_image_lower (B:Finset G)(hB:B.Nonempty)(F:Finset (G×G))
    (hF:F⊆B×ˢB){d:ℝ}(hd:d*(B.card:ℝ)^2≤F.card):
    d*(B.card:ℝ)≤(abcDiffImage F).card:=by
  have hBpos:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hS:(F.card:ℝ)≤((abcDiffImage F).card:ℝ)*B.card:=by
    rw[←abcDiffFiber_sum F]
    calc
      _≤∑z∈abcDiffImage F,(B.card:ℝ):=Finset.sum_le_sum (fun z hz=>by exact_mod_cast abcDiffFiber_bound B F hF z)
      _=_:=by simp[nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ hBpos
  calc
    _=d*(B.card:ℝ)^2:=by ring
    _≤_:=hd.trans hS

theorem abc_diff_image_nonempty (F:Finset (G×G))(hF:F.Nonempty):(abcDiffImage F).Nonempty:=by
  obtain ⟨p,hp⟩:=hF
  exact ⟨p.1-p.2,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩

/-- Back-propagation through the actual uniform fibers: a translate of H
covering a proportion q of the difference image covers a proportion dq/2
of the parent. No abstract approximate-group data is assumed. -/
theorem abc_uniform_back (B H:Finset G)(hB:B.Nonempty)(F:Finset (G×G))(hF:F⊆B×ˢB)
    (hFn:F.Nonempty){d q:ℝ}(hd:0≤d)(hq:0≤q)
    (hDense:d*(B.card:ℝ)^2≤F.card)
    (hUniform:∀z∈abcDiffImage F,(F.card:ℝ)/(2*(abcDiffImage F).card)≤(abcDiffFiber F z).card)
    (x:G)(hCover:q*((abcDiffImage F).card:ℝ)≤((abcDiffImage F∩(H+{x})).card:ℝ)):
    ∃y:G,d*q*(B.card:ℝ)/2≤((B∩(H+{y})).card:ℝ):=by
  let D:=abcDiffImage F
  let F':=F.filter (fun p=>p.1-p.2∈H+{x})
  have hDpos:0<(D.card:ℝ):=by exact_mod_cast (abc_diff_image_nonempty F hFn).card_pos
  have hI:abcDiffImage F'=D∩(H+{x}):=by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,rfl⟩,(Finset.mem_filter.mp hp).2⟩
    · intro hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(Finset.mem_inter.mp hz).2⟩,rfl⟩
  have hFib:∀z∈D∩(H+{x}),abcDiffFiber F' z=abcDiffFiber F z:=by
    intro z hz
    ext p
    simp only [abcDiffFiber,F',Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,_⟩,he⟩;exact ⟨hp,he⟩
    · rintro ⟨hp,he⟩;exact ⟨⟨hp,he.symm ▸ (Finset.mem_inter.mp hz).2⟩,he⟩
  have hFl:q*(F.card:ℝ)/2≤F'.card:=by
    rw[←abcDiffFiber_sum F',hI]
    have hLower:=Finset.sum_le_sum (s:=D∩(H+{x})) (f:=fun _=>(F.card:ℝ)/(2*D.card))
      (g:=fun z=>((abcDiffFiber F' z).card:ℝ)) (fun z hz=>by rw[hFib z hz];exact hUniform z (Finset.mem_inter.mp hz).1)
    simp only[Finset.sum_const,nsmul_eq_mul] at hLower
    apply le_trans _ hLower
    rw[←mul_div_assoc]
    apply (le_div_iff₀ (by positivity:0<2*(D.card:ℝ))).2
    have ha:=mul_le_mul_of_nonneg_right hCover (show 0≤(F.card:ℝ) by positivity)
    nlinarith only[ha]
  let Nb(b:G):Finset (G×G):=F'.filter (fun p=>p.2=b)
  have hS:(F'.card:ℝ)=∑b∈B,((Nb b).card:ℝ):=by
    have H:=Finset.card_biUnion (s:=B) (t:=Nb)
      (by intro i hi j hj hne;apply Finset.disjoint_left.mpr;intro p hp hq;exact hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
    have he:B.biUnion Nb=F':=by
      ext p;constructor
      · intro hp;obtain ⟨b,hb,hp⟩:=Finset.mem_biUnion.mp hp;exact (Finset.mem_filter.mp hp).1
      · intro hp
        exact Finset.mem_biUnion.mpr ⟨p.2,(Finset.mem_product.mp (hF (Finset.mem_filter.mp hp).1)).2,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    rw[he] at H
    exact_mod_cast H
  have hbpos:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hEx:∃b∈B,(F'.card:ℝ)/B.card≤(Nb b).card:=by
    by_contra hn
    push_neg at hn
    have H:=Finset.sum_lt_sum_of_nonempty hB hn
    simp only[Finset.sum_const,nsmul_eq_mul,←hS] at H
    have he:(B.card:ℝ)*((F'.card:ℝ)/B.card)=F'.card:=by field_simp
    rw[he] at H
    exact lt_irrefl _ H
  obtain ⟨b,hb,hbl⟩:=hEx
  have hInj:Set.InjOn Prod.fst (↑(Nb b):Set (G×G)):=by
    intro p hp q hq he
    exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hSub:(Nb b).image Prod.fst⊆B∩(H+{x+b}):=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨hp',hpb⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpF,hpH⟩:=Finset.mem_filter.mp hp'
    have hpB: p∈B×ˢB:=hF hpF
    refine Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hpB).1,?_⟩
    obtain ⟨u,hu,v,hv,he⟩:=Finset.mem_add.mp hpH
    have hv':v=x:=Finset.mem_singleton.mp hv
    apply Finset.mem_add.mpr
    refine ⟨u,hu,x+b,Finset.mem_singleton_self _,?_⟩
    rw[hv',hpb] at he
    rw[←add_assoc,he,sub_add_cancel]
  have hCard:((Nb b).card:ℝ)≤((B∩(H+{x+b})).card:ℝ):=by
    exact_mod_cast (show (Nb b).card≤(B∩(H+{x+b})).card by rw[←Finset.card_image_of_injOn hInj];exact Finset.card_le_card hSub)
  refine ⟨x+b,le_trans ?_ (hbl.trans hCard)⟩
  apply (le_div_iff₀ hbpos).2
  have hD:=mul_le_mul_of_nonneg_left hDense hq
  nlinarith only[hD,hFl]
end
end R532
