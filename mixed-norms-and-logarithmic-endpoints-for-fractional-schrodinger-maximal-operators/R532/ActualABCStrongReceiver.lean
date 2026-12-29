module
public import R532.ActualABCStrongPopular
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1700000

theorem abc_bad_direction_pairs {α β:Type*}(C:Finset α)(B:Finset β)(G:Finset ((α×α)×(β×β)))
    {θ e:ℝ}(hθ:0<θ)(hB:B.Nonempty)
    (hMiss:((((C×ˢC)×ˢ(B×ˢB))\G).card:ℝ)≤e*(C.card:ℝ)^2*(B.card:ℝ)^2):
    ∃Bad:Finset (α×α),(Bad.card:ℝ)≤e/θ*(C.card:ℝ)^2 ∧
      ∀c∈C,∀c'∈C,(c,c')∉Bad→
        (((B×ˢB).filter (fun w=>((c,c'),w)∉G)).card:ℝ)≤θ*(B.card:ℝ)^2:=by
  let F(q:α×α):ℝ:=((B×ˢB).filter (fun w=>(q,w)∉G)).card
  let Bad:=(C×ˢC).filter (fun q=>θ*(B.card:ℝ)^2<F q)
  have hbp:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hEq:∑q∈C×ˢC,F q=((((C×ˢC)×ˢ(B×ˢB))\G).card:ℝ):=by
    simp only[F,bsgCard_filter_real]
    rw[show ((C×ˢC)×ˢ(B×ˢB))\G=((C×ˢC)×ˢ(B×ˢB)).filter (fun p=>p∉G) by ext z;simp]
    rw[bsgCard_filter_real]
    conv_rhs => rw[Finset.sum_product]
  have hL:θ*(B.card:ℝ)^2*Bad.card≤∑q∈C×ˢC,F q:=by
    calc
      _=∑q∈Bad,θ*(B.card:ℝ)^2:=by simp[nsmul_eq_mul];ring
      _≤∑q∈Bad,F q:=Finset.sum_le_sum (fun q hq=>(Finset.mem_filter.mp hq).2.le)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by dsimp[F];positivity)
  refine ⟨Bad,?_,?_⟩
  · rw[show e/θ*(C.card:ℝ)^2=e*(C.card:ℝ)^2/θ by ring]
    apply (le_div_iff₀ hθ).2
    have H:=hL.trans (hEq ▸ hMiss)
    apply le_of_mul_le_mul_right _ (show 0<(B.card:ℝ)^2 by positivity)
    nlinarith only[H]
  · intro c hc c' hc' hn
    exact le_of_not_gt (fun h=>hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hc'⟩,h⟩))

/-- Direct strong ABC receiver using true large rectangles from asymmetric
BSG and the robust radial product family. All losses are explicit. -/
theorem abc_strong_from_rectangles {d p K θ e:ℝ}(hd:0<d)(hp:0<p)(hK:0<K)
    (hθ:θ=p^8/(512*K))(he:e/θ≤p^4/16)
    (A B C:Finset ℝ)(hA:A.Nonempty)(hB:B.Nonempty)(hC:C.Nonempty)
    (hSep:∀a∈A,∀b∈A,a≠b→d≤|a-b|)
    (Ac Bc:ℝ→Finset ℝ)(hAc:∀c∈C,Ac c⊆A)(hBc:∀c∈C,Bc c⊆B)
    (hAcard:∀c∈C,p*(A.card:ℝ)≤(Ac c).card)(hBcard:∀c∈C,p*(B.card:ℝ)≤(Bc c).card)
    (hSmall:∀c∈C,spN d (Ac c+abcDil c (Bc c))≤K*A.card)
    (G:Finset ((ℝ×ℝ)×(ℝ×ℝ)))
    (hMiss:((((C×ˢC)×ˢ(B×ˢB))\G).card:ℝ)≤e*(C.card:ℝ)^2*(B.card:ℝ)^2):
    ∃c∈C,∃c'∈C,∃b∈B,∃b'∈B,((c,c'),(b,b'))∈G∧
      ∃T⊆B,∃V⊆C,p^4*(B.card:ℝ)/16≤T.card∧θ*(C.card:ℝ)≤V.card∧
      spN d (abcDil (b'-b) V+abcDil c T+abcDil c' T)≤
        1344*(16*K/p^4)^2*A.card:=by
  have hθpos:0<θ:=by rw[hθ];positivity
  obtain ⟨Bad,hBad,hGood⟩:=abc_bad_direction_pairs C B G hθpos hB hMiss
  have hBnd:(Bad.card:ℝ)≤p^4*(C.card:ℝ)^2/16:=
    hBad.trans (by nlinarith only[mul_le_mul_of_nonneg_right he (sq_nonneg (C.card:ℝ))])
  obtain ⟨c,hc,c',hc',hbad,hAl,hBl⟩:=abcRect_pair_select A B C hA hB hC Ac Bc hp hAc hBc hAcard hBcard Bad hBnd
  let A₀:=Ac c∩Ac c'∩abcRectHigh A C Ac p
  let T:=Bc c∩Bc c'
  have hA₀:A₀⊆A:=(Finset.inter_subset_left.trans Finset.inter_subset_left).trans (hAc c hc)
  have hAp:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hApos:0<(A₀.card:ℝ):=(by positivity:0<p^4*(A.card:ℝ)/16).trans_le hAl
  have hAne:A₀.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hApos)
  have hT:T⊆B:=Finset.inter_subset_left.trans (hBc c hc)
  have hSep₀:∀a∈A₀,∀b∈A₀,a≠b→d≤|a-b|:=fun a ha b hb hne=>hSep a (hA₀ ha) b (hA₀ hb) hne
  have hInj:Set.InjOn (spFloor d) (↑A₀:Set ℝ):=by simpa only[add_zero] using abc_shift_floor_inj hd A₀ hSep₀ 0
  let K₀:=16*K/p^4
  have hK₀:0<K₀:=by dsimp[K₀];positivity
  have hSmall₀:K*(A.card:ℝ)≤K₀*A₀.card:=by
    apply (le_of_mul_le_mul_right ?_ (show 0<p^4 by positivity))
    have H:=mul_le_mul_of_nonneg_left hAl (show 0≤16*K by positivity)
    have he:K₀*(A₀.card:ℝ)*p^4=16*K*A₀.card:=by dsimp[K₀];field_simp
    rw[he];nlinarith only[H]
  have hs(c:ℝ)(hc:c∈C)(hAs:A₀⊆Ac c)(hTs:T⊆Bc c):spN d (A₀+abcDil c T)≤K₀*A₀.card:=by
    have he:A₀+abcDil c T⊆Ac c+abcDil c (Bc c):=Finset.add_subset_add hAs (Finset.image_subset_image hTs)
    have HH:spN d (A₀+abcDil c T) ≤ spN d (Ac c+abcDil c (Bc c)):=by unfold spN spGrid;exact_mod_cast Finset.card_le_card (Finset.image_subset_image (f:=spFloor d) he)
    exact HH.trans ((hSmall c hc).trans hSmall₀)
  obtain ⟨X,hX,hXhalf,hGrowth⟩:=abc_metric_large_plunnecke d A₀ (abcDil c T) (abcDil c' T) hAne hInj hK₀.le
      (hs c hc (Finset.inter_subset_left.trans Finset.inter_subset_left) Finset.inter_subset_left)
      (hs c' hc' (Finset.inter_subset_left.trans Finset.inter_subset_right) Finset.inter_subset_right)
  have hXHi:X⊆abcRectHigh A C Ac p:=hX.trans Finset.inter_subset_right
  have hXCard:p^4*(A.card:ℝ)/32≤X.card:=by linarith only[hAl,hXhalf]
  have hXp:0<(X.card:ℝ):=(by positivity:0<p^4*(A.card:ℝ)/32).trans_le hXCard
  have hXne:X.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hXp)
  have hSepX:∀a∈X,∀b∈X,a≠b→d≤|a-b|:=fun a ha b hb hne=>hSep₀ a (hX ha) b (hX hb) hne
  let E:=(B×ˢB).filter (fun w=>((c,c'),w)∉G)
  have hE:(E.card:ℝ)≤θ*(B.card:ℝ)^2:=hGood c hc c' hc' hbad
  have hTot:=abc_strong_collisions_total hd hK hp A X B C hA hB hC Ac Bc hAc hBc hBcard hXHi hXCard hSepX hSmall
  have hTot':4*θ*(X.card:ℝ)*(B.card:ℝ)^2*C.card≤
      ∑b∈B,∑b'∈B,∑a∈X,((abcGoodC d X C a b b').card:ℝ):=by rw[hθ];convert hTot using 1;ring
  obtain ⟨b,hb,b',hb',hbg,a,ha,hV⟩:=abc_strong_popular hθpos X B C hXne hB hC hTot' E hE
  have hG:((c,c'),(b,b'))∈G:=by
    by_contra hn
    exact hbg (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,hn⟩)
  let V:=abcGoodC d X C a b b'
  let Z:=abcDil (b'-b) V+abcDil c T+abcDil c' T
  let Y:=X+abcDil c T+abcDil c' T
  have hNear:∀z∈Z,∃y∈Y,|z+a-y|≤d:=by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨t,ht,w,hw,rfl⟩:=Finset.mem_add.mp hu
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨_,x,hx,hEq⟩:=Finset.mem_filter.mp hk
    have HH:=abc_same_floor_close hd hEq
    refine ⟨x+w+v,Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨x,hx,w,hw,rfl⟩,v,hv,rfl⟩,?_⟩
    rw[show (b'-b)*k+w+v+a-(x+w+v)=-(x+k*b-(a+k*b')) by ring,abs_neg]
    exact HH.le
  have hNearB:=abc_near_translate_bound hd Z Y hNear
  have hXle: (X.card:ℝ)≤A.card:=by exact_mod_cast Finset.card_le_card (hX.trans hA₀)
  refine ⟨c,hc,c',hc',b,hb,b',hb',hG,T,hT,V,Finset.filter_subset _ _,hBl,hV,?_⟩
  exact hNearB.trans ((mul_le_mul_of_nonneg_left hGrowth (by norm_num)).trans (by nlinarith only[mul_le_mul_of_nonneg_left hXle (show 0≤1344*K₀^2 by positivity)]))
end
end R532
