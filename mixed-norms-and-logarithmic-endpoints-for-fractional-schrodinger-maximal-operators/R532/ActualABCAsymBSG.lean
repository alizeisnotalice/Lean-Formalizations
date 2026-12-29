module
public import R532.ActualABCChainSelect
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1800000

theorem abc_translate_add_bound {G:Type*}[AddCommGroup G](P B' T U:Finset G)(x:G)
    (hP:P⊆T+(U-U))(hB:B'⊆U+{x}):
    ((P+B').card:ℝ)≤(T.card:ℝ)*(U+U-U).card:=by
  have hSub:P+B'⊆(T+(U+U-U))+{x}:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨t,ht,w,hw,he⟩:=Finset.mem_add.mp (hP ha)
    obtain ⟨p,hp,q,hq,heW⟩:=Finset.mem_sub.mp hw
    obtain ⟨r,hr,x',hx',heB⟩:=Finset.mem_add.mp (hB hb)
    rw[Finset.mem_singleton.mp hx'] at heB
    refine Finset.mem_add.mpr ⟨t+(p+r-q),Finset.mem_add.mpr ⟨t,ht,p+r-q,Finset.mem_sub.mpr ⟨p+r,Finset.mem_add.mpr ⟨p,hp,r,hr,rfl⟩,q,hq,rfl⟩,rfl⟩,x,Finset.mem_singleton_self _,?_⟩
    rw[←he,←heW,←heB]
    abel
  calc
    _≤(((T+(U+U-U))+{x}).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _=((T+(U+U-U)).card:ℝ):=by simp
    _≤_:=by exact_mod_cast (Finset.card_add_le (s:=T) (t:=U+U-U))

/-- Genuine asymmetric restricted-sum theorem. The growth parameter L
can be made any small inverse power of δ by taking J large. No balance
between A and B enters the conclusion. The finite log restriction and
terminal size bound are elementary scalar premises, not sumset bounds. -/
theorem abc_asym_bsg_seed {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (E:Finset (G×G))(hE:E⊆B×ˢB){τ ν L:ℝ}
    (hτ0:0<τ)(hτ:τ≤1)(hν:0<ν)(hν1:ν≤1)(hL:0<L)
    (hEd:τ*(B.card:ℝ)^2≤E.card)
    (hEs:∀p∈E,p.1-p.2∈abcSym A τ)
    (J:ℕ)(hJ:0<J)
    (hlog:∀j≤J+1,∀X:Finset G,
      (j=0∧X=B)∨(0<j∧(X.card:ℝ)≤(A.card:ℝ)/abcTau τ (j-1))→
      ν≤abcTau τ j/(Nat.log 2 X.card+1:ℕ))
    (hSize:(A.card:ℝ)/abcTau τ J≤L^J*ν*B.card):
    ∃A'⊆A,∃B'⊆B,
      abcTau τ J*(A.card:ℝ)/2≤A'.card ∧
      (ν/2)^J*(ν^2/4)*(B.card:ℝ)≤B'.card ∧
      ((A'+B').card:ℝ)≤(8*(65536*L^3/ν^10)^3*(256/ν^4)^2/
          (abcTau τ J*ν^2))*A.card:=by
  obtain ⟨P⟩:=abc_chain_exists A B hA hB hτ0 hτ hν (J+1) E hE hEd hEs hlog
  obtain ⟨j,hj,hjJ,hGrowth⟩:=abc_chain_small_growth P hA hB hτ0 hν hL hJ hSize
  have hjlt:j<J+1:=by omega
  let C:=P.S j
  have hCn:C.Nonempty:=P.nonempty j hjlt.le
  have hCp:0<(C.card:ℝ):=by exact_mod_cast hCn.card_pos
  have hG:((abcDiffImage (P.F j)).card:ℝ)≤L*C.card:=by
    rw[←P.next j hjlt];exact hGrowth
  obtain ⟨U,hUC,hUl,hU3⟩:=abc_balanced_step C hCn (P.F j) (P.graph j hjlt)
    hν hν1 hL (P.dense j hjlt) hG
  have hUpos:0<(U.card:ℝ):=(by positivity:0<ν^2*(C.card:ℝ)/4).trans_le hUl
  have hUn:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hUpos)
  have hSym:U⊆abcSym A (abcTau τ (j-1)):=by
    have H:=P.sym (j-1) (by omega)
    rw[show j-1+1=j by omega] at H
    exact hUC.trans H
  have hTpos:0<abcTau τ (j-1):=abcTau_pos hτ0 _
  have hTJpos:0<abcTau τ J:=abcTau_pos hτ0 _
  have hTJ:abcTau τ J≤abcTau τ (j-1):=abcTau_antitone hτ0 hτ (by omega)
  obtain ⟨A',hA',hAl,hAP⟩:=abc_popular_shifts A U hA hUn hTpos hSym
  obtain ⟨T,hT,hTc,hCover⟩:=abc_popular_packing A U A' hA' hTpos hUn hAP
  have hStart:(ν^2/4)*((P.S j).card:ℝ)≤((P.S j∩(U+{0})).card:ℝ):=by
    have heU:U+{(0:G)}=U:=by
      ext z;constructor
      · intro hz
        obtain ⟨u,hu,v,hv,he⟩:=Finset.mem_add.mp hz
        have hv0:=Finset.mem_singleton.mp hv
        rw[hv0,add_zero] at he
        rwa[←he]
      · intro hz
        exact Finset.mem_add.mpr ⟨z,hz,0,Finset.mem_singleton_self _,add_zero _⟩
    have he:P.S j∩(U+{0})=U:=by rw[heU];exact Finset.inter_eq_right.mpr hUC
    rw[he];change (ν^2/4)*(C.card:ℝ)≤U.card;linarith only[hUl]
  obtain ⟨y,hy⟩:=abc_chain_back P hν j hjlt.le U (by positivity : 0≤ν^2/4) 0 hStart
  let B':=B∩(U+{y})
  refine ⟨A',hA',B',Finset.inter_subset_left,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTJ (by positivity)) (by norm_num)).trans hAl
  · have hPow:(ν/2)^J≤(ν/2)^j:=pow_le_pow_of_le_one (by positivity) (by linarith) hjJ
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity)).trans hy
  · have hU':(ν^2/4)*(C.card:ℝ)≤U.card:=by linarith only[hUl]
    have hT':(T.card:ℝ)*(abcTau τ J*((ν^2/4)*(C.card:ℝ))/2)≤A.card:=by
      have H:=mul_le_mul hTJ hU' (by positivity) hTpos.le
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (by norm_num)) (by positivity)).trans hTc
    let M:ℝ:=(65536*L^3/ν^10)^3*(256/ν^4)^2
    have hSum:=abc_translate_add_bound A' B' T U y hCover Finset.inter_subset_right
    apply hSum.trans
    apply (mul_le_mul_of_nonneg_left hU3 (by positivity)).trans
    apply (le_of_mul_le_mul_right ?_ (show 0<abcTau τ J*ν^2 by positivity))
    have he:(8*M/(abcTau τ J*ν^2))*(A.card:ℝ)*(abcTau τ J*ν^2)=8*M*A.card:=by field_simp
    have H:=mul_le_mul_of_nonneg_left hT' (show 0≤8*M by positivity)
    have hV:(T.card:ℝ)*(M*(C.card:ℝ))*(abcTau τ J*ν^2)≤8*M*A.card:=by nlinarith only[H]
    calc
      _≤8*M*A.card:=hV
      _=(8*M/(abcTau τ J*ν^2))*(A.card:ℝ)*(abcTau τ J*ν^2):=he.symm
      _=_:=by dsimp[M];ring
theorem abc_asym_bsg (A B:Finset ℤ)(hA:A.Nonempty)(hB:B.Nonempty)
    (R:Finset (ℤ×ℤ))(hR:R⊆A×ˢB){d K ν L:ℝ}
    (hd:0<d)(hK:0<K)(hτ:(d^2/(2*K))≤1)(hν:0<ν)(hν1:ν≤1)(hL:0<L)
    (hDense:d*(A.card:ℝ)*B.card≤R.card)
    (hSmall:((R.image (fun p=>p.1+p.2)).card:ℝ)≤K*A.card)
    (J:ℕ)(hJ:0<J)
    (hlog:∀j≤J+1,∀X:Finset ℤ,
      (j=0∧X=B)∨(0<j∧(X.card:ℝ)≤(A.card:ℝ)/abcTau (d^2/(2*K)) (j-1))→
      ν≤abcTau (d^2/(2*K)) j/(Nat.log 2 X.card+1:ℕ))
    (hSize:(A.card:ℝ)/abcTau (d^2/(2*K)) J≤L^J*ν*B.card):
    ∃A'⊆A,∃B'⊆B,
      abcTau (d^2/(2*K)) J*(A.card:ℝ)/2≤A'.card ∧
      (ν/2)^J*(ν^2/4)*(B.card:ℝ)≤B'.card ∧
      ((A'+B').card:ℝ)≤(8*(65536*L^3/ν^10)^3*(256/ν^4)^2/
          (abcTau (d^2/(2*K)) J*ν^2))*A.card:=by
  have hτ0:0<d^2/(2*K):=by positivity
  obtain ⟨E,hE,hEd,hEs⟩:=abc_restricted_sym_seed A B hA hB R hR hd hK hDense hSmall
  obtain ⟨A',hAs,B',hBs,hAl,hBl,hS⟩:=abc_asym_bsg_seed A B hA hB E hE hτ0 hτ hν hν1 hL hEd hEs J hJ hlog hSize
  refine ⟨A',hAs,B',hBs,hAl,hBl,?_⟩
  have hEq:@HAdd.hAdd (Finset ℤ) (Finset ℤ) (Finset ℤ) (@instHAdd (Finset ℤ) (@Finset.add ℤ Int.instDecidableEq Int.instAdd)) A' B' =
    @HAdd.hAdd (Finset ℤ) (Finset ℤ) (Finset ℤ) (@instHAdd (Finset ℤ) (@Finset.add ℤ (Classical.decEq _) Int.instAdd)) A' B':=by ext z;simp only [Finset.mem_add]
  rw[hEq]
  exact hS
end
end R532
