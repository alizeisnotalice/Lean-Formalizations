module

public import Mathlib

/-! ## R339.CSWZFiniteChernoff -/

@[expose] public section
namespace R339.CSWZ
open scoped BigOperators Classical
open Set Finset
noncomputable section
set_option maxHeartbeats 4000000

/-- Genuine independent finite sampling MGF. The proof factors the
sum over all functions by the product-sum identity. Reused from our
verified finite sampling formalization (Gilbert--Steiner), with the
actual statements proved afresh here. -/
theorem finite_tail {J:Type*} [Fintype J] [DecidableEq J]
    (m:ℕ) (X:J→ℝ) (s Y M:ℝ) (hs:0≤ s)
    (hM:∑ j,Real.exp (s*X j) ≤ (Fintype.card J:ℝ)*M) :
    ((Finset.univ.filter (fun ω:Fin m→J=>Y≤∑ i,X (ω i))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*M^m*Real.exp (-s*Y) := by
  classical
  let B := Finset.univ.filter (fun ω:Fin m→J=>Y≤∑ i,X (ω i))
  have H : (B.card:ℝ)*Real.exp (s*Y) ≤ ∑ ω:Fin m→J,Real.exp (s*∑ i,X (ω i)) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply (Finset.sum_le_sum (fun ω hω=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hs))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _=>(Real.exp_pos _).le)
  have he (ω:Fin m→J) : Real.exp (s*∑ i,X (ω i))=∏ i,Real.exp (s*X (ω i)) := by rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [he] at H
  rw [←Fintype.prod_sum (fun (_:Fin m) (j:J)=>Real.exp (s*X j)),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have H' := H.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>(Real.exp_pos _).le)) hM m)
  change (B.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (s*Y))).mp
  rw [mul_assoc,←Real.exp_add,show -s*Y+s*Y=0 by ring,Real.exp_zero,mul_one,←mul_pow]
  exact H'

lemma exp_chord_unit {x:ℝ}(hx:0≤x)(hx1:x≤1):Real.exp x≤1+(Real.exp 1-1)*x:=by
  have H:=convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hx (sub_nonneg.mpr hx1) (by ring: x+(1-x)=1)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Real.exp_zero] at H
  nlinarith
lemma finite_small_mean_mgf {J:Type*}[Fintype J][Nonempty J](X:J→ℝ){μ:ℝ}
    (hX:∀j,0≤X j∧X j≤1)(hμ:∑j,X j≤(Fintype.card J:ℝ)*μ):
    ∑j,Real.exp (X j)≤(Fintype.card J:ℝ)*Real.exp ((Real.exp 1-1)*μ):=by
  have hE:0≤Real.exp 1-1:=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  calc
    _≤∑j:J,(1+(Real.exp 1-1)*X j):=Finset.sum_le_sum fun j _=>exp_chord_unit (hX j).1 (hX j).2
    _=(Fintype.card J:ℝ)+(Real.exp 1-1)*(∑ j,X j):=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp
    _≤(Fintype.card J:ℝ)+(Real.exp 1-1)*((Fintype.card J:ℝ)*μ):=add_le_add_right (mul_le_mul_of_nonneg_left hμ hE) _
    _=(Fintype.card J:ℝ)*(1+(Real.exp 1-1)*μ):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((Real.exp 1-1)*μ)]) (Nat.cast_nonneg _)

/-- Exact finite multiplicative Chernoff tail for independent samples
of a [0,L]-valued variable with only an upper bound on its mean.
In contrast with additive Hoeffding, the expected count can be O(L)
while the threshold is much larger; this is the required union-bound
regime for Katz–Tao translations. -/
theorem finite_chernoff_small_mean {J:Type*}[Fintype J][DecidableEq J][Nonempty J]
    (m:ℕ)(X:J→ℝ){L μ Y:ℝ}(hL:0<L)(hX:∀j,0≤X j∧X j≤L)
    (hμ:∑j,X j≤(Fintype.card J:ℝ)*μ):
    ((Finset.univ.filter (fun ω:Fin m→J=>Y≤∑i,X (ω i))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*Real.exp ((Real.exp 1-1)*(m:ℝ)*μ/L-Y/L):=by
  let Z:=fun j=>X j/L
  have hZ:∀j,0≤Z j∧Z j≤1:=fun j=>⟨div_nonneg (hX j).1 hL.le,(div_le_one hL).mpr (hX j).2⟩
  have hZM:∑j,Z j≤(Fintype.card J:ℝ)*(μ/L):=by
    unfold Z
    rw [←Finset.sum_div]
    have H:=div_le_div_of_nonneg_right hμ hL.le
    convert H using 1 <;> ring
  have H:=finite_tail m Z 1 (Y/L) (Real.exp ((Real.exp 1-1)*(μ/L))) (by norm_num) (by simpa using finite_small_mean_mgf Z hZ hZM)
  have he:∀ω:Fin m→J,(Y/L≤∑i,Z (ω i))↔Y≤∑i,X (ω i):=by
    intro ω
    unfold Z
    rw [←Finset.sum_div,div_le_div_iff_of_pos_right hL]
  simp_rw [he,←Real.exp_natCast_mul,mul_assoc,←Real.exp_add] at H
  refine H.trans_eq ?_
  congr 2
  ring
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateCollision -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma card_except_fin {m:ℕ}(i:Fin m):Fintype.card {j:Fin m//j≠i}=m-1:=by
  have he:Fintype.card {j:Fin m//j≠i}=Fintype.card (Fin m)-Fintype.card {j:Fin m//j=i}:=by
    simpa using (Fintype.card_subtype_compl (p:=fun j:Fin m=>j=i))
  rw [he,Fintype.card_fin]
  have H:Fintype.card {j:Fin m//j=i}=1:=Fintype.card_unique
  rw [H]

/-- With independent shifts uniformly from a finite set J embedded
in an additive group, coincidence of two points in different
translates determines at most one shift coordinate. -/
lemma translate_pair_coincidence_count {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J]
    (f:J→G)(hf:Function.Injective f){m:ℕ}{i j:Fin m}(hij:i≠j)(p q:G):
    (Finset.univ.filter (fun ω:Fin m→J=>p+f (ω i)=q+f (ω j))).card≤(Fintype.card J)^(m-1):=by
  let A:=Finset.univ.filter (fun ω:Fin m→J=>p+f (ω i)=q+f (ω j))
  let R:=fun ω:Fin m→J=>fun x:{l:Fin m//l≠i}=>ω x.val
  have hi:Set.InjOn R (A:Set (Fin m→J)):=by
    intro a ha b hb he
    have hOther:∀l:Fin m,l≠i→a l=b l:=fun l hl=>congrFun he ⟨l,hl⟩
    have hj:=hOther j hij.symm
    have hA:p+f (a i)=q+f (a j):=(Finset.mem_filter.mp ha).2
    have hB:p+f (b i)=q+f (b j):=(Finset.mem_filter.mp hb).2
    have hI:a i=b i:=hf (add_left_cancel (hA.trans (congrArg (fun z=>q+f z) hj) |>.trans hB.symm))
    funext l
    by_cases hl:l=i
    · simpa [hl] using hI
    · exact hOther l hl
  change A.card≤_
  rw [←Finset.card_image_of_injOn hi]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp [Fintype.card_fun,card_except_fin i]

/-- Real representations indexed by shift number and an original
point. The point subtype ensures no repeated input-point labels. -/
abbrev TranslateRep (P:Finset G)(m:ℕ):=Fin m×P
def translatePosition {G J:Type*}[AddCommGroup G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J)(v:TranslateRep P m):G:=v.2.val+f (ω v.1)
def translateUnion {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):Finset G:=
    Finset.univ.image (translatePosition P m f ω)
def translateCollisions {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):ℕ:=
  (Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2)).card

/-- Deterministic loss of distinct output points is bounded by the
actual ordered collision count, not by an independent occupancy
assumption. -/
lemma translateUnion_card_lower {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):
    m*P.card≤(translateUnion P m f ω).card+translateCollisions P m f ω:=by
  let U:=translateUnion P m f ω
  let g:=translatePosition P m f ω
  have hChoose:∀x:U,∃v:TranslateRep P m,g v=x.val:=by
    intro x
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp x.property
    exact ⟨v,he⟩
  choose r hr using hChoose
  let T:Finset (TranslateRep P m):=Finset.univ.image r
  have hrInj:Function.Injective r:=fun u v h=>Subtype.ext (by rw [←hr u,←hr v,h])
  have hT:T.card=U.card:=by unfold T;rw [Finset.card_image_of_injective _ hrInj,Finset.card_univ,Fintype.card_coe]
  let L:=Finset.univ\T
  let coll:=Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧g z.1=g z.2)
  let fPair:=fun v:TranslateRep P m=>(v,r ⟨g v,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hSub:L.image fPair⊆coll:=by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro he
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he.symm⟩)
    · exact (hr ⟨g v,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).symm
  have hPairInj:Function.Injective fPair:=fun _ _ h=>congrArg Prod.fst h
  have hL:L.card≤coll.card:=by rw [←Finset.card_image_of_injective L hPairInj];exact Finset.card_le_card hSub
  have hLT:L.card=(Fintype.card (TranslateRep P m))-T.card:=by unfold L;rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have hR:(Fintype.card (TranslateRep P m))=m*P.card:=by simp [Fintype.card_prod]
  rw [hR,hT] at hLT
  have hU:U.card ≤ m*P.card := by unfold U translateUnion;exact Finset.card_image_le.trans_eq (by simp [hR])
  change _≤U.card+coll.card
  omega

/-- Total collision count over every finite independent sample of
m translates. Terms with equal translate labels vanish; all other
terms use the one-determined-coordinate bound. -/
theorem translate_total_collisions {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J]
    (P:Finset G)(m:ℕ)(f:J→G)(hf:Function.Injective f):
    ∑ω:Fin m→J,translateCollisions P m f ω≤(m*P.card)^2*(Fintype.card J)^(m-1):=by
  unfold translateCollisions
  have H:∀ω:Fin m→J,(Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2)).card=
    ∑z:TranslateRep P m×TranslateRep P m,if z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2 then 1 else 0:=by
      intro ω;simp [Finset.sum_boole]
  simp_rw [H]
  rw [Finset.sum_comm]
  have hOne:∀z:TranslateRep P m×TranslateRep P m,(∑ω:Fin m→J,if z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2 then 1 else 0)≤(Fintype.card J)^(m-1):=by
    rintro ⟨⟨i,p⟩,⟨j,q⟩⟩
    by_cases hij:i=j
    · subst j
      apply (Finset.sum_eq_zero (fun ω _=>?_)).le.trans (Nat.zero_le _)
      split
      rename_i he
      · have heq:p=q:=Subtype.ext (add_right_cancel he.2)
        exact (he.1 (Prod.ext rfl heq)).elim
      · rfl
    · have hne:(⟨i,p⟩:TranslateRep P m)≠⟨j,q⟩:=fun h=>hij (congrArg Prod.fst h)
      simp only [Prod.fst,Prod.snd,hne,true_and,translatePosition]
      simpa [Finset.sum_boole,hij] using translate_pair_coincidence_count f hf hij p.val q.val
  calc
    _≤∑z:TranslateRep P m×TranslateRep P m,(Fintype.card J)^(m-1):=Finset.sum_le_sum fun z _=>hOne z
    _=_:=by simp [Fintype.card_prod,pow_two,Nat.mul_comm]
end
end R339.CSWZ

end

/-! ## R339.CSWZUniformTree -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

abbrev TreeWords (A:Type*) (n:ℕ):=Fin n→A
def parentWords {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1))):Finset (TreeWords A n):=P.image Fin.init
def wordFiber {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1)))(v:TreeWords A n):Finset (TreeWords A (n+1)):=P.filter fun w=>Fin.init w=v
lemma wordFiber_nonempty {A:Type*}[DecidableEq A]{n:ℕ}{P:Finset (TreeWords A (n+1))}{v:TreeWords A n}(hv:v∈parentWords P):
    (wordFiber P v).Nonempty:=by
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  exact ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
lemma wordFiber_card_le {A:Type*}[Fintype A][DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1)))(v:TreeWords A n):
    (wordFiber P v).card≤Fintype.card A:=by
  have hInj:Set.InjOn (fun w:TreeWords A (n+1)=>w (Fin.last n)) (wordFiber P v:Set (TreeWords A (n+1))):=by
    intro w hw z hz h
    have hwI:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    have hzI:Fin.init z=v:=(Finset.mem_filter.mp hz).2
    change w (Fin.last n)=z (Fin.last n) at h
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hwI,hzI,h]
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_univ _
lemma wordFiber_card_sum {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1))):
    P.card=∑v∈parentWords P,(wordFiber P v).card:=
  Finset.card_eq_sum_card_fiberwise fun w hw=>Finset.mem_image_of_mem _ hw

/-- Uniform finite rooted tree, defined recursively at the finest
level: the parent tree is uniform and every retained parent has the
same positive number of actual children. -/
def UniformTree {A:Type*}[DecidableEq A]:(n:ℕ)→Finset (TreeWords A n)→Prop
  | 0,P => P.Nonempty
  | n+1,P => ∃b:ℕ,0<b∧UniformTree n (parentWords P)∧∀v∈parentWords P,(wordFiber P v).card=b
lemma uniformTree_nonempty {A:Type*}[DecidableEq A]{n:ℕ}{P:Finset (TreeWords A n)}(h:UniformTree n P):P.Nonempty:=by
  induction n with
  |zero=>exact h
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=h
    obtain ⟨v,hv⟩:=ih hPar
    obtain ⟨w,hw,_⟩:=Finset.mem_image.mp hv
    exact ⟨w,hw⟩

/-- Pure finite uniformisation, losing at most 2(1+log₂ |alphabet|)
per level instead of a power of the full branching cardinal. This
is the actual combinatorial core of CSWZ II Lemma 2.16. -/
theorem uniform_tree_extract {A:Type*}[Fintype A][DecidableEq A](n:ℕ)(P:Finset (TreeWords A n))(hP:P.Nonempty):
    ∃Q⊆P,UniformTree n Q∧P.card≤(2*(Nat.log 2 (Fintype.card A)+1))^n*Q.card:=by
  induction n with
  |zero=>exact ⟨P,Finset.Subset.refl _,hP,by simp⟩
  |succ n ih=>
    let L:=Nat.log 2 (Fintype.card A)+1
    let bin:=fun w:TreeWords A (n+1)=>Nat.log 2 ((wordFiber P (Fin.init w)).card)
    let F:=fun j:ℕ=>P.filter fun w=>bin w=j
    have hBin:∀w∈P,bin w∈Finset.range L:=by
      intro w hw
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hw)).card_pos
      have H:=wordFiber_card_le P (Fin.init w)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hFib.ne').trans H)))
    have hL: (Finset.range L).Nonempty:=⟨0,Finset.mem_range.mpr (by dsimp [L];omega)⟩
    obtain ⟨j,hj,hMax⟩:=Finset.exists_max_image (Finset.range L) (fun j=>(F j).card) hL
    have hTotal:P.card≤L*(F j).card:=by
      calc
        _=∑l∈Finset.range L,(F l).card:=Finset.card_eq_sum_card_fiberwise hBin
        _≤∑l∈Finset.range L,(F j).card:=Finset.sum_le_sum fun l hl=>hMax l hl
        _=_:=by simp
    have hFj:(F j).Nonempty:=by
      apply Finset.card_pos.mp
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0,mul_zero] at hTotal
      exact (Nat.not_le_of_lt hP.card_pos) hTotal
    let Ppar:=parentWords (F j)
    have hPar:Ppar.Nonempty:=hFj.image _
    have hBounds:∀v∈Ppar,2^j≤(wordFiber P v).card∧(wordFiber P v).card<2^(j+1):=by
      intro v hv
      obtain ⟨w,hw,hv⟩:=Finset.mem_image.mp hv
      have hwP: w∈P:=(Finset.mem_filter.mp hw).1
      have hLog:Nat.log 2 ((wordFiber P (Fin.init w)).card)=j:=(Finset.mem_filter.mp hw).2
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hwP)).card_pos
      rw [←hv,←hLog]
      exact ⟨Nat.pow_log_le_self 2 hFib.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have hFjBound:(F j).card≤(2^(j+1))*Ppar.card:=by
      rw [wordFiber_card_sum]
      calc
        _≤∑v∈Ppar,2^(j+1):=Finset.sum_le_sum fun v hv=> (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hBounds v hv).2.le
        _=_:=by simp [Nat.mul_comm]
    obtain ⟨U,hU,hUunif,hUbound⟩:=ih Ppar hPar
    have hUN:=uniformTree_nonempty hUunif
    have hChoose:∀v:TreeWords A n,∃S:Finset (TreeWords A (n+1)),v∈U→S⊆wordFiber P v∧S.card=2^j:=by
      intro v
      by_cases hv:v∈U
      · obtain ⟨S,hS,hCard⟩:=Finset.exists_subset_card_eq (hBounds v (hU hv)).1
        exact ⟨S,fun _=>⟨hS,hCard⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose S hS using hChoose
    let Q:=U.biUnion S
    have hQP:Q⊆P:=fun w hw=>by
      obtain ⟨v,hv,hw⟩:=Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp ((hS v hv).1 hw)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hw
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u hu).1 hwS)).2
        rwa [hEq]
      · intro hv
        have hN:(S v).Nonempty:=Finset.card_pos.mp (by rw [(hS v hv).2];positivity)
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v hv).1 hw)).2⟩
    have hFibers:∀v∈U,wordFiber Q v=S v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u hu).1 hwS)).2
        rwa [←hParEq, hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v hv).1 hw)).2⟩
    have hUnif:UniformTree (n+1) Q:=by
      refine ⟨2^j,by positivity,?_,?_⟩
      · rwa [hParents]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv,(hS v hv).2]
    have hQcard:Q.card=U.card*2^j:=by
      rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl (fun v hv=>by rw [hFibers v hv,(hS v hv).2])]
      simp
    refine ⟨Q,hQP,hUnif,?_⟩
    calc
      _≤L*(F j).card:=hTotal
      _≤L*(2^(j+1)*Ppar.card):=Nat.mul_le_mul_left _ hFjBound
      _≤L*(2^(j+1)*((2*L)^n*U.card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUbound)
      _=(2*L)^(n+1)*Q.card:=by rw [pow_succ 2,pow_succ (2*L),hQcard];ring
end
end R339.CSWZ

end

/-! ## R339.ActualDigitCore -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev Word (D:ℕ):=Fin D→Bool
abbrev Paths (D:ℕ):=ℕ→Word D
abbrev Param (D:ℕ):=Fin D→ℝ

def wordMeasure (D:ℕ):Measure (Word D):=Measure.uniformOfFinset Finset.univ
instance wordMeasure_probability (D:ℕ):IsProbabilityMeasure (wordMeasure D):=by
  constructor
  rw [wordMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (by exact_mod_cast (Fintype.card_ne_zero (α := Word D))) (by simp)
def pathMeasure(D:ℕ):Measure (Paths D):=Measure.infinitePi fun _=>wordMeasure D
instance pathMeasure_probability(D:ℕ):IsProbabilityMeasure (pathMeasure D):=by unfold pathMeasure;infer_instance

def prefixCylinder {D:ℕ}(a:ℕ)(ω:Paths D):Set (Paths D):={ξ|∀j<a,ξ j=ω j}
lemma prefixCylinder_pi {D:ℕ}(a:ℕ)(ω:Paths D):
    prefixCylinder a ω=Set.pi (Finset.range a:Finset ℕ) (fun j=>{ω j}) :=by
  ext ξ
  simp [prefixCylinder,Set.mem_pi,Finset.mem_range]
lemma prefixCylinder_measurable {D:ℕ}(a:ℕ)(ω:Paths D):MeasurableSet (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact MeasurableSet.pi (Finset.range a).finite_toSet.countable (fun _ _=>measurableSet_singleton _)
lemma prefixCylinder_open {D:ℕ}(a:ℕ)(ω:Paths D):IsOpen (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact isOpen_set_pi (Finset.range a).finite_toSet fun _ _=>isOpen_discrete _
lemma wordMeasure_singleton {D:ℕ}(u:Word D):wordMeasure D {u}=(2:ℝ≥0∞)^(-((D:ℝ))):=by
  rw [wordMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ u)]
  simp [Fintype.card_fun,Fintype.card_fin,ENNReal.rpow_neg,ENNReal.rpow_natCast]
lemma prefixCylinder_mass {D:ℕ}(a:ℕ)(ω:Paths D):
    pathMeasure D (prefixCylinder a ω)=(((2:ℝ≥0∞)^D)⁻¹)^a:=by
  rw [prefixCylinder_pi,pathMeasure]
  rw [Measure.infinitePi_pi (fun _:ℕ=>wordMeasure D) (s:=Finset.range a) (t:=fun j=>{ω j}) (fun _ _=>measurableSet_singleton _)]
  simp_rw [wordMeasure_singleton,ENNReal.rpow_neg,ENNReal.rpow_natCast,Finset.prod_const,Finset.card_range]

/-- Digits strictly interior to the base-b digit interval. Using 1 and
b−2 rather than endpoints 0 and b−1 keeps all support points away
from every dyadic boundary, while preserving the corner separation
(with the harmless b−3 coefficient). -/
def digitNat (b:ℕ)(v:Bool):ℕ:=if v then b-2 else 1
lemma digitNat_pos {b:ℕ}(hb:4≤b)(v:Bool):0<digitNat b v:=by cases v <;> simp [digitNat] <;> omega
lemma digitNat_le {b:ℕ}(hb:4≤b)(v:Bool):digitNat b v≤b-2:=by cases v <;> simp [digitNat] <;> omega
def baseInv (b:ℕ):ℝ:=(b:ℝ)⁻¹
lemma baseInv_pos {b:ℕ}(hb:4≤b):0<baseInv b:=by unfold baseInv;positivity
lemma baseInv_lt_one {b:ℕ}(hb:4≤b):baseInv b<1:=by unfold baseInv;apply inv_lt_one_of_one_lt₀;exact_mod_cast (show 1<b by omega)
lemma baseInv_ne_zero {b:ℕ}(hb:4≤b):baseInv b≠0:=(baseInv_pos hb).ne'
lemma digitNat_cast_le {b:ℕ}(hb:4≤b)(v:Bool):(digitNat b v:ℝ)≤(b:ℝ)-2:=by
  have he:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by exact Nat.cast_sub (show 2≤b by omega)
  rw [←he]
  exact_mod_cast digitNat_le hb v

def digitTerm {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):ℝ:=
  (digitNat b (ω a i):ℝ)*(baseInv b)^(n a)
def digitPoint {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D):Param D:=fun i=>∑'a:ℕ,digitTerm b n ω i a
lemma digitTerm_pos {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):0<digitTerm b n ω i a:=
  mul_pos (by exact_mod_cast digitNat_pos hb (ω a i)) (pow_pos (baseInv_pos hb) _)
lemma digitTerm_summable {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D):
    Summable (digitTerm b n ω i):=by
  apply Summable.of_nonneg_of_le (fun a=>(digitTerm_pos hb n ω i a).le) _
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-2))
  intro a
  unfold digitTerm
  exact mul_le_mul (digitNat_cast_le hb (ω a i))
    (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (hn.id_le a))
    (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])

lemma digitTerm_continuous {D b:ℕ}(n:ℕ→ℕ)(i:Fin D)(a:ℕ):
    Continuous (fun ω:Paths D=>digitTerm b n ω i a):=by
  unfold digitTerm
  have H:Continuous (fun v:Bool=>(digitNat b v:ℝ)):=continuous_of_discreteTopology
  exact (H.comp ((continuous_apply i).comp (continuous_apply a))).mul continuous_const
lemma digitPoint_continuous {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    Continuous (digitPoint (D:=D) b n):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'a:ℕ,digitTerm b n ω i a)
  apply continuous_tsum (fun a=>digitTerm_continuous n i a)
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-2))
  intro a ω
  rw [Real.norm_eq_abs,abs_of_pos (digitTerm_pos hb n ω i a)]
  unfold digitTerm
  exact mul_le_mul (digitNat_cast_le hb (ω a i))
    (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (hn.id_le a))
    (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])

def digitLaw {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Measure (Param D):=(pathMeasure D).map (digitPoint b n)
def digitSupport {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Set (Param D):=Set.range (digitPoint (D:=D) b n)
lemma digitLaw_probability {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsProbabilityMeasure (digitLaw (D:=D) b n):=(Measure.isProbabilityMeasure_map_iff (digitPoint_continuous hb n hn).measurable.aemeasurable).mpr inferInstance
lemma digitSupport_compact {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsCompact (digitSupport (D:=D) b n):=isCompact_range (digitPoint_continuous hb n hn)
lemma digitSupport_full {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    digitLaw (D:=D) b n (digitSupport b n)=1:=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable (digitSupport_compact hb n hn).measurableSet]
  simp [digitSupport]

lemma strictMono_add_gap {n:ℕ→ℕ}(hn:StrictMono n)(a j:ℕ):n a+j≤n (a+j):=by
  induction j with
  | zero=>simp
  | succ j ih=>have H:=hn (Nat.lt_succ_self (a+j));simp only [Nat.add_succ];omega

def digitTail {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑'j:ℕ,digitTerm b n ω i (A+j)
def digitPrefix {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑j∈Finset.range A,digitTerm b n ω i j
lemma digitPoint_split {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitPoint b n ω i=digitPrefix b n ω i A+digitTail b n ω i A:=by
  simpa [digitPoint,digitPrefix,digitTail,Nat.add_comm] using ((digitTerm_summable hb n hn ω i).sum_add_tsum_nat_add A).symm
lemma digitTail_pos {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    0<digitTail b n ω i A:=by
  unfold digitTail
  have hs:Summable (fun j=>digitTerm b n ω i (A+j)):=(digitTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  exact (digitTerm_pos hb n ω i (A+0)).trans_le (hs.le_tsum 0 (fun j _=>(digitTerm_pos hb n ω i (A+j)).le))
lemma digitTail_upper {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitTail b n ω i A≤((b:ℝ)-2)*(baseInv b)^(n A)*(1-baseInv b)⁻¹:=by
  unfold digitTail
  have hS:Summable (fun j=>digitTerm b n ω i (A+j)):=(digitTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  have hU:Summable (fun j:ℕ=>((b:ℝ)-2)*(baseInv b)^(n A)*(baseInv b)^j):=
    (summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left _
  have H:=hS.tsum_le_tsum (fun j=>by
    unfold digitTerm
    rw [mul_assoc,←pow_add]
    exact mul_le_mul (digitNat_cast_le hb (ω (A+j) i))
      (pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (strictMono_add_gap hn A j))
      (pow_nonneg (baseInv_pos hb).le _) (by linarith [show 4≤(b:ℝ) by exact_mod_cast hb])) hU
  rwa [tsum_mul_left,tsum_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)] at H

lemma digitTail_lt_depth {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)
    {A N:ℕ}(hN:N<n A):
    digitTail b n ω i A<(baseInv b)^N:=by
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hB:0≤(b:ℝ)-2:=by linarith
  have H:=digitTail_upper hb n hn ω i A
  have hQ:=pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (show N+1≤n A by omega)
  refine H.trans_lt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hB) (inv_nonneg.mpr (by linarith [baseInv_lt_one hb]))).trans_lt ?_)
  rw [pow_succ]
  have he:((b:ℝ)-2)*((baseInv b)^N*baseInv b)*(1-baseInv b)⁻¹=(baseInv b)^N*(((b:ℝ)-2)*baseInv b*(1-baseInv b)⁻¹):=by ring
  rw [he]
  conv_rhs=>rw [←mul_one ((baseInv b)^N)]
  apply mul_lt_mul_of_pos_left _ (pow_pos (baseInv_pos hb) _)
  rw [←div_eq_mul_inv]
  apply (div_lt_iff₀ (by linarith [baseInv_lt_one hb]:0<1-baseInv b)).mpr
  unfold baseInv
  rw [←div_eq_mul_inv,show 1-(b:ℝ)⁻¹=((b:ℝ)-1)/(b:ℝ) by field_simp [show (b:ℝ)≠0 by positivity]]
  simpa only [one_mul] using div_lt_div_of_pos_right (show (b:ℝ)-2<(b:ℝ)-1 by linarith) (show 0<(b:ℝ) by linarith)

end
end R339.Actual

end

/-! ## R339.ActualDigitSupport -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

lemma digitPrefix_eq_of_prefix {D b:ℕ}(n:ℕ→ℕ)(ω ξ:Paths D)(i:Fin D)(A:ℕ)(hEq:∀a<A,ω a i=ξ a i):
    digitPrefix b n ω i A=digitPrefix b n ξ i A:=by
  unfold digitPrefix digitTerm
  apply Finset.sum_congr rfl
  intro a ha
  rw [hEq a (Finset.mem_range.mp ha)]
lemma digitPrefix_succ {D b:ℕ}(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitPrefix b n ω i (A+1)=digitPrefix b n ω i A+digitTerm b n ω i A:=Finset.sum_range_succ _ _

lemma digitPoint_injective {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    Function.Injective (digitPoint (D:=D) b n):=by
  intro ω ξ hEq
  funext a i
  by_contra h
  have he:∃a:ℕ,ω a i≠ξ a i:=⟨a,h⟩
  let A:=Nat.find he
  have hA:ω A i≠ξ A i:=Nat.find_spec he
  have hPre:∀j<A,ω j i=ξ j i:=fun j hj=>by
    by_contra hh
    exact not_lt_of_ge (Nat.find_min' he hh) hj
  have hPrefix:=digitPrefix_eq_of_prefix n ω ξ i A hPre (b:=b)
  have h1:=digitPoint_split hb n hn ω i (A+1)
  have h2:=digitPoint_split hb n hn ξ i (A+1)
  rw [digitPrefix_succ] at h1 h2
  have ht1:=digitTail_pos hb n hn ω i (A+1)
  have ht2:=digitTail_pos hb n hn ξ i (A+1)
  have hd1:=digitTail_lt_depth hb n hn ω i (hn (Nat.lt_succ_self A))
  have hd2:=digitTail_lt_depth hb n hn ξ i (hn (Nat.lt_succ_self A))
  have hP:digitPoint b n ω i=digitPoint b n ξ i:=congrFun hEq i
  have hq:=pow_pos (baseInv_pos hb) (n A)
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  cases hω:ω A i <;> cases hξ:ξ A i
  · exact hA (hω.trans hξ.symm)
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤(b:ℝ)-3 by linarith) hq.le]
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤(b:ℝ)-3 by linarith) hq.le]
  · exact hA (hω.trans hξ.symm)

lemma digitLaw_singleton_zero {D b:ℕ}(hD:0<D)(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)
    (x:Param D):digitLaw b n {x}=0:=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable (measurableSet_singleton _)]
  by_cases h:x∈digitSupport (D:=D) b n
  · obtain ⟨ω,rfl⟩:=h
    have he:(digitPoint b n)⁻¹' {digitPoint b n ω}={ω}:=by
      ext ξ
      simp only [Set.mem_preimage,mem_singleton_iff]
      exact (digitPoint_injective hb n hn).eq_iff
    rw [he]
    have hBound:∀a:ℕ,pathMeasure D {ω}≤(((2:ℝ≥0∞)^D)⁻¹)^a:=fun a=>
      (measure_mono (show {ω}⊆prefixCylinder a ω from fun ξ hξ=>by
        rw [mem_singleton_iff] at hξ;subst ξ;exact fun _ _=>rfl)).trans_eq (prefixCylinder_mass a ω)
    have hlt:((2:ℝ≥0∞)^D)⁻¹<1:=by
      apply ENNReal.inv_lt_one.mpr
      exact one_lt_pow₀ (by norm_num) hD.ne'
    have ht:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hBound)) (zero_le)
  · have he:(digitPoint b n)⁻¹' {x}=∅:=by
      ext ω
      simp only [Set.mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      intro hω
      exact h ⟨ω,hω⟩
    rw [he,measure_empty]

lemma digitPoint_dist_prefix {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {A N:ℕ}(hN:N<n A)(hEq:ξ∈prefixCylinder A ω):
    dist (digitPoint b n ξ) (digitPoint b n ω)≤(baseInv b)^N:=by
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _) ).mpr
  intro i
  rw [Real.dist_eq,digitPoint_split hb n hn ξ i A,digitPoint_split hb n hn ω i A,
    digitPrefix_eq_of_prefix n ξ ω i A (fun j hj=>congrFun (hEq j hj) i) (b:=b),add_sub_add_left_eq_sub]
  have h1:=digitTail_pos hb n hn ξ i A
  have h2:=digitTail_pos hb n hn ω i A
  have h3:=digitTail_lt_depth hb n hn ξ i hN
  have h4:=digitTail_lt_depth hb n hn ω i hN
  exact (abs_le.mpr ⟨by linarith,by linarith⟩)

def lawSupport {D:ℕ}(μ:Measure (Param D)):Set (Param D):={x|∀r:ℝ,0<r→0<μ (ball x r)}
lemma actual_lawSupport_eq {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    lawSupport (digitLaw (D:=D) b n)=digitSupport b n:=by
  ext x
  constructor
  · intro hx
    by_contra h
    have hClosed: IsClosed (digitSupport (D:=D) b n):=(digitSupport_compact hb n hn).isClosed
    obtain ⟨r,hr,hrx⟩:=Metric.isOpen_iff.mp hClosed.isOpen_compl x h
    haveI:=digitLaw_probability (D:=D) hb n hn
    have hFull:=digitSupport_full (D:=D) hb n hn
    have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
      rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,hFull,tsub_self]
    exact (not_lt_of_ge (measure_mono_null hrx hNull).le) (hx r hr)
  · rintro ⟨ω,rfl⟩ r hr
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)
    obtain ⟨N,hN⟩:=(ht.eventually (Iio_mem_nhds hr)).exists
    let A:=N+1
    have hAN:N<n A:=lt_of_lt_of_le (Nat.lt_succ_self N) (hn.id_le A)
    have hSub:prefixCylinder A ω⊆(digitPoint b n)⁻¹' ball (digitPoint b n ω) r:=fun ξ hξ=>
      (digitPoint_dist_prefix hb n hn ω ξ hAN hξ).trans_lt hN
    have H:0<pathMeasure D (prefixCylinder A ω):=by
      rw [prefixCylinder_mass]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
    rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable measurableSet_ball]
    exact H.trans_le (measure_mono hSub)

lemma digitPoint_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0)(ω:Paths D)(i:Fin D):
    0<digitPoint b n ω i∧digitPoint b n ω i<1:=by
  rw [digitPoint_split hb n hn ω i 0]
  have H:digitPrefix b n ω i 0=0:=by simp [digitPrefix]
  rw [H,zero_add]
  exact ⟨digitTail_pos hb n hn ω i 0,by simpa using digitTail_lt_depth hb n hn ω i hn0⟩
end
end R339.Actual

end

/-! ## R339.Branching -/

@[expose] public section

/-!
# R339 Section 3: Finite Branching Estimate

Formalizes the finite branching estimate of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*, Section 3):
- Geometry of separated children at an active level (`b = 2^B ≥ 32 √D`);
- Weight redistribution on the branching tree (`W / (L - 1)`);
- Lemma 3.1: `μ(Θ) ≤ C_M * 2^(-β_M * ℓ)`;
- Relative cardinality bound for spread-out direction families:
  `|G| / |F_U| ≤ (C_M / μ(U)) * 2^(-β_M * ℓ)`.
-/

namespace R339

noncomputable section

/-- Number of children at each active level: `L = 2^D`. -/
def branchingFactor (D : ℕ) : ℕ := 2 ^ D

/-- Base `b = 2^B`. -/
def digitBase (B : ℕ) : ℝ := (2 : ℝ) ^ B

/-- Counting parameter `K = M * (B + 1)`. -/
def countParamK (M B : ℕ) : ℕ := M * (B + 1)

/-- Exponent `c = -log₂(1 - 1/L)`. -/
def branchingExpC (D : ℕ) : ℝ :=
  -Real.logb 2 (1 - 1 / (branchingFactor D : ℝ))

/-- Spread parameter `β_M = min(b^{-M} / (32 √D), c / K, 1/2)`. -/
def betaM (D B M : ℕ) : ℝ :=
  min (min ((digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D))
           (branchingExpC D / (countParamK M B : ℝ)))
      (1 / 2)

/-- Constant `C_M = 2^{β_M * H}`. -/
def constCM (D B M H : ℕ) : ℝ :=
  (2 : ℝ) ^ (betaM D B M * (H : ℝ))

lemma branchingFactor_ge_two {D : ℕ} (hD : 1 ≤ D) : 2 ≤ branchingFactor D := by
  unfold branchingFactor
  have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  simpa using this

lemma branchingFactor_pos (D : ℕ) : (0 : ℝ) < (branchingFactor D : ℝ) := by
  unfold branchingFactor
  positivity

lemma one_sub_inv_branchingFactor_pos {D : ℕ} (hD : 1 ≤ D) :
    0 < 1 - 1 / (branchingFactor D : ℝ) := by
  have h2 : (2 : ℝ) ≤ (branchingFactor D : ℝ) := by exact_mod_cast branchingFactor_ge_two hD
  have hlt : 1 / (branchingFactor D : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

lemma one_sub_inv_branchingFactor_lt_one (D : ℕ) :
    1 - 1 / (branchingFactor D : ℝ) < 1 := by
  have hpos : (0 : ℝ) < 1 / (branchingFactor D : ℝ) :=
    div_pos one_pos (branchingFactor_pos D)
  linarith

lemma branchingExpC_pos {D : ℕ} (hD : 1 ≤ D) : 0 < branchingExpC D := by
  unfold branchingExpC
  have hpos := one_sub_inv_branchingFactor_pos hD
  have hlt := one_sub_inv_branchingFactor_lt_one D
  have hlog : Real.logb 2 (1 - 1 / (branchingFactor D : ℝ)) < 0 :=
    Real.logb_neg (by norm_num) hpos hlt
  linarith

lemma digitBase_pos (B : ℕ) : 0 < digitBase B := by
  unfold digitBase; positivity

lemma betaM_pos {D B M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) : 0 < betaM D B M := by
  unfold betaM
  apply lt_min
  · apply lt_min
    · apply div_pos
      · exact zpow_pos (digitBase_pos B) _
      · have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
        linarith
    · apply div_pos (branchingExpC_pos hD)
      unfold countParamK
      have hK : 0 < M * (B + 1) := Nat.mul_pos hM (Nat.succ_pos B)
      exact_mod_cast hK
  · norm_num

lemma betaM_le_geom (D B M : ℕ) :
    betaM D B M ≤ (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) :=
  le_trans (min_le_left _ _) (min_le_left _ _)

lemma betaM_le_exp (D B M : ℕ) :
    betaM D B M ≤ branchingExpC D / (countParamK M B : ℝ) :=
  le_trans (min_le_left _ _) (min_le_right _ _)

lemma betaM_le_half (D B M : ℕ) : betaM D B M ≤ 1 / 2 :=
  min_le_right _ _

lemma constCM_ge_one {D B M H : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    1 ≤ constCM D B M H := by
  unfold constCM
  have hβ : 0 ≤ betaM D B M := le_of_lt (betaM_pos hD hM)
  have hexp : 0 ≤ betaM D B M * (H : ℝ) := mul_nonneg hβ (Nat.cast_nonneg H)
  exact Real.one_le_rpow (by norm_num) hexp

/-- Geometric separation of an extreme child cube from an affine hyperplane:
when `b ≥ 32 √D` and `D ≥ 1`, subtracting the child radius `√D s / (2b)`
from the half-side `(1 - 1/b) s / 2` leaves at least `s / 4`. -/
lemma child_hyperplane_separation {D : ℕ} {b s : ℝ}
    (hD : 1 ≤ D) (hb : 32 * Real.sqrt D ≤ b) (hs : 0 < s) :
    s / 4 ≤ (1 - 1 / b) * s / 2 - Real.sqrt D * s / (2 * b) := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt D := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hD
  have hbpos : 0 < b := by linarith
  have h1 : 1 + Real.sqrt D ≤ b / 2 := by linarith
  have hdiv : (1 + Real.sqrt D) / (2 * b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hident : (1 - 1 / b) * s / 2 - Real.sqrt D * s / (2 * b) =
      (1 / 2 - (1 + Real.sqrt D) / (2 * b)) * s := by
    field_simp
    ring
  rw [hident]
  nlinarith

/-- Comparison between the child separation `s / 4` and the singular-scale
neighborhood width `β_M * r`: whenever `s > r * b^{-M} / (2 √D)`, we have
`s / 4 > β_M * r`. -/
lemma child_separation_gt_betaM_radius {D B M : ℕ} {r s : ℝ}
    (hD : 1 ≤ D) (hr : 0 < r)
    (hs : r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D) < s) :
    betaM D B M * r < s / 4 := by
  have hβ := betaM_le_geom D B M
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hpow : 0 < (digitBase B) ^ (-(M : ℤ)) := zpow_pos (digitBase_pos B) _
  have h1 : betaM D B M * r ≤ (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r :=
    mul_le_mul_of_nonneg_right hβ (le_of_lt hr)
  have h2 : (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r <
      (r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D)) / 4 := by
    have heq : (r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D)) / 4 =
        4 * ((digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r) := by
      field_simp
      ring
    rw [heq]
    have hpos : 0 < (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r := by positivity
    linarith
  linarith

/-- Core weight redistribution identity: if a node has weight `W ≥ 0` and
splits into `k` surviving children (`k ≤ L`) with weight `W / L` when `k = L`
and `W / (L - 1)` when `k ≤ L - 1`, then the sum of surviving children's
weights is at most `W`. -/
lemma weight_redistribution_sum_le {L k : ℕ} {W : ℝ}
    (hL : 2 ≤ L) (hk : k ≤ L) (hW : 0 ≤ W) :
    (k : ℝ) * (if k = L then W / (L : ℝ) else W / ((L - 1 : ℕ) : ℝ)) ≤ W := by
  by_cases hEq : k = L
  · simp only [hEq, ↓reduceIte]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [mul_div_cancel₀ _ (ne_of_gt hLpos)]
  · simp only [hEq, ↓reduceIte]
    have hk' : k ≤ L - 1 := by omega
    have hLm1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hkle : (k : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hk'
    calc
      (k : ℝ) * (W / ((L - 1 : ℕ) : ℝ))
          ≤ ((L - 1 : ℕ) : ℝ) * (W / ((L - 1 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hkle
            exact div_nonneg hW (le_of_lt hLm1_pos)
      _ = W := mul_div_cancel₀ _ (ne_of_gt hLm1_pos)

/-- Each missing-child step multiplies the weight-to-mass ratio by
`L / (L - 1) = (1 - 1/L)⁻¹`. -/
lemma weight_ratio_step {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) / ((L - 1 : ℕ) : ℝ) = ((1 : ℝ) / (L : ℝ)) * (1 - 1 / (L : ℝ))⁻¹ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hLm1_ne : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  rw [hLm1]
  field_simp [ne_of_gt hLpos, hLm1_ne]

/-- Exact identity `(1 - 1/L)^m = 2^{-c * m}` where `c = -log₂(1 - 1/L)`. -/
lemma one_sub_inv_rpow_eq_two_rpow {D : ℕ} (hD : 1 ≤ D) (m : ℝ) :
    (1 - 1 / (branchingFactor D : ℝ)) ^ m = (2 : ℝ) ^ (-branchingExpC D * m) := by
  have hpos := one_sub_inv_branchingFactor_pos hD
  have h2 : (2 : ℝ) ^ (Real.logb 2 (1 - 1 / (branchingFactor D : ℝ))) =
      1 - 1 / (branchingFactor D : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  unfold branchingExpC
  rw [neg_neg, Real.rpow_mul (by norm_num), h2]

/-- Exponent comparison in Lemma 3.1:
`2^{-c * max(0, ℓ - H) / K} ≤ C_M * 2^{-β_M * ℓ}`. -/
lemma two_rpow_branching_le_constCM {D B M H : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (ℓ : ℕ) :
    (2 : ℝ) ^ (-branchingExpC D * (max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ))) ≤
      constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  unfold constCM
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hKpos : (0 : ℝ) < (countParamK M B : ℝ) := by
    unfold countParamK
    exact_mod_cast Nat.mul_pos hM (Nat.succ_pos B)
  have hβ : betaM D B M ≤ branchingExpC D / (countParamK M B : ℝ) := betaM_le_exp D B M
  have hβ_pos : 0 < betaM D B M := betaM_pos hD hM
  have hmax : (ℓ : ℝ) - (H : ℝ) ≤ max 0 ((ℓ : ℝ) - (H : ℝ)) := le_max_right _ _
  have h1 : betaM D B M * ((ℓ : ℝ) - (H : ℝ)) ≤
      (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) := by
    calc
      betaM D B M * ((ℓ : ℝ) - (H : ℝ))
          ≤ betaM D B M * max 0 ((ℓ : ℝ) - (H : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax (le_of_lt hβ_pos)
      _ ≤ (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) :=
            mul_le_mul_of_nonneg_right hβ (le_max_left _ _)
  have h2 : (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) =
      branchingExpC D * (max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ)) := by ring
  linarith

/-- **Lemma 3.1 (Finite branching mass bound)**:
If a finite collection `S` of retained depth-`N` cylinders has total weight
`∑ C ∈ S, W C ≤ 1`, and each `C ∈ S` has weight at least
`μ(C) * (1 - 1/L)^{-m}` with `m = max(0, ℓ - H) / K`, then
`∑ C ∈ S, μ C ≤ C_M * 2^{-β_M * ℓ}`. -/
theorem branching_mass_bound {ι : Type*} {D B M H ℓ : ℕ}
    (hD : 1 ≤ D) (hM : 1 ≤ M)
    (S : Finset ι) (μC WC : ι → ℝ)
    (hWsum : ∑ C ∈ S, WC C ≤ 1)
    (hWlb : ∀ C ∈ S,
      μC C * (1 - 1 / (branchingFactor D : ℝ)) ^
        (-(max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ))) ≤ WC C) :
    ∑ C ∈ S, μC C ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  set m : ℝ := max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ)
  set q : ℝ := 1 - 1 / (branchingFactor D : ℝ)
  have hqpos : 0 < q := one_sub_inv_branchingFactor_pos hD
  have hqpow_pos : 0 < q ^ m := Real.rpow_pos_of_pos hqpos m
  have hsum_le : (∑ C ∈ S, μC C) * q ^ (-m) ≤ 1 := by
    calc
      (∑ C ∈ S, μC C) * q ^ (-m)
          = ∑ C ∈ S, μC C * q ^ (-m) := Finset.sum_mul _ _ _
      _ ≤ ∑ C ∈ S, WC C := Finset.sum_le_sum hWlb
      _ ≤ 1 := hWsum
  have hμ_le : ∑ C ∈ S, μC C ≤ q ^ m := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hqpow_pos)
    rw [mul_assoc, ← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
  calc
    ∑ C ∈ S, μC C ≤ q ^ m := hμ_le
    _ = (2 : ℝ) ^ (-branchingExpC D * m) := one_sub_inv_rpow_eq_two_rpow hD m
    _ ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) :=
      two_rpow_branching_le_constCM hD hM ℓ

/-- **Spread-out relative cardinality bound** (end of Section 3):
If `|F_U| / |F| ≥ μ(U) > 0` and `|G| / |F| = μ(Θ) ≤ C_M * 2^{-β_M * ℓ}`, then
`|G| / |F_U| ≤ (C_M / μ(U)) * 2^{-β_M * ℓ}`. -/
theorem spread_out_relative_card {D B M H ℓ : ℕ}
    {cardG cardFU cardF μU μΘ : ℝ}
    (hFpos : 0 < cardF) (hFUpos : 0 < cardFU) (hμUpos : 0 < μU)
    (hFU_lb : μU ≤ cardFU / cardF)
    (hG_eq : cardG / cardF = μΘ)
    (hΘ_ub : μΘ ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) :
    cardG / cardFU ≤ (constCM D B M H / μU) * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  have h1 : cardG / cardFU = μΘ / (cardFU / cardF) := by
    rw [← hG_eq]
    field_simp [ne_of_gt hFpos, ne_of_gt hFUpos]
  rw [h1]
  have hRHS_nonneg : 0 ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
    unfold constCM; positivity
  calc
    μΘ / (cardFU / cardF)
        ≤ (constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) / (cardFU / cardF) :=
          div_le_div_of_nonneg_right hΘ_ub (le_of_lt (div_pos hFUpos hFpos))
    _ ≤ (constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) / μU :=
          div_le_div_of_nonneg_left hRHS_nonneg hμUpos hFU_lb
    _ = (constCM D B M H / μU) * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by ring

end

end R339

end

/-! ## R339.BoxDim -/

@[expose] public section

/-!
# R339 Section 4: Choosing the Active Levels & Upper Box Dimension Zero

Formalizes Section 4 of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*):
- Active-level recurrence `n 0 = 0`, `n (a + 1) = n a + m (B * n a)`;
- Block-density property: every block of `m(j)` consecutive levels through `N`
  contains an active level;
- Gap-growth bound `a_N ≤ a₀ + 1 + N / L₀` and asymptotic density `a_N / N → 0`;
- Upper box dimension zero: `log N_r / log(1/r) ≤ (a_{N+1} log L)/(N log b) → 0`;
- Nonatomicity: `a_N → ∞` and `L^{-a_N} → 0`;
- Existence of threshold indices `J_M` absorbing `M * C_M * j^10` into `2^{j * ε_{M,i}}`.
-/

namespace R339

open Filter Topology

noncomputable section

/-- Active-level sequence `n_0 = 0`, `n_{a+1} = n_a + m(B * n_a)`. -/
def activeLevel (B : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => activeLevel B m a + m (B * activeLevel B m a)

/-- `activeLevel` is strictly increasing whenever `m j ≥ 1` for all `j`. -/
lemma activeLevel_strictMono {B : ℕ} {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) :
    StrictMono (activeLevel B m) := by
  apply strictMono_nat_of_lt_succ
  intro a
  simp only [activeLevel]
  have := hm (B * activeLevel B m a)
  omega

/-- Lower bound `a ≤ activeLevel B m a`. -/
lemma id_le_activeLevel {B : ℕ} {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (a : ℕ) :
    a ≤ activeLevel B m a :=
  (activeLevel_strictMono hm).id_le a

/-- Count of positive active levels `≤ N`:
`a_N = |{a ∈ {1, ..., N} | activeLevel B m a ≤ N}|`. -/
def activeCount (B : ℕ) (m : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card

/-- Block-gap property: whenever `n_a ≤ N`, `B * n_a ≤ j` (with `N = j / B`),
and `m` is monotone, the next gap satisfies `n_{a+1} - n_a ≤ m j`. -/
lemma activeLevel_gap_le {B j N a : ℕ} {m : ℕ → ℕ}
    (hm_mono : Monotone m) (hN : B * N ≤ j) (ha : activeLevel B m a ≤ N) :
    activeLevel B m (a + 1) - activeLevel B m a ≤ m j := by
  simp only [activeLevel, Nat.add_sub_cancel_left]
  apply hm_mono
  exact le_trans (Nat.mul_le_mul_left B ha) hN

/-- If every gap from index `a₀` onward has length at least `L₀`, then
`activeLevel B m a ≥ (a - a₀) * L₀` for all `a ≥ a₀`. -/
lemma activeLevel_ge_mul_of_gap {B a₀ L₀ : ℕ} {m : ℕ → ℕ}
    (hgap : ∀ a, a₀ ≤ a → L₀ ≤ m (B * activeLevel B m a)) :
    ∀ k : ℕ, k * L₀ ≤ activeLevel B m (a₀ + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hgap (a₀ + k) (Nat.le_add_right a₀ k)
    have heq : activeLevel B m (a₀ + (k + 1)) =
        activeLevel B m (a₀ + k) + m (B * activeLevel B m (a₀ + k)) := rfl
    rw [heq, Nat.succ_mul]
    omega

/-- Counting bound: if every gap from `a₀` onward has length at least `L₀ ≥ 1`,
then `activeCount B m N ≤ a₀ + N / L₀`. -/
lemma activeCount_le_of_gap {B a₀ L₀ N : ℕ} {m : ℕ → ℕ}
    (hL₀ : 1 ≤ L₀) (hgap : ∀ a, a₀ ≤ a → L₀ ≤ m (B * activeLevel B m a)) :
    activeCount B m N ≤ a₀ + N / L₀ := by
  unfold activeCount
  have hsub : (Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N) ⊆
      Finset.Icc 1 (a₀ + N / L₀) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_Icc]
    refine ⟨ha.1.1, ?_⟩
    by_cases hle : a ≤ a₀
    · exact le_trans hle (Nat.le_add_right _ _)
    · push_neg at hle
      have hk : (a - a₀) * L₀ ≤ activeLevel B m a := by
        have h := activeLevel_ge_mul_of_gap hgap (a - a₀)
        rwa [Nat.add_sub_of_le (le_of_lt hle)] at h
      have hmul : (a - a₀) * L₀ ≤ N := le_trans hk ha.2
      have hdiv : a - a₀ ≤ N / L₀ := (Nat.le_div_iff_mul_le hL₀).mpr hmul
      omega
  calc
    ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card
        ≤ (Finset.Icc 1 (a₀ + N / L₀)).card := Finset.card_le_card hsub
    _ = a₀ + N / L₀ := by simp

/-- Asymptotic density zero: if `B ≥ 1`, `m j ≥ 1`, and `m(j) → ∞`, then
`a_N / N → 0` as `N → ∞`. -/
theorem activeCount_div_tendsto_zero {B : ℕ} {m : ℕ → ℕ}
    (hB : 1 ≤ B) (hm_pos : ∀ j, 1 ≤ m j) (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun N : ℕ => (activeCount B m N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀_gt⟩ := exists_nat_gt (2 / ε)
  have hL₀_pos : 1 ≤ L₀ := by
    by_contra h
    have h0 : L₀ = 0 := by omega
    rw [h0, Nat.cast_zero] at hL₀_gt
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
  rw [tendsto_atTop_atTop] at hm_top
  obtain ⟨J, hJ⟩ := hm_top L₀
  have hgap : ∀ a, J ≤ a → L₀ ≤ m (B * activeLevel B m a) := by
    intro a ha
    apply hJ
    have h1 : a ≤ activeLevel B m a := id_le_activeLevel hm_pos a
    have h2 : activeLevel B m a ≤ B * activeLevel B m a := Nat.le_mul_of_pos_left _ hB
    omega
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (2 * (J : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hcnt : activeCount B m N ≤ J + N / L₀ := activeCount_le_of_gap hL₀_pos hgap
  have hcnt_real : (activeCount B m N : ℝ) ≤ (J : ℝ) + (N : ℝ) / (L₀ : ℝ) := by
    have hdiv : ((N / L₀ : ℕ) : ℝ) ≤ (N : ℝ) / (L₀ : ℝ) := Nat.cast_div_le
    calc
      (activeCount B m N : ℝ) ≤ ((J + N / L₀ : ℕ) : ℝ) := by exact_mod_cast hcnt
      _ = (J : ℝ) + ((N / L₀ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (J : ℝ) + (N : ℝ) / (L₀ : ℝ) := by linarith
  have hdiv_bound : (activeCount B m N : ℝ) / (N : ℝ) ≤ (J : ℝ) / (N : ℝ) + 1 / (L₀ : ℝ) := by
    calc
      (activeCount B m N : ℝ) / (N : ℝ)
          ≤ ((J : ℝ) + (N : ℝ) / (L₀ : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hcnt_real (le_of_lt hNpos)
      _ = (J : ℝ) / (N : ℝ) + ((N : ℝ) / (L₀ : ℝ)) / (N : ℝ) := add_div _ _ _
      _ = (J : ℝ) / (N : ℝ) + 1 / (L₀ : ℝ) := by
            congr 1
            rw [div_right_comm, div_self (ne_of_gt hNpos)]
  have hterm1 : (J : ℝ) / (N : ℝ) < ε / 2 := by
    have hN_gt : 2 * (J : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN₀_gt (by exact_mod_cast hN0)
    rw [div_lt_iff₀ hNpos]
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hterm2 : 1 / (L₀ : ℝ) < ε / 2 := by
    have hL₀_real_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
    rw [div_lt_iff₀ hL₀_real_pos]
    have hmul := (div_lt_iff₀ hε).mp hL₀_gt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos))]
  linarith

/-- Covering-number upper box dimension bound (Section 4 display):
if `b^{-(N+1)} < r ≤ b^{-N}` (`N ≥ 1`, `b > 1`) and `1 ≤ N_r ≤ L^{a_{N+1}}`, then
`0 ≤ log N_r / log(1/r) ≤ (a_{N+1} * log L) / (N * log b)`. -/
lemma upper_box_dim_ratio_le {D B N : ℕ} {m : ℕ → ℕ} {r Nr : ℝ}
    (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hr_pos : 0 < r) (hr_le : r ≤ (digitBase B) ^ (-(N : ℤ)))
    (hNr_ge : 1 ≤ Nr)
    (hNr_le : Nr ≤ ((branchingFactor D : ℝ)) ^ (activeCount B m (N + 1))) :
    0 ≤ Real.log Nr / Real.log (1 / r) ∧
      Real.log Nr / Real.log (1 / r) ≤
        (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) /
          ((N : ℝ) * Real.log (digitBase B)) := by
  have hb_gt_one : 1 < digitBase B := by
    unfold digitBase
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
    linarith
  have hlogb_pos : 0 < Real.log (digitBase B) := Real.log_pos hb_gt_one
  have hinvr_ge : (digitBase B) ^ N ≤ 1 / r := by
    have hpow_eq : (digitBase B) ^ (-(N : ℤ)) = ((digitBase B) ^ N)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hpow_eq] at hr_le
    rw [one_div]
    exact (le_inv_comm₀ hr_pos (pow_pos (digitBase_pos B) N)).mp hr_le
  have hlog_invr_ge : (N : ℝ) * Real.log (digitBase B) ≤ Real.log (1 / r) := by
    have h := Real.log_le_log (pow_pos (digitBase_pos B) N) hinvr_ge
    rwa [Real.log_pow] at h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenom_pos : 0 < (N : ℝ) * Real.log (digitBase B) := mul_pos hNpos hlogb_pos
  have hlog_invr_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le hdenom_pos hlog_invr_ge
  have hlogNr_nonneg : 0 ≤ Real.log Nr := Real.log_nonneg hNr_ge
  have hlogNr_le : Real.log Nr ≤
      (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) := by
    have h := Real.log_le_log (by linarith) hNr_le
    rwa [Real.log_pow] at h
  refine ⟨div_nonneg hlogNr_nonneg (le_of_lt hlog_invr_pos), ?_⟩
  calc
    Real.log Nr / Real.log (1 / r)
        ≤ ((activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ)) /
            Real.log (1 / r) :=
          div_le_div_of_nonneg_right hlogNr_le (le_of_lt hlog_invr_pos)
    _ ≤ ((activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ)) /
            ((N : ℝ) * Real.log (digitBase B)) := by
          apply div_le_div_of_nonneg_left _ hdenom_pos hlog_invr_ge
          exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (branchingFactor D : ℝ) := by
                unfold branchingFactor; exact_mod_cast Nat.one_le_pow D 2 (by norm_num)
              exact this))

/-- Upper box dimension zero limit:
`(a_{N+1} * log L) / (N * log b) → 0` as `N → ∞`. -/
theorem upper_box_dim_tendsto_zero {D B : ℕ} {m : ℕ → ℕ}
    (hB : 1 ≤ B) (hm_pos : ∀ j, 1 ≤ m j) (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun N : ℕ =>
      (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) /
        ((N : ℝ) * Real.log (digitBase B))) atTop (nhds 0) := by
  have hbase := activeCount_div_tendsto_zero hB hm_pos hm_top
  have hshift : Tendsto (fun N : ℕ => (activeCount B m (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (nhds 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hNne]
  have hprod : Tendsto (fun N : ℕ =>
      ((activeCount B m (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
        (Real.log (branchingFactor D : ℝ) / Real.log (digitBase B)))
      atTop (nhds (0 * 1 * (Real.log (branchingFactor D : ℝ) / Real.log (digitBase B)))) :=
    (hshift.mul hratio).mul tendsto_const_nhds
  simp only [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN1ne]

/-- Nonatomicity: `activeCount B m N → ∞` as `N → ∞`, so cylinder masses
`L^{-a_N}` tend to `0`. -/
theorem activeCount_tendsto_atTop {B : ℕ} {m : ℕ → ℕ} (hm_pos : ∀ j, 1 ≤ m j) :
    Tendsto (activeCount B m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨activeLevel B m k, fun N hN => ?_⟩
  have hsub : Finset.Icc 1 k ⊆ (Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hle_k : activeLevel B m a ≤ activeLevel B m k :=
      (activeLevel_strictMono hm_pos).monotone ha.2
    have ha_le : a ≤ activeLevel B m a := id_le_activeLevel hm_pos a
    exact ⟨⟨ha.1, le_trans ha_le (le_trans hle_k hN)⟩, le_trans hle_k hN⟩
  calc
    k = (Finset.Icc 1 k).card := by simp
    _ ≤ ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card :=
        Finset.card_le_card hsub

/-- Cylinder mass `L^{-a_N} → 0` for `D ≥ 1`, proving nonatomicity of `μ`. -/
theorem cylinder_mass_tendsto_zero {D B : ℕ} {m : ℕ → ℕ}
    (hD : 1 ≤ D) (hm_pos : ∀ j, 1 ≤ m j) :
    Tendsto (fun N : ℕ => ((branchingFactor D : ℝ) ^ (activeCount B m N))⁻¹)
      atTop (nhds 0) := by
  have hL : (1 : ℝ) < (branchingFactor D : ℝ) := by
    have : (2 : ℝ) ≤ (branchingFactor D : ℝ) := by exact_mod_cast branchingFactor_ge_two hD
    linarith
  have hpow : Tendsto (fun k : ℕ => ((branchingFactor D : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hL)
  exact hpow.comp (activeCount_tendsto_atTop hm_pos)

/-- Threshold existence (Section 4 display): for any `ε > 0` and `A ≥ 0`,
`A * j^10 ≤ 2^{j * ε}` for all sufficiently large `j : ℕ`. -/
theorem exists_threshold_exponential_domination {ε A : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → A * (j : ℝ) ^ 10 ≤ (2 : ℝ) ^ ((j : ℝ) * ε) := by
  have hbase : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have htend : Tendsto (fun j : ℕ => (j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 10 hbase
  have hmul : Tendsto (fun j : ℕ => A * ((j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j))
      atTop (nhds (A * 0)) := tendsto_const_nhds.mul htend
  rw [mul_zero] at hmul
  have hev : ∀ᶠ j : ℕ in atTop, A * ((j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j) ≤ 1 :=
    hmul.eventually (ge_mem_nhds one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  refine ⟨J, fun j hj => ?_⟩
  have hstep := hJ j hj
  have hpow_pos : 0 < ((2 : ℝ) ^ ε) ^ j := pow_pos (by positivity) j
  have hpow_eq : ((2 : ℝ) ^ ε) ^ j = (2 : ℝ) ^ ((j : ℝ) * ε) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) j, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [← hpow_eq]
  have h1 : A * (j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j ≤ 1 := by
    simpa [mul_div_assoc] using hstep
  exact (div_le_one hpow_pos).mp h1

end

end R339

end

/-! ## R339.ActualUpperBox -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma prefixCount_exists (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):∃a:ℕ,N<n a:=⟨N+1,(Nat.lt_succ_self N).trans_le (hn.id_le _)⟩
def prefixCount (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):ℕ:=Nat.find (prefixCount_exists n hn N)
lemma prefixCount_spec (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):N<n (prefixCount n hn N):=Nat.find_spec (prefixCount_exists n hn N)
lemma prefixCount_inside (n:ℕ→ℕ)(hn:StrictMono n)(N a:ℕ)(ha:a<prefixCount n hn N):n a≤N:=by
  apply le_of_not_gt
  intro h
  exact not_lt_of_ge (Nat.find_min' (prefixCount_exists n hn N) h) ha
lemma prefixCount_le {n:ℕ→ℕ}(hn:StrictMono n)(hn0:0<n 0)(N:ℕ):prefixCount n hn N≤N:=by
  have H:∀a, a+1≤n a:=fun a=>by
    have H:=strictMono_add_gap hn 0 a
    simp only [zero_add] at H
    omega
  exact Nat.find_min' (prefixCount_exists n hn N) (by linarith [H N])

lemma prefixCount_activeCount {B:ℕ}{m:ℕ→ℕ}(hm:∀j,1≤ m j)(N:ℕ):
    prefixCount (fun a=>activeLevel B m (a+1)) ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N=
      activeCount B m N:=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let A:=prefixCount n hn N
  have hn0:0<n 0:=by
    unfold n
    exact (id_le_activeLevel hm 1)
  have hA:=prefixCount_le hn hn0 N
  have hEq:(Finset.Icc 1 N).filter (fun a=>activeLevel B m a≤N)=Finset.Icc 1 A:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨h.1.1,?_⟩
      by_contra! ha
      have hQ:A≤a-1:=Nat.le_sub_one_of_lt ha
      have H:N<n A:=prefixCount_spec n hn N
      have H2:=hn.monotone hQ
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel h.1.1]
      rw [he] at H2
      exact Nat.not_le_of_lt (H.trans_le H2) h.2
    · intro h
      have hQ:a-1<A:=(Nat.sub_lt (by omega:0<a) (by norm_num:0<1)).trans_le h.2
      have H:=prefixCount_inside n hn N (a-1) hQ
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel h.1]
      rw [he] at H
      exact ⟨⟨h.1,h.2.trans hA⟩,H⟩
  change A=activeCount B m N
  unfold activeCount
  rw [hEq,Nat.card_Icc]
  omega

def pathExtend {D A:ℕ}(w:Fin A→Word D):Paths D:=fun a=>if h:a<A then w ⟨a,h⟩ else fun _=>false
def centerFamily {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(A:ℕ):Finset (Param D):=
    Finset.univ.image (fun w:Fin A→Word D=>fun i=>digitPrefix b n (pathExtend w) i A)

lemma centerFamily_card {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(A:ℕ):
    (centerFamily (D:=D) b n A).card≤(2^D)^A:=by
  unfold centerFamily
  refine (Finset.card_image_le).trans_eq ?_
  simp [Fintype.card_fun,Fintype.card_fin]
lemma centerFamily_cover {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    digitSupport (D:=D) b n⊆⋃c∈centerFamily b n (prefixCount n hn N),closedBall c ((baseInv b)^N):=by
  rintro x ⟨ω,rfl⟩
  let A:=prefixCount n hn N
  let w:Fin A→Word D:=fun a=>ω a
  let c:Param D:=fun i=>digitPrefix b n (pathExtend w) i A
  have hc:c∈centerFamily b n A:=Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,?_⟩⟩
  rw [mem_closedBall]
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _)).mpr
  intro i
  have H:=digitPoint_split hb n hn ω i A
  have hEq:∀j<A,ω j i=pathExtend w j i:=fun j hj=>by simp [pathExtend,w,hj]
  change |digitPoint b n ω i-c i|≤(baseInv b)^N
  rw [H,show c i=digitPrefix b n ω i A from (digitPrefix_eq_of_prefix n ω (pathExtend w) i A hEq).symm,
    add_sub_cancel_left,abs_of_pos (digitTail_pos hb n hn ω i A)]
  exact (digitTail_lt_depth hb n hn ω i (prefixCount_spec n hn N)).le

/-- Strong explicit Euclidean finite-dimensional upper-box-zero
criterion: arbitrary sufficiently small radius r, finite genuine
closed balls covering the set, cardinality bounded by r^{-ε}.
Here the sup norm is used; equivalent to the Euclidean metric.
No unspecified covering-number function. -/
def UpperBoxZero {D:ℕ}(S:Set (Param D)):Prop:=
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃T:Finset (Param D),(S⊆⋃c∈T,closedBall c r)∧(T.card:ℝ)≤r^(-ε)

lemma exists_power_bracket {q r:ℝ}(hq:0<q)(hq1:q<1)(hr:0<r)(hr1:r<1):
    ∃N:ℕ,q^(N+1)<r∧r≤q^N:=by
  have H:=tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  obtain ⟨j,hj⟩:=(H.eventually (Iio_mem_nhds hr)).exists
  have hExists:∃j:ℕ,q^j<r:=⟨j,hj⟩
  let J:=Nat.find hExists
  have hJ:q^J<r:=Nat.find_spec hExists
  have hJ0:0<J:=by
    by_contra! h
    have he:J=0:=by omega
    rw [he,pow_zero] at hJ
    linarith
  obtain ⟨N,hN⟩:=Nat.exists_eq_succ_of_ne_zero hJ0.ne'
  refine ⟨N,by simpa [hN] using hJ,?_⟩
  apply le_of_not_gt
  intro h
  have H:=Nat.find_min' hExists h
  change J≤N at H
  omega

theorem actual_upperBoxZero {D B:ℕ}(hB:2≤B)(m:ℕ→ℕ)(hm:∀j,1≤ m j)
    (hmTop:Tendsto m atTop atTop):
    UpperBoxZero (digitSupport (D:=D) (2^B) (fun a=>activeLevel B m (a+1))):=by
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hb:4≤b:=by unfold b;exact (show 4=2^2 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  let q:=baseInv b
  have hq:0<q:=baseInv_pos hb
  have hq1:q<1:=baseInv_lt_one hb
  have hbr:1<(b:ℝ):=by exact_mod_cast (show 1<b by omega)
  have hlogb:0<Real.log (b:ℝ):=Real.log_pos hbr
  have hbEq:(b:ℝ)=digitBase B:=by unfold b digitBase;norm_cast
  have hFac:(branchingFactor D:ℝ)=(2:ℝ)^D:=by unfold branchingFactor;norm_cast
  intro ε hε
  have hT:=upper_box_dim_tendsto_zero (D:=D) (B:=B) (m:=m) (by omega) hm hmTop
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp (hT.eventually (Iio_mem_nhds hε))
  let N₁:=max N₀ 1
  refine ⟨q^N₁,pow_pos hq _,?_⟩
  intro r hr hrr
  have hr1:r<1:=hrr.trans_le (pow_le_one₀ hq.le hq1.le)
  obtain ⟨N,hNlow,hNup⟩:=exists_power_bracket hq hq1 hr hr1
  have hNN:N₁≤N:=by
    by_contra! h
    have H:q^N₁≤q^(N+1):=pow_le_pow_of_le_one hq.le hq1.le (by omega)
    exact not_lt_of_ge H (hNlow.trans hrr)
  let A:=prefixCount n hn (N+1)
  let U:=centerFamily (D:=D) b n A
  refine ⟨U,?_ ,?_⟩
  · intro x hx
    obtain ⟨c,hx'⟩:=mem_iUnion.mp (centerFamily_cover hb n hn (N+1) hx)
    obtain ⟨hcU,hy⟩:=mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hcU,closedBall_subset_closedBall hNlow.le hy⟩⟩
  have hN1:1≤N:=(le_max_right _ _).trans hNN
  have hNpos:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hI:=hN₀ N ((le_max_left _ _).trans hNN)
  have hAE:A=activeCount B m (N+1):=prefixCount_activeCount hm _
  rw [←hbEq,←hAE] at hI
  have hExp:(A:ℝ)*Real.log (branchingFactor D:ℝ)≤ε*((N:ℝ)*Real.log (b:ℝ)):=
    ((div_lt_iff₀ (mul_pos hNpos hlogb)).mp hI).le
  have hLog:Real.log r≤-(N:ℝ)*Real.log (b:ℝ):=by
    have H:=Real.log_le_log hr hNup
    change Real.log r≤Real.log ((baseInv b)^N) at H
    rw [Real.log_pow,baseInv,Real.log_inv,mul_neg] at H
    linarith
  have hExp':(A:ℝ)*Real.log ((2:ℝ)^D)≤-ε*Real.log r:=by
    rw [←hFac]
    nlinarith [mul_le_mul_of_nonneg_left hLog hε.le]
  have hUcard: (U.card:ℝ)≤((2:ℝ)^D)^A:=by exact_mod_cast centerFamily_card (D:=D) b n A
  refine hUcard.trans ?_
  have hBase:0<(2:ℝ)^D:=by positivity
  rw [Real.rpow_def_of_pos hr,←Real.exp_log (pow_pos hBase A),Real.log_pow]
  exact Real.exp_le_exp.mpr (by convert hExp' using 1 <;> ring)

end
end R339.Actual

end

/-! ## R339.ActualBaseCells -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prefixCode {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(N A:ℕ)(ω:Paths D):Fin D→ℕ:=
    fun i=>∑a∈Finset.range A,digitNat b (ω a i)*b^(N-n a)
def baseCell {D:ℕ}(b N:ℕ)(u:Fin D→ℕ):Set (Param D):=
    {x|∀i,(u i:ℝ)*(baseInv b)^N≤x i∧x i<((u i:ℝ)+1)*(baseInv b)^N}
lemma baseCell_measurable {D:ℕ}(b N:ℕ)(u:Fin D→ℕ):MeasurableSet (baseCell b N u):=by
  have H:baseCell b N u=⋂i:Fin D,{x| (u i:ℝ)*(baseInv b)^N≤x i∧x i<((u i:ℝ)+1)*(baseInv b)^N}:=by ext x;simp [baseCell]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const)
lemma baseCell_disjoint {D b N:ℕ}(hb:4≤b){u v:Fin D→ℕ}(h:u≠v):
    Disjoint (baseCell b N u) (baseCell b N v):=by
  rw [Set.disjoint_left]
  intro x hx hy
  apply h
  funext i
  have hQ:0<(baseInv b)^N:=pow_pos (baseInv_pos hb) _
  by_contra he
  rcases lt_or_gt_of_ne he with H|H
  · have h1:((u i:ℝ)+1)≤(v i:ℝ):=by exact_mod_cast H
    exact (not_lt_of_ge (hy i).1) ((hx i).2.trans_le (mul_le_mul_of_nonneg_right h1 hQ.le))
  · have h1:((v i:ℝ)+1)≤(u i:ℝ):=by exact_mod_cast H
    exact (not_lt_of_ge (hx i).1) ((hy i).2.trans_le (mul_le_mul_of_nonneg_right h1 hQ.le))

lemma digitPrefix_eq_grid {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(N A:ℕ)(ω:Paths D)(i:Fin D)
    (hA:∀a<A,n a≤N):
    digitPrefix b n ω i A=(prefixCode b n N A ω i:ℝ)*(baseInv b)^N:=by
  unfold digitPrefix prefixCode
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have H:=hA a (Finset.mem_range.mp ha)
  unfold digitTerm baseInv
  rw [mul_assoc,inv_pow]
  congr 1
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  rw [inv_pow]
  -- both sides are equal as powers by splitting the exponent
  have he:(b:ℝ)^N=(b:ℝ)^(n a)*(b:ℝ)^(N-n a):=by rw [←pow_add,Nat.add_sub_of_le H]
  rw [he]
  field_simp [hbR.ne']


lemma digitPoint_mem_baseCell {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω:Paths D):
    digitPoint b n ω∈baseCell b N (prefixCode b n N (prefixCount n hn N) ω):=by
  intro i
  let A:=prefixCount n hn N
  have hA:∀a<A,n a≤N:=prefixCount_inside n hn N
  have H:=digitPoint_split hb n hn ω i A
  rw [digitPrefix_eq_grid hb n N A ω i hA] at H
  change (prefixCode b n N A ω i:ℝ)*(baseInv b)^N≤digitPoint b n ω i ∧
    digitPoint b n ω i<((prefixCode b n N A ω i:ℝ)+1)*(baseInv b)^N
  rw [H,add_mul,one_mul]
  exact ⟨le_add_of_nonneg_right (digitTail_pos hb n hn ω i A).le,
    add_lt_add_right (digitTail_lt_depth hb n hn ω i (prefixCount_spec n hn N)) _⟩

lemma digitPoint_first_gap {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)(i:Fin D)
    {a:ℕ}(hPre:∀j<a,ω j i=ξ j i)(hA:ω a i≠ξ a i):
    (baseInv b)^(n a) < |digitPoint b n ω i-digitPoint b n ξ i|:=by
  have hb4:4≤b:=by omega
  have hPrefix:=digitPrefix_eq_of_prefix n ω ξ i a hPre (b:=b)
  have h1:=digitPoint_split hb4 n hn ω i (a+1)
  have h2:=digitPoint_split hb4 n hn ξ i (a+1)
  rw [digitPrefix_succ] at h1 h2
  have ht1:=digitTail_pos hb4 n hn ω i (a+1)
  have ht2:=digitTail_pos hb4 n hn ξ i (a+1)
  have hd1:=digitTail_lt_depth hb4 n hn ω i (hn (Nat.lt_succ_self a))
  have hd2:=digitTail_lt_depth hb4 n hn ξ i (hn (Nat.lt_succ_self a))
  have hq:=pow_pos (baseInv_pos hb4) (n a)
  have hbR:5≤(b:ℝ):=by exact_mod_cast hb
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  cases hω:ω a i <;> cases hξ:ξ a i
  · exact (hA (hω.trans hξ.symm)).elim
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    have H:(baseInv b)^(n a)<digitPoint b n ξ i-digitPoint b n ω i:=by
      nlinarith [mul_le_mul_of_nonneg_right (show 2≤(b:ℝ)-3 by linarith) hq.le]
    exact H.trans_le (by simpa [neg_sub] using neg_le_abs (digitPoint b n ω i-digitPoint b n ξ i))
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    have H:(baseInv b)^(n a)<digitPoint b n ω i-digitPoint b n ξ i:=by
      nlinarith [mul_le_mul_of_nonneg_right (show 2≤(b:ℝ)-3 by linarith) hq.le]
    exact H.trans_le (le_abs_self _)
  · exact (hA (hω.trans hξ.symm)).elim

lemma baseCell_point_prefix_iff {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω ξ:Paths D):
    digitPoint b n ξ∈baseCell b N (prefixCode b n N (prefixCount n hn N) ω)↔
      ξ∈prefixCylinder (prefixCount n hn N) ω:=by
  have hb4:4≤b:=by omega
  let A:=prefixCount n hn N
  have hω:=digitPoint_mem_baseCell hb4 n hn N ω
  constructor
  · intro hCell
    intro a ha
    funext i
    by_contra h
    have he:∃j:ℕ,ω j i≠ξ j i:=⟨a,Ne.symm h⟩
    let j:=Nat.find he
    have hj:=Nat.find_spec he
    have hjPre:∀k<j,ω k i=ξ k i:=fun k hk=>by
      by_contra H
      exact not_lt_of_ge (Nat.find_min' he H) hk
    have hjA:j<A:=(Nat.find_min' he (Ne.symm h)).trans_lt ha
    have hN:=prefixCount_inside n hn N j hjA
    have hGap:=digitPoint_first_gap hb n hn ω ξ i hjPre hj
    have hPow:(baseInv b)^N≤(baseInv b)^(n j):=
      pow_le_pow_of_le_one (baseInv_pos hb4).le (baseInv_lt_one hb4).le hN
    have hclose:|digitPoint b n ω i-digitPoint b n ξ i|<(baseInv b)^N:=by
      have h1:=(hω i)
      have h2:=(hCell i)
      simp only [add_mul,one_mul] at h1 h2
      exact abs_lt.mpr ⟨by linarith [h1.1,h1.2,h2.1,h2.2],by linarith [h1.1,h1.2,h2.1,h2.2]⟩
    exact (not_lt_of_ge (hPow.trans hGap.le)) hclose
  · intro h
    have he:prefixCode b n N A ω=prefixCode b n N A ξ:=by
      funext i
      unfold prefixCode
      apply Finset.sum_congr rfl
      intro a ha
      rw [congrFun (h a (Finset.mem_range.mp ha)) i]
    rw [he]
    exact digitPoint_mem_baseCell hb4 n hn N ξ

lemma digitLaw_baseCell_mass {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω:Paths D):
    digitLaw b n (baseCell b N (prefixCode b n N (prefixCount n hn N) ω))=
      (((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous (by omega:4≤b) n hn).measurable (baseCell_measurable _ _ _)]
  have he:(digitPoint b n)⁻¹' baseCell b N (prefixCode b n N (prefixCount n hn N) ω)=
      prefixCylinder (prefixCount n hn N) ω:=by ext ξ;exact baseCell_point_prefix_iff hb n hn N ω ξ
  rw [he,prefixCylinder_mass]

def baseFamily {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):Finset (Fin D→ℕ):=
    Finset.univ.image (fun w:Fin (prefixCount n hn N)→Word D=>prefixCode b n N (prefixCount n hn N) (pathExtend w))
lemma prefixCode_extend_injective {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    Function.Injective (fun w:Fin (prefixCount n hn N)→Word D=>prefixCode b n N (prefixCount n hn N) (pathExtend w)):=by
  intro u v huv
  have H:=digitPoint_mem_baseCell (by omega:4≤b) n hn N (pathExtend v)
  change prefixCode b n N (prefixCount n hn N) (pathExtend u)=prefixCode b n N (prefixCount n hn N) (pathExtend v) at huv
  rw [←huv] at H
  have hP:=(baseCell_point_prefix_iff hb n hn N (pathExtend u) (pathExtend v)).mp H
  funext j
  have H:=hP j.val j.isLt
  simpa [pathExtend,j.isLt] using H.symm
lemma baseFamily_card {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    (baseFamily (D:=D) b n hn N).card=(2^D)^(prefixCount n hn N):=by
  unfold baseFamily
  rw [Finset.card_image_of_injective _ (prefixCode_extend_injective hb n hn N)]
  simp [Fintype.card_fun,Fintype.card_fin]
lemma baseFamily_cover {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    digitSupport (D:=D) b n⊆⋃u∈baseFamily b n hn N,baseCell b N u:=by
  rintro x ⟨ω,rfl⟩
  let A:=prefixCount n hn N
  let w:Fin A→Word D:=fun j=>ω j
  let u:=prefixCode b n N A (pathExtend w)
  have hu:u∈baseFamily b n hn N:=Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have he:u=prefixCode b n N A ω:=by
    funext i
    unfold u prefixCode
    apply Finset.sum_congr rfl
    intro j hj
    rw [show pathExtend w j i=ω j i from by simp [pathExtend,w,Finset.mem_range.mp hj]]
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,he.symm ▸ digitPoint_mem_baseCell hb n hn N ω⟩⟩
lemma baseFamily_measure {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)
    {T:Finset (Fin D→ℕ)}(hT:T⊆baseFamily b n hn N):
    digitLaw b n (⋃u∈T,baseCell b N u)=
      (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  rw [measure_biUnion_finset (fun u hu v hv hne=>baseCell_disjoint (by omega:4≤b) hne)
    (fun u _=>baseCell_measurable b N u)]
  have H:∀u∈T,digitLaw b n (baseCell b N u)=(((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
    intro u hu
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp (hT hu)
    rw [←he,digitLaw_baseCell_mass hb n hn N (pathExtend w)]
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
end
end R339.Actual

end

/-! ## R339.ActualBranchTree -/

@[expose] public section
namespace R339.Actual
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {ι:Type*}[Fintype ι][Nonempty ι][DecidableEq ι]

def treeMark {A:ℕ}(T:Finset (Fin A→ι))(u:Fin A→ι)(j:Fin A):Prop:=
    ∃v:ι,∀w∈T,(∀i:Fin A,i.val<j.val→w i=u i)→w j≠v
def treeMarks {A:ℕ}(T:Finset (Fin A→ι))(u:Fin A→ι):ℕ:=
    ∑j:Fin A,if treeMark T u j then 1 else 0
def rootChild {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι):Finset (Fin A→ι):=
    Finset.univ.filter fun t=>Fin.cons v t∈T
def rootLabels {A:ℕ}(T:Finset (Fin (A+1)→ι)):Finset ι:=
    Finset.univ.filter fun v=>(rootChild T v).Nonempty

lemma rootChild_mem {A:ℕ}{T:Finset (Fin (A+1)→ι)}{v:ι}{t:Fin A→ι}:
    t∈rootChild T v↔Fin.cons v t∈T:=by simp [rootChild]
lemma rootLabels_mem {A:ℕ}{T:Finset (Fin (A+1)→ι)}{v:ι}:
    v∈rootLabels T↔∃t:Fin A→ι,Fin.cons v t∈T:=by simp [rootLabels,Finset.Nonempty,rootChild_mem]
lemma treeMark_root {A:ℕ}(T:Finset (Fin (A+1)→ι))(u:Fin (A+1)→ι):
    treeMark T u 0↔(rootLabels T).card<Fintype.card ι:=by
  have he:treeMark T u 0↔∃v:ι,v∉rootLabels T:=by
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v,?_⟩
      intro h
      rcases rootLabels_mem.mp h with ⟨t,ht⟩
      exact (hv _ ht (fun i hi=>by exact (Nat.not_lt_zero i.val hi).elim)) (Fin.cons_zero _ _)
    · rintro ⟨v,hv⟩
      refine ⟨v,?_⟩
      intro w hw _ he
      apply hv
      refine rootLabels_mem.mpr ⟨Fin.tail w,?_⟩
      have H:Fin.cons (w 0) (Fin.tail w)=w:=Fin.cons_self_tail w
      rwa [←he,H]
  rw [he]
  constructor
  · rintro ⟨v,hv⟩
    have H:rootLabels T⊂Finset.univ:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun h=>hv (h ▸ Finset.mem_univ v)⟩
    simpa using Finset.card_lt_card H
  · intro h
    by_cases hNot:∃v:ι,v∉rootLabels T
    · exact hNot
    have hh : ∀v:ι, v∈rootLabels T := by
      intro v
      by_contra hv
      exact hNot ⟨v,hv⟩
    have H:rootLabels T=Finset.univ:=Finset.eq_univ_of_forall hh
    simp [H] at h
lemma treeMark_tail {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι)(u:Fin A→ι)(j:Fin A):
    treeMark T (Fin.cons v u) j.succ↔treeMark (rootChild T v) u j:=by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    intro t ht hAgree
    have H:∀i:Fin (A+1),i.val<j.succ.val→(@Fin.cons A (fun _=>ι) v t) i=(@Fin.cons A (fun _=>ι) v u) i:=by
      intro i
      refine Fin.cases ?_ (fun k=>?_) i
      · intro _;simp
      · intro hi
        have hi':k.val<j.val:=by simpa using hi
        exact hAgree k hi'
    exact hw _ (rootChild_mem.mp ht) H
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    intro t ht hAgree
    have hHead:t 0=v:=by simpa using hAgree 0 (by simp)
    let z:=Fin.tail t
    have he:Fin.cons v z=t:=by rw [←hHead,Fin.cons_self_tail]
    have hZ:z∈rootChild T v:=rootChild_mem.mpr (he.symm ▸ ht)
    have H:∀i:Fin A,i.val<j.val→z i=u i:=fun i hi=>by
      have H:=hAgree i.succ (by simpa using hi)
      exact H
    exact hw z hZ H
lemma treeMarks_succ {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι)(u:Fin A→ι):
    treeMarks T (Fin.cons v u)=(if (rootLabels T).card<Fintype.card ι then 1 else 0)+treeMarks (rootChild T v) u:=by
  unfold treeMarks
  rw [Fin.sum_univ_succ]
  simp_rw [treeMark_root,treeMark_tail]

def headTailEquiv(A:ℕ): (Fin (A+1)→ι) ≃ ι×(Fin A→ι) where
  toFun u:=(u 0,Fin.tail u)
  invFun p:=Fin.cons p.1 p.2
  left_inv:=Fin.cons_self_tail
  right_inv:=fun p=>by ext <;> simp

lemma rootChildren_card {A:ℕ}(T:Finset (Fin (A+1)→ι)):
    T.card=∑v∈rootLabels T,(rootChild T v).card:=by
  have he:T.card=∑w:Fin (A+1)→ι,if w∈T then (1:ℕ) else 0:=by simp
  rw [he]
  have hSum:(∑w:Fin (A+1)→ι,if w∈T then (1:ℕ) else 0)=
      ∑p:ι×(Fin A→ι),if Fin.cons p.1 p.2∈T then 1 else 0:=by
    apply Fintype.sum_equiv (headTailEquiv A)
    intro w
    simp [headTailEquiv,Fin.cons_self_tail]
  rw [hSum,Fintype.sum_prod_type]
  have hI(v:ι):(∑u:Fin A→ι,if Fin.cons v u∈T then 1 else 0)=(rootChild T v).card:=by simp [rootChild,Finset.sum_boole]
  simp_rw [hI]
  rw [←Finset.sum_subset (Finset.subset_univ (rootLabels T))]
  intro v _ hv
  apply Finset.card_eq_zero.mpr
  by_contra h
  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr h⟩)

/-- Sharp elementary marked-branch budget for an actual family of
finite paths. No assigned leaf weights are hypotheses: the proof is
induction on roots and averages, charging every parent missing a child. -/
theorem actual_branching_card {A m:ℕ}(hL:2≤Fintype.card ι)(T:Finset (Fin A→ι))
    (hMark:∀w∈T,m≤treeMarks T w):
    (T.card:ℝ)≤(Fintype.card ι:ℝ)^A*(1-(Fintype.card ι:ℝ)⁻¹)^m:=by
  let L:ℝ:=Fintype.card ι
  have hL2:2≤L:=by unfold L;exact_mod_cast hL
  have hLp:0<L:=by linarith
  let p:ℝ:=1-L⁻¹
  have hp:0<p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hp1:p≤1:=by unfold p;linarith [inv_nonneg.mpr hLp.le]
  change (T.card:ℝ)≤L^A*p^m
  induction A generalizing m with
  | zero =>
    by_cases hT:T.Nonempty
    · obtain ⟨w,hw⟩:=hT
      have hm:m=0:=by have H:=hMark w hw;simpa [treeMarks] using H
      rw [hm,pow_zero,pow_zero,mul_one]
      exact_mod_cast (T.card_le_univ.trans_eq (by simp))
    · have hT0:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
      rw [hT0,Finset.card_empty,Nat.cast_zero]
      positivity
  | succ A ih =>
    by_cases hm:m=0
    · rw [hm,pow_zero,mul_one]
      unfold L
      exact_mod_cast (T.card_le_univ.trans_eq (by simp [Fintype.card_fun]))
    have hm0:0 < m :=Nat.pos_of_ne_zero hm
    let ℛ:=rootLabels T
    have hR:ℛ.card≤Fintype.card ι:=ℛ.card_le_univ
    by_cases hmiss:ℛ.card<Fintype.card ι
    · have hChild:∀v∈ℛ, ((rootChild T v).card:ℝ)≤L^A*p^(m-1):=by
        intro v hv
        apply ih
        intro u hu
        have H:=hMark (Fin.cons v u) (rootChild_mem.mp hu)
        rw [treeMarks_succ,if_pos hmiss] at H
        omega
      rw [rootChildren_card]
      push_cast
      have H:=Finset.sum_le_sum hChild
      rw [Finset.sum_const,nsmul_eq_mul] at H
      have hR':(ℛ.card:ℝ)≤L-1:=by
        have HH:ℛ.card+1≤Fintype.card ι:=hmiss
        have Hr: (ℛ.card:ℝ)+1≤L:=by unfold L;exact_mod_cast HH
        linarith
      push_cast at *
      calc
        _≤(ℛ.card:ℝ)*(L^A*p^(m-1)):=H
        _≤(L-1)*(L^A*p^(m-1)):=mul_le_mul_of_nonneg_right hR' (by positivity)
        _=L^(A+1)*p^m:=by
          have hmul : L*p=L-1 := by
            unfold p
            rw [mul_sub, mul_one, mul_inv_cancel₀ hLp.ne']
          have he : p^m = p^(m-1)*p := by rw [←pow_succ, Nat.sub_add_cancel hm0]
          rw [he,pow_succ L,←hmul]
          ring
    · have hChild:∀v∈ℛ, ((rootChild T v).card:ℝ)≤L^A*p^m:=by
        intro v hv
        apply ih
        intro u hu
        have H:=hMark (Fin.cons v u) (rootChild_mem.mp hu)
        rw [treeMarks_succ,if_neg hmiss,zero_add] at H
        exact H
      rw [rootChildren_card]
      push_cast
      have H:=Finset.sum_le_sum hChild
      rw [Finset.sum_const,nsmul_eq_mul] at H
      calc
        _≤(ℛ.card:ℝ)*(L^A*p^m):=H
        _≤L*(L^A*p^m):=mul_le_mul_of_nonneg_right (by unfold L; exact_mod_cast hR) (by positivity)
        _=L^(A+1)*p^m:=by rw [pow_succ];ring
end
end R339.Actual

end

/-! ## R339.ActualMissingChild -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def scalarDot {D:ℕ}(v x:Param D):ℝ:=∑i,v i*x i
def unitL1 {D:ℕ}(v:Param D):Prop:=(∑i,|v i|)=1
def actualSingular {D:ℕ}(Θ:Set (Param D))(x:Param D)(r β:ℝ):Prop:=
  ∃ v:Param D,∃ u:ℝ,unitL1 v ∧ ∀y∈Θ,dist y x<r/(D+1)→|scalarDot v y-u|≤β*r

def cornerMax {D:ℕ}(v:Param D):Word D := fun i=>decide (0≤v i)
def cornerMin {D:ℕ}(v:Param D):Word D := fun i=>!(cornerMax v i)
def childCenter {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(w:Word D):Param D:=
  fun i=>digitPrefix b n ω i a+(digitNat b (w i):ℝ)*(baseInv b)^(n a)

lemma scalarDot_sub {D:ℕ}(v x y:Param D):
    scalarDot v (x-y)=scalarDot v x-scalarDot v y:=by
  unfold scalarDot
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma actual_corner_gap {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(v:Param D)(hv:unitL1 v):
    scalarDot v (childCenter b n ω a (cornerMax v))-
    scalarDot v (childCenter b n ω a (cornerMin v))=((b:ℝ)-3)*(baseInv b)^(n a):=by
  rw [←scalarDot_sub]
  unfold scalarDot
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  have H:∀i:Fin D,v i*((childCenter b n ω a (cornerMax v)-childCenter b n ω a (cornerMin v)) i)
      = |v i| *(((b:ℝ)-3)*(baseInv b)^(n a)):=by
    intro i
    change v i * (childCenter b n ω a (cornerMax v) i-childCenter b n ω a (cornerMin v) i)=_
    by_cases h:0≤v i
    · simp [childCenter,cornerMin,cornerMax,h,digitNat,hDigits,abs_of_nonneg h]
      ring_nf <;> simp
    · simp [childCenter,cornerMin,cornerMax,h,digitNat,hDigits,abs_of_neg (lt_of_not_ge h)]
      ring
  rw [Finset.sum_congr rfl (fun i _=>H i),←Finset.sum_mul,hv,one_mul]

lemma dot_error_lt {D:ℕ}(v x y:Param D)(hv:unitL1 v){e:ℝ}
    (he:0<e)(h:∀i,|x i-y i|<e):
    |scalarDot v x-scalarDot v y|<e:=by
  rw [←scalarDot_sub]
  unfold scalarDot
  calc
    _ ≤ ∑i, |v i*((x-y) i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑i, |v i| *|x i-y i| := by simp [abs_mul]
    _ < ∑i, |v i| *e := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_le_mul_of_nonneg_left (h i).le (abs_nonneg _)
      · have hex:∃i:Fin D,0 < |v i| := by
          by_contra! ht
          have hzero:∑i,|v i|=0:=Finset.sum_eq_zero (fun i _=>le_antisymm (ht i) (abs_nonneg _))
          unfold unitL1 at hv
          linarith
        obtain ⟨i,hi⟩:=hex
        exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
    _ = e := by rw [←Finset.sum_mul,hv,one_mul]

lemma childCenter_error {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    (a:ℕ)(w:Word D)(hξ:ξ∈prefixCylinder a ω)(hw:ξ a=w)(i:Fin D):
    |digitPoint b n ξ i-childCenter b n ω a w i|<(baseInv b)^(n a):=by
  rw [digitPoint_split hb n hn ξ i (a+1),digitPrefix_succ,childCenter,
    digitPrefix_eq_of_prefix n ξ ω i a (fun j hj=>congrFun (hξ j hj) i) (b:=b)]
  simp only [digitTerm,hw,add_sub_cancel_left,abs_of_pos (digitTail_pos hb n hn ξ i (a+1))]
  exact digitTail_lt_depth hb n hn ξ i (hn (Nat.lt_succ_self a))

/-- Actual geometric missing-child step, measured against an arbitrary
subset of the genuine compact digit support, using every affine normal
and not merely a preassigned combinatorial branching premise. -/
theorem actual_missing_child {D b:ℕ}(hb:8≤b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (ω:Paths D){a h:ℕ}{r β:ℝ}(hh:h<n a)(hr:(baseInv b)^h<r/(D+1))
    (hβ:β*r≤((baseInv b)^(n a))) (hs:actualSingular Θ (digitPoint b n ω) r β):
    ∃w:Word D, ∀ξ∈prefixCylinder a ω, ξ a=w→digitPoint b n ξ∉Θ:=by
  have hb4:4≤b:=by omega
  obtain ⟨v,u,hv,hSing⟩:=hs
  let x:=childCenter b n ω a (cornerMax v)
  let y:=childCenter b n ω a (cornerMin v)
  let e:ℝ:=(baseInv b)^(n a)
  have he:0<e:=pow_pos (baseInv_pos hb4) _
  have hbR:8≤(b:ℝ):=by exact_mod_cast hb
  have hGap:scalarDot v x-scalarDot v y=((b:ℝ)-3)*e:=actual_corner_gap hb4 n ω a v hv
  have hExist: ∃w:Word D, 2*e≤|scalarDot v (childCenter b n ω a w)-u|:=by
    by_cases hx:2*e≤|scalarDot v x-u|
    · exact ⟨cornerMax v,hx⟩
    · have hx': |scalarDot v x-u|<2*e:=lt_of_not_ge hx
      refine ⟨cornerMin v,?_⟩
      change 2*e≤|scalarDot v y-u|
      by_contra! hy
      have hX:=abs_lt.mp hx'
      have hY:=abs_lt.mp hy
      nlinarith [mul_nonneg (show 0≤(b:ℝ)-8 by linarith) he.le]
  obtain ⟨w,hw⟩:=hExist
  refine ⟨w,?_⟩
  intro ξ hξ hξw hmem
  have hball:dist (digitPoint b n ξ) (digitPoint b n ω)<r/(D+1):=
    (digitPoint_dist_prefix hb4 n hn ω ξ hh hξ).trans_lt hr
  have hErr:|scalarDot v (digitPoint b n ξ)-scalarDot v (childCenter b n ω a w)|<e:=
    dot_error_lt v _ _ hv he (childCenter_error hb4 n hn ω ξ a w hξ hξw)
  have hstrip:=hSing (digitPoint b n ξ) hmem hball
  have hAbs:|scalarDot v (childCenter b n ω a w)-u|≤
    |scalarDot v (digitPoint b n ξ)-u|+|scalarDot v (digitPoint b n ξ)-scalarDot v (childCenter b n ω a w)|:=by
    have H:=abs_add_le (scalarDot v (digitPoint b n ξ)-u)
      (scalarDot v (childCenter b n ω a w)-scalarDot v (digitPoint b n ξ))
    convert H using 1
    · ring_nf
    · rw [abs_sub_comm (scalarDot v (childCenter b n ω a w)) _]
  linarith
end
end R339.Actual

end

/-! ## R339.ActualScaleCount -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def dyScale(i:ℕ):ℝ:=((2:ℝ)⁻¹)^i
def offsetG(D:ℕ):ℕ:=D+2
def singularDepth (D B i:ℕ):ℕ:=(i+offsetG D)/B+1
def scaleBudgetK (B M:ℕ):ℕ:=B*(M+1)
def scaleBudgetH (D B M:ℕ):ℕ:=B*(M+1)+offsetG D+1
def geomBeta (D B M:ℕ):ℝ:=dyScale (offsetG D+B*(M+1))
def spreadBeta (D B M:ℕ):ℝ:=min (geomBeta D B M)
    (min ((-Real.log (1-((2:ℝ)^D)⁻¹))/(Real.log 2*(scaleBudgetK B M:ℝ))) (1/2))
def spreadConst (D B M:ℕ):ℝ:=(2:ℝ)^((spreadBeta D B M)*(scaleBudgetH D B M:ℝ))

lemma dyScale_eq_base (B N:ℕ):dyScale (B*N)=(baseInv (2^B))^N:=by
  unfold dyScale baseInv
  push_cast
  rw [pow_mul,inv_pow]

lemma G_pow_gt (D:ℕ):(D:ℝ)+1<(2:ℝ)^(offsetG D):=by
  unfold offsetG
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [show D+1+2=(D+2)+1 by omega,pow_succ]
    push_cast
    have H:1≤(2:ℝ)^(D+2):=one_le_pow₀ (by norm_num)
    linarith

lemma depth_inside_ball (D B i:ℕ)(hB:0<B):
    (baseInv (2^B))^(singularDepth D B i)<dyScale i/(D+1):=by
  rw [←dyScale_eq_base]
  have hNat:i+offsetG D≤B*singularDepth D B i:=by
    unfold singularDepth
    have H:=Nat.mod_lt (i+offsetG D) hB
    have H2:=Nat.mod_add_div (i+offsetG D) B
    rw [Nat.mul_add,mul_one]
    omega
  have H:dyScale (B*singularDepth D B i)≤dyScale (i+offsetG D):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hNat
  refine H.trans_lt ?_
  unfold dyScale
  rw [pow_add]
  apply (lt_div_iff₀ (by positivity:(0:ℝ)<D+1)).mpr
  have hG:=G_pow_gt D
  have hGpos:0<(2:ℝ)^(offsetG D):=by positivity
  rw [inv_pow]
  rw [mul_assoc]
  conv_rhs=>rw [←mul_one (((2:ℝ)^i)⁻¹)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [mul_comm,inv_pow,←div_eq_mul_inv]
  exact (div_lt_one hGpos).mpr hG

lemma beta_le_child_scale (D B i M a:ℕ)(hB:0<B)
    (ha:a≤ singularDepth D B i+M):
    geomBeta D B M*dyScale i≤(baseInv (2^B))^a:=by
  have hNat:B*a≤ i+offsetG D+B*(M+1):=by
    have h:=Nat.mul_le_mul_left B ha
    unfold singularDepth at h
    rw [Nat.mul_add,Nat.mul_add,mul_one] at h
    have H:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H
    rw [Nat.mul_add,mul_one]
    omega
  rw [←dyScale_eq_base]
  unfold geomBeta dyScale
  rw [←pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

lemma nextActive_le {B:ℕ}{m:ℕ→ℕ}(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    {j N h:ℕ}(hN:B*N≤j)(hh:h≤N):
    activeLevel B m (prefixCount (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) h+1)≤h+m j:=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let a:=prefixCount n hn h
  have hPrev:activeLevel B m a≤h:=by
    by_cases ha:a=0
    · simp [ha,activeLevel]
    · have hInside:=prefixCount_inside n hn h (a-1) (by omega)
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel (by omega:1≤a)]
      rwa [he] at hInside
  change activeLevel B m (a+1)≤h+m j
  rw [activeLevel]
  have hstep:=hmono ((Nat.mul_le_mul_left B (hPrev.trans hh)).trans hN)
  omega

lemma depth_late_count (D B M N:ℕ)(hB:0<B):
    ((Finset.range (B*N+1)).filter fun i=>N-M< singularDepth D B i).card≤ scaleBudgetH D B M:=by
  let l:=B*N-(B*(M+1)+offsetG D)
  have hSub:((Finset.range (B*N+1)).filter fun i=>N-M< singularDepth D B i)⊆Finset.Icc l (B*N):=by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    refine ⟨?_,by omega⟩
    unfold singularDepth at hi
    have H:=Nat.mul_le_mul_left B (show N-M≤(i+offsetG D)/B by omega)
    have H2:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H2
    unfold l
    by_cases hMN:M≤N
    · rw [Nat.mul_sub_left_distrib] at H
      have H3:=Nat.mul_le_mul_left B hMN
      rw [Nat.mul_add,mul_one]
      omega
    · have H3:=Nat.mul_le_mul_left B (show N≤M by omega)
      rw [Nat.mul_add,mul_one]
      omega
  refine (Finset.card_le_card hSub).trans ?_
  rw [Nat.card_Icc]
  unfold l scaleBudgetH
  omega

lemma depth_fiber_count (D B M n:ℕ)(hB:0<B)
    (S:Finset ℕ)(h:∀i∈S,singularDepth D B i<n ∧ n≤ singularDepth D B i+M):
    S.card≤ scaleBudgetK B M:=by
  let lo:=B*(n-(M+1))-offsetG D
  let hi:=B*n
  -- shift by the common offset instead of clipping the upper endpoint
  have hInj:Function.Injective (fun i:ℕ=>i+offsetG D):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+offsetG D)⊆Finset.Ico (B*(n-(M+1))) (B*n):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    have H:=h i hi
    unfold singularDepth at H
    simp only [Finset.mem_Ico]
    have H1:=Nat.mul_le_mul_left B (show n-(M+1)≤(i+offsetG D)/B from Nat.sub_le_iff_le_add.mpr (by linarith [H.2]))
    have H2:=Nat.div_mul_le_self (i+offsetG D) B
    rw [mul_comm] at H2
    have H3:=Nat.mul_le_mul_left B (show (i+offsetG D)/B+1≤n by omega)
    have H4:=Nat.mod_lt (i+offsetG D) hB
    have H5:=Nat.mod_add_div (i+offsetG D) B
    rw [Nat.mul_add,mul_one] at H3
    exact ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Ico,Nat.mul_sub_left_distrib] at H
  unfold scaleBudgetK
  omega
end
end R339.Actual

end

/-! ## R339.ActualRetained -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def pathRestrict {D:ℕ}(A:ℕ)(ω:Paths D):Fin A→Word D:=fun j=>ω j

def retained {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(Θ:Set (Param D))(A:ℕ):Finset (Fin A→Word D):=
    Finset.univ.filter fun w=>∃ω:Paths D,digitPoint b n ω∈Θ∧pathRestrict A ω=w

lemma retained_mem {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{w:Fin A→Word D}:
    w∈retained b n Θ A↔∃ω:Paths D,digitPoint b n ω∈Θ∧pathRestrict A ω=w:=by simp [retained]

lemma retained_mark {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{ω:Paths D}{a:Fin A}
    (h:∃w:Word D,∀ξ∈prefixCylinder a.val ω,ξ a.val=w→digitPoint b n ξ∉Θ):
    treeMark (retained b n Θ A) (pathRestrict A ω) a:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨v,?_⟩
  intro w hw hEq hwv
  obtain ⟨ξ,hξ,he⟩:=retained_mem.mp hw
  apply hv ξ _ _ hξ
  · intro j hj
    let i:Fin A:=⟨j,hj.trans a.isLt⟩
    have H:=hEq i hj
    rw [←he] at H
    exact H
  · rwa [←he] at hwv

lemma retained_measure_le {D b:ℕ}(hb:5 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (hΘ:MeasurableSet Θ)(N:ℕ):
    digitLaw b n Θ  ≤  ((retained b n Θ (prefixCount n hn N)).card:ℝ≥0∞)*
      (((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  let A:=prefixCount n hn N
  let T:=retained b n Θ A
  let U:=T.image (fun w=>prefixCode b n N A (pathExtend w))
  have hU:U⊆baseFamily b n hn N:=by
    intro u hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have hSub:(digitPoint b n)⁻¹' Θ⊆(digitPoint b n)⁻¹' (⋃u∈U,baseCell b N u):=by
    intro ω hω
    let w:=pathRestrict A ω
    have hw:w∈T:=retained_mem.mpr ⟨ω,hω,rfl⟩
    let u:=prefixCode b n N A (pathExtend w)
    have hu:u∈U:=Finset.mem_image.mpr ⟨w,hw,rfl⟩
    have hEq:prefixCode b n N A ω=u:=by
      funext i
      unfold prefixCode u
      apply Finset.sum_congr rfl
      intro a ha
      simp [pathExtend,pathRestrict,w,Finset.mem_range.mp ha]
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,hEq ▸ digitPoint_mem_baseCell (by omega:4 ≤ b) n hn N ω⟩⟩
  have hUnion:MeasurableSet (⋃u∈U,baseCell b N u):=MeasurableSet.biUnion U.countable_toSet (fun i _=>baseCell_measurable _ _ _)
  have hmap:= (digitPoint_continuous (D:=D) (by omega:4 ≤ b) n hn).measurable
  calc
    digitLaw b n Θ = pathMeasure D ((digitPoint b n)⁻¹'Θ):=Measure.map_apply hmap hΘ
    _  ≤  pathMeasure D ((digitPoint b n)⁻¹'(⋃u∈U,baseCell b N u)):=measure_mono hSub
    _ = digitLaw b n (⋃u∈U,baseCell b N u):=(Measure.map_apply hmap hUnion).symm
    _ = (U.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A:=baseFamily_measure hb n hn N hU
    _ = _ :=by rw [Finset.card_image_of_injective _ (prefixCode_extend_injective hb n hn N)]

lemma charge_budget {ι:Type*}[Fintype ι][Nonempty ι][DecidableEq ι]
    {A K:ℕ}(T:Finset (Fin A→ι))(w:Fin A→ι)(S:Finset ℕ)(f:ℕ→Fin A)
    (hMark:∀j∈S,treeMark T w (f j))
    (hFiber:∀a:Fin A,(S.filter fun j=>f j=a).card ≤ K):
    S.card ≤ K*treeMarks T w:=by
  let marks:Finset (Fin A):=Finset.univ.filter fun j=>treeMark T w j
  have hI:∀a:Fin A, (S.filter fun j=>f j=a).card ≤ if treeMark T w a then K else 0:=by
    intro a
    split_ifs with ha
    · exact hFiber a
    · have he:S.filter (fun j=>f j=a)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have H:=Finset.mem_filter.mp hi
        exact ha (H.2 ▸ hMark i H.1)
      simp [he]
  calc
    S.card=∑a:Fin A,(S.filter fun j=>f j=a).card:=by
      exact Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_univ (f i))
    _ ≤ ∑a:Fin A,if treeMark T w a then K else 0:=Finset.sum_le_sum fun a _=>hI a
    _=K*treeMarks T w:=by
      unfold treeMarks
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
end
end R339.Actual

end
