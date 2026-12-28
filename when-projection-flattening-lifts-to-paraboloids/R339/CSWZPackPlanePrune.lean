module

public import R339.CSWZRankTreeEntropyInput
public import R339.ActualRetained

/-! ## R339.CSWZRankTreeExtraction -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def rankExtractLoss (d L:ℕ):ℕ:=2*(L*d+1)*(d+1)

/-- Actual labelled rank-uniform extraction of a finite dyadic
unit-cube set, with the source logarithmic per-level loss. -/
theorem rank_tree_extract {d L:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (P:Finset (Param d))(hP:P.Nonempty)(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      P.card≤(rankExtractLoss d L)^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet L d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hVunif,hVcard⟩:=label_uniform_tree_extract (digitRankLabel hd b L) n W hWn
  let Q:=V.image (cubePoint n)
  obtain ⟨r,R,hRank⟩:=rankTree_of_labelUniform hd b V hVunif
  refine ⟨Q,?_ ,r,R,hRank,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet L d)=(2:ℕ)^(L*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet L d))=L*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hWcard,hConst,Fintype.card_fin] at hVcard
    change P.card≤(rankExtractLoss d L)^n*(V.image (cubePoint n)).card
    rwa [Finset.card_image_of_injective _ (cubePoint_inj n)]

lemma rankTree_card_product {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:rankTreeData b L n P r R):
    P.card=∏i∈Finset.range n,R i:=by
  have H:∀j≤n,(cubeParent L j P).card=∏i∈Finset.range j,R i:=by
    intro j hj
    induction j with
    |zero=>rw [cubeParent_zero_card (cubeUniform_nonempty h.1) hHalf];simp
    |succ j ih=>rw [cube_rankTree_step_card b h (by omega:j<n),ih (by omega:j≤n),Finset.prod_range_succ]
  rw [←cubeParent_id hPg]
  exact H n le_rfl

lemma rankTree_log_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:rankTreeData b L n P r R):
    Real.log P.card=∑i∈Finset.range n,Real.log (R i):=by
  rw [rankTree_card_product b hPg hHalf h,Nat.cast_prod,Real.log_prod]
  intro i hi
  exact_mod_cast (h.2 i (Finset.mem_range.mp hi)).2.1.ne'

lemma framePoint_zero {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):framePoint b 0=0:=by
  unfold framePoint
  exact map_zero _

def frameAddHom {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Param d→+E where
  toFun:=framePoint b
  map_zero':=framePoint_zero b
  map_add':=framePoint_add b

lemma framePoint_sumset_card {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d)):
    ((P.image (framePoint b))+(Q.image (framePoint b))).card=(P+Q).card:=by
  have H: (P+Q).image (framePoint b)=P.image (framePoint b)+Q.image (framePoint b):=
    Finset.image_add (frameAddHom b)
  rw [←H,Finset.card_image_of_injective _ (framePoint_injective b)]

lemma nsmul_finset_mono {A:Type*}[AddCommMonoid A]{P Q:Finset A}(h:P⊆Q)(k:ℕ):k • P⊆k • Q:=by
  classical
  induction k with
  |zero=>rfl
  |succ k ih=>rw [succ_nsmul,succ_nsmul];exact Finset.add_subset_add ih h


end
end R339.CSWZ

end

/-! ## R339.CSWZRankDeficitBudget -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def blockLog (L:ℕ):ℝ:=Real.log ((2^L:ℕ):ℝ)
def rankDeficit (d L r R:ℕ):ℝ:=blockLog L*(r:ℝ)+Real.log (digitRankConstant d)-Real.log R
lemma blockLog_eq (L:ℕ):blockLog L=(L:ℝ)*Real.log 2:=by unfold blockLog;push_cast;rw [Real.log_pow]
lemma digitRankConst_pos (d:ℕ):0<digitRankConstant d:=by unfold digitRankConstant;positivity
lemma rankExtractLoss_pos (d L:ℕ):0<rankExtractLoss d L:=by unfold rankExtractLoss;positivity
lemma rankDeficit_nonneg {d L r R:ℕ}(hR:0<R)(hB:R≤digitRankConstant d*(2^L)^r):
    0≤rankDeficit d L r R:=by
  have H:=Real.log_le_log (by exact_mod_cast hR : 0<(R:ℝ)) (by exact_mod_cast hB : (R:ℝ)≤((digitRankConstant d*(2^L)^r:ℕ):ℝ))
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by exact_mod_cast (digitRankConst_pos d).ne') (by positivity),Real.log_pow] at H
  unfold rankDeficit blockLog
  linarith
lemma rankError_nonneg (d:ℕ):0≤rankError d:=by
  unfold rankError
  have h: (1:ℝ)≤((2*d+3)^d:ℕ):=by exact_mod_cast (Nat.succ_le_of_lt (show 0<(2*d+3)^d by positivity))
  linarith [Real.log_nonneg h,show 0≤(d:ℝ) by positivity]

/-- Genuine global rank-deficit bound on a large subset of
any actual small-doubling dyadic unit-cube set. Extraction loss
is charged once; Plünnecke is applied to the original P₀ rather
than to the extracted subset (where a k-fold extraction loss
would be unacceptable). -/
theorem rank_tree_deficit_budget {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(L:ℕ)(hL:2≤L):
    ∃k q:ℕ,0<k∧∀(P0:Finset (Param d))(h0:P0.Nonempty)(n:ℕ)(hq:q≤n)
    (b:OrthonormalBasis (Fin d) ℝ E)
    (hPg:GridPoints (baseScale L n) P0)(hHalf:∀x∈P0,∀i,0≤x i∧x i<1)(σ:ℝ)
    (hDouble:((P0+P0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card),
    ∃Q⊆P0,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      P0.card≤(rankExtractLoss d L)^n*Q.card∧
      (∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤
        (k:ℝ)*σ*(L*n:ℕ)*Real.log 2+
        (n:ℝ)*(Real.log (rankExtractLoss d L)+rankError d+Real.log (digitRankConstant d))+
        (q:ℝ)*(d:ℝ)*blockLog L:=by
  obtain ⟨k,q,hk,H⟩:=multiscale_rank_entropy hd hd0 L hL
  refine ⟨k,q,hk,?_⟩
  intro P0 h0 n hq b hPg hHalf σ hDouble
  obtain ⟨Q,hQ,r,R,hTree,hLoss⟩:=rank_tree_extract hd b n P0 h0 hPg hHalf
  refine ⟨Q,hQ,r,R,hTree,hLoss,?_⟩
  have hQn:=cubeUniform_nonempty hTree.1
  have hQg:GridPoints (baseScale L n) Q:=gridPoint_subset hPg hQ
  have hQH:∀x∈Q,∀i,0≤x i∧x i<1:=fun x hx=>hHalf x (hQ hx)
  let S0:=P0.image (framePoint b)
  let S:=Q.image (framePoint b)
  have hS:S.Nonempty:=hQn.image _
  have hS0:S0.Nonempty:=h0.image _
  have hSub:S⊆S0:=Finset.image_subset_image hQ
  have hT:q+(n-q)=n:=Nat.add_sub_of_le hq
  have hRank:∀i<q+(n-q),r i≤d:=by rw [hT];exact fun i hi=>(hTree.2 i hi).1
  have hMass:=rankTree_mass_input b hQg hTree
  have hMin:=rankTree_far_input b hTree
  have HH:=H S hS b (n-q) r hRank (fun i hi=>hMass i (by omega)) (fun i hi=>hMin i (by omega))
  change blockLog L*(∑j∈Finset.range (n-q),(r (q+j):ℝ))≤
    Real.log (k • S).card+((n-q:ℕ):ℝ)*rankError d at HH
  have hSD:((S0+S0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*S0.card:=by
    unfold S0
    rw [framePoint_sumset_card,Finset.card_image_of_injective _ (framePoint_injective b)]
    exact hDouble
  have hUp:=log_repeated_sumset_le S0 hS0 k σ L n hSD
  have hSC:Real.log (k • S).card≤Real.log (k • S0).card:=by
    have hK:(k • S).Nonempty:=by
      change (k • (uniformProb S hS).points).Nonempty
      rw [←repeatedProb_points (uniformProb S hS) k]
      exact (repeatedProb (uniformProb S hS) k).points_nonempty
    exact Real.log_le_log (by exact_mod_cast hK.card_pos) (by exact_mod_cast Finset.card_le_card (nsmul_finset_mono hSub k))
  have hS0c:Real.log S0.card=Real.log P0.card:=by unfold S0;rw [Finset.card_image_of_injective _ (framePoint_injective b)]
  rw [hS0c] at hUp
  have hLossLog:Real.log P0.card≤(n:ℝ)*Real.log (rankExtractLoss d L)+Real.log Q.card:=by
    have H:=Real.log_le_log (by exact_mod_cast h0.card_pos : 0<(P0.card:ℝ)) (by exact_mod_cast hLoss : (P0.card:ℝ)≤((rankExtractLoss d L)^n*Q.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ (by exact_mod_cast (rankExtractLoss_pos d L).ne')) (by exact_mod_cast hQn.card_pos.ne'),Real.log_pow] at H
    exact H
  have hBlock:0≤blockLog L:=by rw [blockLog_eq];exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hEarly:∑j∈Finset.range q,(r j:ℝ)≤(q:ℝ)*d:=by
    calc
      _≤∑j∈Finset.range q,(d:ℝ):=Finset.sum_le_sum fun j hj=>by exact_mod_cast (hTree.2 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hq)).1
      _=_:=by simp
  have hRankSum:∑j∈Finset.range n,(r j:ℝ)=(∑j∈Finset.range q,(r j:ℝ))+∑j∈Finset.range (n-q),(r (q+j):ℝ):=by
    conv_lhs=>rw [←hT]
    rw [Finset.sum_range_add]
  have hLow: blockLog L*(∑j∈Finset.range n,(r j:ℝ))≤
      Real.log Q.card+(k:ℝ)*σ*(L*n:ℕ)*Real.log 2+
      (n:ℝ)*(Real.log (rankExtractLoss d L)+rankError d)+(q:ℝ)*(d:ℝ)*blockLog L:=by
    rw [hRankSum,mul_add]
    have h1:=mul_le_mul_of_nonneg_left hEarly hBlock
    have h2:=mul_le_mul_of_nonneg_right (show ((n-q:ℕ):ℝ)≤n by exact_mod_cast Nat.sub_le n q) (rankError_nonneg d)
    linarith
  unfold rankDeficit
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_range,
    ←rankTree_log_card b hQg hQH hTree]
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformCollapse -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def collapseRelation {A:Type*}[DecidableEq A] (S:Finset ℕ):
    (n:ℕ)→Finset (TreeWords A n)→Finset (TreeWords A n)→Prop
  | 0, P, Q=>Q=P
  | n+1, P, Q=>collapseRelation S n (parentWords P) (parentWords Q)∧
    ∀v∈parentWords Q, (if n∈S then (wordFiber Q v).card=1 else wordFiber Q v=wordFiber P v)

lemma collapse_count_step (S:Finset ℕ)(n:ℕ):
    (S.filter fun i=>i<n+1).card=(S.filter fun i=>i<n).card+(if n∈S then 1 else 0):=by
  by_cases hn:n∈S
  · have hEq:S.filter (fun i=>i<n+1)=insert n (S.filter fun i=>i<n):=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hh⟩
        by_cases he:i=n
        · exact Or.inl he
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl|⟨hi,hh⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hi,by omega⟩
    rw [hEq,if_pos hn,Finset.card_insert_of_notMem]
    simp
  · have hEq:S.filter (fun i=>i<n+1)=S.filter (fun i=>i<n):=by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro h
        refine ⟨h.1,?_⟩
        have hh: i<n+1:=h.2
        exact Nat.lt_of_le_of_ne (by omega) (fun he=>hn (he ▸ h.1))
      · exact fun h=>⟨h.1,by omega⟩
    rw [hEq,if_neg hn,Nat.add_zero]

/-- Actual collapse of prescribed branching levels of a finite
uniform digit tree. Other levels preserve precisely the original
child fiber over every retained parent. The loss is exactly bounded
by alphabet-cardinality to the number of collapsed levels. This
is the singleton form of Shmerkin Lemma 2.5 used in proof 1.5. -/
theorem uniform_tree_collapse {A:Type*}[Fintype A][DecidableEq A](S:Finset ℕ)(n:ℕ)(P:Finset (TreeWords A n))
    (hU:UniformTree n P):
    ∃Q⊆P,UniformTree n Q∧collapseRelation S n P Q∧
      P.card≤(Fintype.card A)^((S.filter fun i=>i<n).card)*Q.card:=by
  induction n with
  |zero=>refine ⟨P,Finset.Subset.refl _,hU,rfl,?_⟩;simp
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hU
    obtain ⟨U,hUsub,hU,hUR,hLoss⟩:=ih (parentWords P) hPar
    let b':ℕ:=if n∈S then 1 else b
    have hb':0<b':=by unfold b';split <;> omega
    have hChoose:∀v:TreeWords A n,∃F:Finset (TreeWords A (n+1)),v∈U→F⊆wordFiber P v∧F.card=b'∧
        (n∉S→F=wordFiber P v):=by
      intro v
      by_cases hv:v∈U
      · by_cases hn:n∈S
        · obtain ⟨w,hw⟩:=wordFiber_nonempty (hUsub hv)
          exact ⟨{w},fun _=>⟨Finset.singleton_subset_iff.mpr hw,by simp [b',hn],fun h=>(h hn).elim⟩⟩
        · exact ⟨wordFiber P v,fun _=>⟨Finset.Subset.refl _,by rw [hFib v (hUsub hv),show b'=b by simp [b',hn]],fun _=>rfl⟩⟩
      · exact ⟨∅,fun h=>(hv h).elim⟩
    choose F hF using hChoose
    let Q:=U.biUnion F
    have hQP:Q⊆P:=by
      intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF v hv).1 hx)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwF⟩:=Finset.mem_biUnion.mp hw
        rw [(Finset.mem_filter.mp ((hF u hu).1 hwF)).2]
        exact hu
      · intro hv
        have hN:(F v).Nonempty:=Finset.card_pos.mp (by rw [(hF v hv).2.1];exact hb')
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hF v hv).1 hw)).2⟩
    have hFQ:∀v∈U,wordFiber Q v=F v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hF u hu).1 hwS)).2
        rwa [←hParEq,hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hF v hv).1 hw)).2⟩
    have hQU:UniformTree (n+1) Q:=⟨b',hb',hParents.symm ▸ hU,fun v hv=>by rw [hFQ v (hParents ▸ hv),(hF v (hParents ▸ hv)).2.1]⟩
    have hR:collapseRelation S (n+1) P Q:=by
      refine ⟨hParents.symm ▸ hUR,?_⟩
      intro v hv
      have hvU: v∈U:=hParents ▸ hv
      rw [hFQ v hvU]
      split
      · exact ((hF v hvU).2.1).trans (by unfold b';rw [if_pos (by assumption)])
      · exact (hF v hvU).2.2 (by assumption)
    have hCardP:P.card=(parentWords P).card*b:=by rw [wordFiber_card_sum,Finset.sum_congr rfl fun v hv=>hFib v hv];simp
    have hCardQ:Q.card=U.card*b':=by rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl fun v hv=>by rw [hFQ v hv,(hF v hv).2.1]];simp
    have hbA:b≤Fintype.card A:=by
      obtain ⟨v,hv⟩:=uniformTree_nonempty hPar
      rw [←hFib v hv]
      exact wordFiber_card_le _ _
    refine ⟨Q,hQP,hQU,hR,?_⟩
    rw [hCardP,hCardQ,collapse_count_step]
    by_cases hn:n∈S
    · rw [if_pos hn,pow_succ,show b'=1 by simp [b',hn]]
      exact (Nat.mul_le_mul hLoss hbA).trans_eq (by ring)
    · rw [if_neg hn,Nat.add_zero,show b'=b by simp [b',hn]]
      exact (Nat.mul_le_mul_right b hLoss).trans_eq (by ring)
end
end R339.CSWZ

end

/-! ## R339.CSWZRankTreeCollapse -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def collapsedRank (A:Finset ℕ)(r:ℕ→ℕ):ℕ→ℕ:=fun i=>if i∈A then 0 else r i
def collapsedBranch (A:Finset ℕ)(R:ℕ→ℕ):ℕ→ℕ:=fun i=>if i∈A then 1 else R i

lemma rankTree_parent_data {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L (n+1)) P)(h:rankTreeData b L (n+1) P r R):
    rankTreeData b L n (cubeParent L n P) r R:=by
  refine ⟨(cubeUniform_levels hPg h.1).1 n (Nat.le_succ n),?_⟩
  intro i hi
  obtain ⟨h1,h2,h3,h4,H⟩:=h.2 i (by omega)
  refine ⟨h1,h2,h3,h4,?_⟩
  rw [cubeParent_nested hi.le]
  intro u hu
  obtain ⟨hCard,hGeom⟩:=H u hu
  rw [cubeParent_nested (by omega:i+1≤n)]
  refine ⟨hCard,?_⟩
  unfold rankChildGeometry at hGeom ⊢
  rwa [cubeParent_nested (by omega:i+1≤n)]

lemma rankChildGeometry_singleton {d L i:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P:Finset (Param d))(u:Param d)
    (h: (cubeChildren L i (cubeParent L (i+1) P) u).card=1):
    rankChildGeometry b L i P u 0:=by
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp h
  unfold rankChildGeometry
  rw [hx]
  refine ⟨⟨⊥,by simp,framePoint b x,?_⟩,?_⟩
  · intro y hy
    have he:y=x:=Finset.mem_singleton.mp hy
    subst y
    refine ⟨0,?_⟩
    simp
    exact mul_nonneg (by positivity) (baseScale_pos L (i+1)).le
  · intro W hW
    omega

/-- Collapse any actual collection of prescribed branching
levels. Retained parents have the identical original children
at every other level; collapsed levels have rank zero and one
child. Precise loss: original alphabet cardinal to the number
of collapsed levels. No new rank claim is assumed. -/
theorem rankTree_collapse {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(A:Finset ℕ)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (h:rankTreeData b L n P r R):
    ∃Q⊆P,rankTreeData b L n Q (collapsedRank A r) (collapsedBranch A R)∧
      P.card≤((2^L)^d)^((A.filter fun i=>i<n).card)*Q.card:=by
  induction n generalizing P r R with
  |zero=>
    refine ⟨P,Finset.Subset.refl _,⟨h.1,by simp⟩,?_⟩
    simp
  |succ n ih=>
    let Ppar:=cubeParent L n P
    have hParG:GridPoints (baseScale L n) Ppar:=cubeParent_grid L n P
    have hPar:=rankTree_parent_data b hPg h
    obtain ⟨U,hU,hUData,hLoss⟩:=ih hParG hPar
    have hnU:U.Nonempty:=cubeUniform_nonempty hUData.1
    have hUn:∀v∈U, v∈Ppar:=fun _ hv=>hU hv
    have hTop:∀v∈Ppar,(cubeChildren L n P v).card=R n∧rankChildGeometry b L n P v (r n):=by
      intro v hv
      have H:=((h.2 n (Nat.lt_succ_self n)).2.2.2.2 v hv).1
      rw [cubeParent_id hPg] at H
      exact ⟨H,((h.2 n (Nat.lt_succ_self n)).2.2.2.2 v hv).2⟩
    let R0:=collapsedBranch A R n
    have hR0:0<R0:=by
      unfold R0 collapsedBranch
      split
      · norm_num
      · exact (h.2 n (Nat.lt_succ_self n)).2.1
    have hChoose:∀v:Param d,∃F:Finset (Param d),v∈U→
        F⊆cubeChildren L n P v∧F.card=R0∧(n∉A→F=cubeChildren L n P v):=by
      intro v
      by_cases hv:v∈U
      · by_cases hA:n∈A
        · have H: (cubeChildren L n P v).Nonempty:=Finset.card_pos.mp ((hTop v (hU hv)).1.symm ▸ (h.2 n (Nat.lt_succ_self n)).2.1)
          obtain ⟨x,hx⟩:=H
          exact ⟨{x},fun _=>⟨Finset.singleton_subset_iff.mpr hx,by simp [R0,collapsedBranch,hA],fun H=>(H hA).elim⟩⟩
        · exact ⟨cubeChildren L n P v,fun _=>⟨Finset.Subset.refl _,by rw [(hTop v (hU hv)).1];simp [R0,collapsedBranch,hA],fun _=>rfl⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose F hF using hChoose
    let Q:=U.biUnion F
    have hQ:Q⊆P:=by
      intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF v hv).1 hx)).1
    have hQg:GridPoints (baseScale L (n+1)) Q:=gridPoint_subset hPg hQ
    have hParent:cubeParent L n Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hxF⟩:=Finset.mem_biUnion.mp hx
        rw [(Finset.mem_filter.mp ((hF u hu).1 hxF)).2]
        exact hu
      · intro hv
        obtain ⟨x,hx⟩:=Finset.card_pos.mp (by rw [(hF v hv).2.1];exact hR0)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨v,hv,hx⟩,(Finset.mem_filter.mp ((hF v hv).1 hx)).2⟩
    have hFib:∀v∈U,cubeChildren L n Q v=F v:=by
      intro v hv
      ext x
      constructor
      · intro hx
        obtain ⟨hxQ,hxv⟩:=Finset.mem_filter.mp hx
        obtain ⟨u,hu,hxF⟩:=Finset.mem_biUnion.mp hxQ
        have he:snap (baseScale L n) x=u:=(Finset.mem_filter.mp ((hF u hu).1 hxF)).2
        rwa [←hxv,he]
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hx⟩,(Finset.mem_filter.mp ((hF v hv).1 hx)).2⟩
    have hQU:CubeUniform L (n+1) Q:=⟨R0,hR0,hParent.symm ▸ hUData.1,
      fun v hv=>by rw [hFib v (hParent ▸ hv),(hF v (hParent ▸ hv)).2.1]⟩
    have hQD:rankTreeData b L (n+1) Q (collapsedRank A r) (collapsedBranch A R):=by
      refine ⟨hQU,?_⟩
      intro i hi
      by_cases hin:i=n
      · subst i
        have hChild:∀v∈cubeParent L n Q,(cubeChildren L n (cubeParent L (n+1) Q) v).card=R0:=by
          rw [cubeParent_id hQg,hParent]
          intro v hv
          rw [hFib v hv,(hF v hv).2.1]
        by_cases hA:n∈A
        · have hc:(2^L:ℕ)^d≥1:=Nat.succ_le_of_lt (by positivity)
          have hc':digitRankConstant d≥1:=Nat.succ_le_of_lt (digitRankConst_pos d)
          refine ⟨by simp [collapsedRank,hA],hR0,?_,?_,?_⟩
          · simpa [collapsedBranch,hA] using hc
          · simpa [collapsedBranch,collapsedRank,hA] using hc'
          · intro u hu
            exact ⟨hChild u hu,by
              rw [collapsedRank,if_pos hA]
              apply rankChildGeometry_singleton
              rw [hChild u hu]
              simp [R0,collapsedBranch,hA]⟩
        · obtain ⟨hr0,HR,H1,H2,_⟩:=h.2 n (Nat.lt_succ_self n)
          refine ⟨by simpa [collapsedRank,hA] using hr0,hR0,by simpa [collapsedBranch,hA] using H1,
            by simpa [collapsedBranch,collapsedRank,hA] using H2,?_⟩
          intro v hv
          have hv':v∈U:=hParent ▸ hv
          have hReal:cubeChildren L n (cubeParent L (n+1) Q) v=cubeChildren L n (cubeParent L (n+1) P) v:=by
            rw [cubeParent_id hPg,cubeParent_id hQg,hFib v hv',(hF v hv').2.2 hA]
          refine ⟨hChild v hv,?_⟩
          rw [collapsedRank,if_neg hA]
          have H:rankChildGeometry b L n P v (r n):=(hTop v (hU hv')).2
          unfold rankChildGeometry at H ⊢
          rwa [hReal]
      · have hi':i<n:=by omega
        obtain ⟨H1,H2,H3,H4,H⟩:=hUData.2 i hi'
        refine ⟨H1,H2,H3,H4,?_⟩
        rw [←hParent,cubeParent_nested hi'.le] at H
        intro u hu
        have H':=H u hu
        rw [cubeParent_nested (by omega:i+1≤n)] at H'
        refine ⟨H'.1,?_⟩
        unfold rankChildGeometry at H' ⊢
        rw [cubeParent_nested (by omega:i+1≤n)] at H'
        exact H'.2
    have hCardP:P.card=Ppar.card*R n:=by
      rw [←cubeParent_id hPg]
      exact cube_rankTree_step_card b h (Nat.lt_succ_self n)
    have hCardQ:Q.card=U.card*R0:=by
      rw [←cubeParent_id hQg,cube_rankTree_step_card b hQD (Nat.lt_succ_self n),hParent]
    refine ⟨Q,hQ,hQD,?_⟩
    rw [hCardP,hCardQ,collapse_count_step]
    by_cases hA:n∈A
    · rw [if_pos hA,pow_succ,show R0=1 from by simp [R0,collapsedBranch,hA]]
      exact (Nat.mul_le_mul hLoss (h.2 n (Nat.lt_succ_self n)).2.2.1).trans_eq (by ring)
    · rw [if_neg hA,Nat.add_zero,show R0=R n from by simp [R0,collapsedBranch,hA]]
      exact (Nat.mul_le_mul_right _ hLoss).trans_eq (by ring)

end
end R339.CSWZ

end

/-! ## R339.CSWZSmallDoublingRank -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def rankBlockCost (d L:ℕ):ℝ:=Real.log (rankExtractLoss d L)+rankError d+Real.log (digitRankConstant d)

lemma blockLog_pos {L:ℕ}(hL:0<L):0<blockLog L:=by
  rw [blockLog_eq]
  exact mul_pos (by exact_mod_cast hL) (Real.log_pos (by norm_num))

lemma rankBlockCost_small (d L0:ℕ)(ε:ℝ)(hε:0<ε):
    ∃L:ℕ,L0≤L∧2≤L∧rankBlockCost d L≤ε*blockLog L:=by
  let C:ℝ:=Real.log ((2*(d+1)^2:ℕ):ℝ)+rankError d+Real.log (digitRankConstant d)
  have hC:0≤C:=by
    unfold C
    have H1:0≤Real.log ((2*(d+1)^2:ℕ):ℝ):=Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt (show 0<2*(d+1)^2 by positivity)))
    have H2:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
    linarith [rankError_nonneg d]
  have hE:0<ε*Real.log 2:=mul_pos hε (Real.log_pos (by norm_num))
  obtain ⟨m,hm⟩:=exists_nat_gt (max ((max L0 2:ℕ):ℝ) ((C+2)/(ε*Real.log 2)))
  have hmB : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmB' : max L0 2 ≤ m := by exact_mod_cast hmB.le
  have hm1 : 1 ≤ m := (show 1 ≤ max L0 2 from by omega).trans hmB'
  let L:=m*m
  have hLm : m ≤ L := by unfold L;have H:=Nat.mul_le_mul_left m hm1;simpa using H
  have hL:2≤L:=by
    have H : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have H' : max L0 2 ≤ m := by exact_mod_cast H.le
    exact (le_max_right _ _).trans (H'.trans hLm)
  have hL0:L0≤L:=by
    have H : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have H' : max L0 2 ≤ m := by exact_mod_cast H.le
    exact (le_max_left _ _).trans (H'.trans hLm)
  have hLoss:rankExtractLoss d L≤(2*(d+1)^2)*L:=by
    unfold rankExtractLoss
    have H:1≤L:=by omega
    nlinarith
  -- Keep the constant in exactly its natural-cast form.
  have hLogLoss':Real.log (rankExtractLoss d L)≤Real.log ((2*(d+1)^2:ℕ):ℝ)+Real.log L:=by
    have HH:=Real.log_le_log (by exact_mod_cast rankExtractLoss_pos d L : 0<(rankExtractLoss d L:ℝ))
      (by exact_mod_cast hLoss : (rankExtractLoss d L:ℝ)≤((2*(d+1)^2)*L:ℕ))
    push_cast at HH ⊢
    rw [Real.log_mul (by positivity) (by exact_mod_cast (show L≠0 by omega))] at HH
    exact HH
  have hmP:0<(m:ℝ):=by exact_mod_cast (show 0 < m from by omega)
  have hLogm:Real.log (L:ℝ)≤2*(m:ℝ):=by
    unfold L
    push_cast
    rw [Real.log_mul hmP.ne' hmP.ne']
    linarith [Real.log_le_sub_one_of_pos hmP]
  have hM: C+2≤ε*Real.log 2*(m:ℝ):=by
    have H : (C+2)/(ε*Real.log 2) < (m : ℝ) := (le_max_right _ _).trans_lt hm
    exact le_of_lt (by linarith [(div_lt_iff₀ hE).mp H])
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm1
  have hMain:C+2*(m:ℝ)≤ε*blockLog L:=by
    rw [blockLog_eq]
    unfold L
    push_cast
    have H:=mul_le_mul_of_nonneg_right hM hmP.le
    have H':C≤C*(m:ℝ):=by nlinarith
    nlinarith
  refine ⟨L,hL0,hL,?_⟩
  unfold rankBlockCost
  unfold C at hMain
  linarith

lemma rankDeficit_count {d L n:ℕ}(r R:ℕ→ℕ)(η:ℝ)(hη:0<η)(hL:0<L)
    (hNonneg:∀i<n,0≤rankDeficit d L (r i) (R i))
    (B:ℝ)(hB:(∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤B):
    (( (Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))).card:ℝ)*η*blockLog L≤B:=by
  let A:=(Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))
  have H:(A.card:ℝ)*η*blockLog L≤∑i∈A,rankDeficit d L (r i) (R i):=by
    calc
      _=∑i∈A,η*blockLog L:=by simp;ring
      _≤_:=Finset.sum_le_sum fun i hi=>(Finset.mem_filter.mp hi).2.le
  exact H.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>hNonneg i (Finset.mem_range.mp hi))).trans hB)

/-- The full small-doubling rank-uniform tree result needed in
the literal Shmerkin/CSWZ inverse. Tube width is explicit
dimension-only (2d+1) times one child scale. All levels have
branching log R ≥ (rank−η) log(2^L), including collapsed scales.
No inverse theorem or output regularity is assumed. -/
theorem actual_small_doubling_rank {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(η:ℝ)(hη:0<η)(L0:ℕ):
    ∃L:ℕ,L0≤L∧2≤L∧∃σ:ℝ,0<σ∧∃n0:ℕ,∀n≥n0,
    ∀(P0:Finset (Param d))(h0:P0.Nonempty)(b:OrthonormalBasis (Fin d) ℝ E)
    (hPg:GridPoints (baseScale L n) P0)(hHalf:∀x∈P0,∀i,0≤x i∧x i<1),
    ((P0+P0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card→
    ∃Q⊆P0,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      Real.log P0.card-Real.log Q.card≤η*(n:ℝ)*blockLog L∧
      ∀i<n,((r i:ℝ)-η)*blockLog L≤Real.log (R i):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  let β:=min (η/2) (η^2/(4*d))
  have hβ:0<β:=lt_min (by positivity) (by positivity)
  obtain ⟨L,hL0,hL,hCost⟩:=rankBlockCost_small d L0 (β/3) (by positivity)
  have hLog:0<blockLog L:=blockLog_pos (by omega)
  obtain ⟨k,q,hk,H⟩:=rank_tree_deficit_budget hd hd0 L hL
  let σ:=β/(3*k)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hσ:0<σ:=by unfold σ;positivity
  obtain ⟨n0,hn0⟩:=exists_nat_gt (max (q:ℝ) (3*(q:ℝ)*d/β))
  refine ⟨L,hL0,hL,σ,hσ,n0,?_⟩
  intro n hn P0 h0 b hPg hHalf hDouble
  have hnR:(n0:ℝ)≤n:=by exact_mod_cast hn
  have hq:q≤n:=by exact_mod_cast (show (q:ℝ)≤n from (le_max_left _ _).trans (hn0.le.trans hnR))
  have hn':3*(q:ℝ)*d/β≤n:=(le_max_right _ _).trans (hn0.le.trans hnR)
  have hqB:(q:ℝ)*d≤(β/3)*(n:ℝ):=by linarith [(div_le_iff₀ hβ).mp hn']
  obtain ⟨P,hP,r,R,hTree,hLoss,hD⟩:=H P0 h0 n hq b hPg hHalf σ hDouble
  have hD':(∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤β*(n:ℝ)*blockLog L:=by
    refine hD.trans ?_
    have hkσ:(k:ℝ)*σ=β/3:=by unfold σ;field_simp <;> ring
    rw [hkσ,Nat.cast_mul]
    have hE:(β/3)*((L:ℝ)*(n:ℝ))*Real.log 2=(β/3)*(n:ℝ)*blockLog L:=by rw [blockLog_eq];ring
    rw [hE]
    have H1:=mul_le_mul_of_nonneg_left hCost (Nat.cast_nonneg n)
    have H2:=mul_le_mul_of_nonneg_right hqB hLog.le
    unfold rankBlockCost at H1
    linarith
  let A:=(Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))
  have hN:∀i<n,0≤rankDeficit d L (r i) (R i):=fun i hi=>rankDeficit_nonneg (hTree.2 i hi).2.1 (hTree.2 i hi).2.2.2.1
  have hCount:(A.card:ℝ)*η*blockLog L≤β*(n:ℝ)*blockLog L:=rankDeficit_count r R η hη (by omega) hN _ hD'
  have hCount':(A.card:ℝ)*η≤β*(n:ℝ):=le_of_mul_le_mul_right hCount hLog
  have hCount'':(A.card:ℝ)*d≤η*(n:ℝ)/4:=by
    have hβU:β≤η^2/(4*d):=min_le_right _ _
    have HH:=mul_le_mul_of_nonneg_right hβU (Nat.cast_nonneg n)
    have HH':β*(4*d)*(n:ℝ)≤η^2*(n:ℝ):=by
      have H0:β*(4*d)≤η^2:=(le_div_iff₀ (by positivity)).mp hβU
      exact mul_le_mul_of_nonneg_right H0 (Nat.cast_nonneg n)
    have H0:(A.card:ℝ)*η*(4*d)≤β*(n:ℝ)*(4*d):=mul_le_mul_of_nonneg_right hCount' (by positivity)
    apply le_of_mul_le_mul_right _ hη
    nlinarith
  have hPgP:=gridPoint_subset hPg hP
  obtain ⟨Q,hQ,hQtree,hQLoss⟩:=rankTree_collapse b A hPgP hTree
  have hAfilter:A.filter (fun i=>i<n)=A:=Finset.filter_true_of_mem fun i hi=>Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [hAfilter] at hQLoss
  refine ⟨Q,hQ.trans hP,collapsedRank A r,collapsedBranch A R,hQtree,?_,?_⟩
  · have hLogLoss:Real.log (rankExtractLoss d L)≤(η/2)*blockLog L:=by
      have hC1:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
      have hC2:=rankError_nonneg d
      have hβ1:β≤η/2:=min_le_left _ _
      have HH:=mul_le_mul_of_nonneg_right hβ1 hLog.le
      have H0:=mul_le_mul_of_nonneg_right (show β/3≤β by linarith) hLog.le
      unfold rankBlockCost at hCost
      linarith
    have hPn:=cubeUniform_nonempty hTree.1
    have hQn:=cubeUniform_nonempty hQtree.1
    have H1:=Real.log_le_log (by exact_mod_cast h0.card_pos : 0<(P0.card:ℝ)) (by exact_mod_cast hLoss : (P0.card:ℝ)≤((rankExtractLoss d L)^n*P.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ (by exact_mod_cast (rankExtractLoss_pos d L).ne')) (by exact_mod_cast hPn.card_pos.ne'),Real.log_pow] at H1
    have H2:=Real.log_le_log (by exact_mod_cast hPn.card_pos : 0<(P.card:ℝ)) (by exact_mod_cast hQLoss : (P.card:ℝ)≤(((2^L)^d)^A.card*Q.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by exact_mod_cast hQn.card_pos.ne'),Real.log_pow,Nat.cast_pow,Real.log_pow] at H2
    change Real.log P.card≤(A.card:ℝ)*((d:ℝ)*blockLog L)+Real.log Q.card at H2
    have H3:=mul_le_mul_of_nonneg_left hLogLoss (Nat.cast_nonneg n)
    have H4:=mul_le_mul_of_nonneg_right hCount'' hLog.le
    have hNN:0≤η*(n:ℝ)*blockLog L:=mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg n)) hLog.le
    nlinarith
  · intro i hi
    by_cases hAi:i∈A
    · simp only [collapsedRank,collapsedBranch,if_pos hAi,Nat.cast_zero,Nat.cast_one,Real.log_one]
      nlinarith
    · simp only [collapsedRank,collapsedBranch,if_neg hAi]
      have H:rankDeficit d L (r i) (R i)≤η*blockLog L:=by
        apply le_of_not_gt
        intro H
        exact hAi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,H⟩)
      have HC:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
      unfold rankDeficit at H
      linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZProjectionPacking -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
variable {E F I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

def separatedSubset [NormedAddCommGroup F](f:I→F)(ρ:ℝ)(Q:Finset I):Prop:=
  ∀x∈Q,∀y∈Q,x≠y→ρ<‖f x-f y‖

def sepFamily [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):Finset (Finset I):=
  P.powerset.filter (separatedSubset f ρ)

lemma sepFamily_nonempty [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):
    (sepFamily P f ρ).Nonempty:=⟨∅,by simp [sepFamily,separatedSubset]⟩

def maxSepSet [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):Finset I:=
  Classical.choose (Finset.exists_max_image (sepFamily P f ρ) Finset.card (sepFamily_nonempty P f ρ))

def packingSize [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):ℕ:=(maxSepSet P f ρ).card

lemma maxSepSet_spec [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):
    maxSepSet P f ρ⊆P∧separatedSubset f ρ (maxSepSet P f ρ)∧
      ∀Q⊆P,separatedSubset f ρ Q→Q.card≤packingSize P f ρ:=by
  have H:=Classical.choose_spec (Finset.exists_max_image (sepFamily P f ρ) Finset.card (sepFamily_nonempty P f ρ))
  have HH:=Finset.mem_filter.mp H.1
  exact ⟨Finset.mem_powerset.mp HH.1,HH.2,fun Q hQ hSep=>H.2 Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ,hSep⟩)⟩

lemma packingSize_le [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):packingSize P f ρ≤P.card:=
  Finset.card_le_card (maxSepSet_spec P f ρ).1

lemma packingSize_pos [NormedAddCommGroup F](P:Finset I)(hP:P.Nonempty)(f:I→F)(ρ:ℝ):0<packingSize P f ρ:=by
  obtain ⟨x,hx⟩:=hP
  have H:= (maxSepSet_spec P f ρ).2.2 {x} (Finset.singleton_subset_iff.mpr hx) (by simp [separatedSubset])
  exact (show 0<1 by decide).trans_le (by simpa using H)

/-- A largest genuine separated subset covers all input
points at the separation radius. No topological compactness or
Euclidean covering theorem is required. -/
theorem maxSepSet_covers [NormedAddCommGroup F](P:Finset I)(f:I→F){ρ:ℝ}(hρ:0≤ρ):
    ∀x∈P,∃y∈maxSepSet P f ρ,‖f x-f y‖≤ρ:=by
  intro x hx
  let Q:=maxSepSet P f ρ
  by_contra! H
  have hxQ:x∉Q:=by intro h;have :=H x h;simp at this;linarith
  have hSub:insert x Q⊆P:=Finset.insert_subset_iff.mpr ⟨hx,(maxSepSet_spec P f ρ).1⟩
  have hSep:separatedSubset f ρ (insert x Q):=by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with hU|hU
    · subst u
      rcases Finset.mem_insert.mp hv with hV|hV
      · exact (hne hV.symm).elim
      · exact H v hV
    · rcases Finset.mem_insert.mp hv with hV|hV
      · subst v
        rw [norm_sub_rev]
        exact H u hU
      · exact (maxSepSet_spec P f ρ).2.1 u hU v hV hne
  have HC:=(maxSepSet_spec P f ρ).2.2 _ hSub hSep
  rw [Finset.card_insert_of_notMem hxQ] at HC
  change Q.card+1≤Q.card at HC
  omega

/-- A largest projection packing yields an actual large tube
fiber by finite pigeonhole. -/
theorem packing_heavy_ball [NormedAddCommGroup F](P:Finset I)(hP:P.Nonempty)(f:I→F){ρ:ℝ}(hρ:0≤ρ):
    ∃y∈maxSepSet P f ρ,∃Q⊆P,Q.Nonempty∧P.card≤packingSize P f ρ*Q.card∧∀x∈Q,‖f x-f y‖≤ρ:=by
  let T:=maxSepSet P f ρ
  have hChoose:∀x:I,∃y:I,x∈P→y∈T∧‖f x-f y‖≤ρ:=by
    intro x
    by_cases hx:x∈P
    · obtain ⟨y,hy,hD⟩:=maxSepSet_covers P f hρ x hx
      exact ⟨y,fun _=>⟨hy,hD⟩⟩
    · exact ⟨x,fun H=>(hx H).elim⟩
  choose g hg using hChoose
  have hT:T.Nonempty:=Finset.card_pos.mp (packingSize_pos P hP f ρ)
  obtain ⟨y,hy,hMax⟩:=Finset.exists_max_image T (fun y=>(P.filter fun x=>g x=y).card) hT
  let Q:=P.filter (fun x=>g x=y)
  have hC:P.card≤T.card*Q.card:=by
    rw [Finset.card_eq_sum_card_fiberwise (t:=T) (fun x hx=>(hg x hx).1)]
    calc
      _≤∑v∈T,Q.card:=Finset.sum_le_sum fun v hv=>hMax v hv
      _=_:=by simp
  have hQ:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at hC
    exact (Nat.not_le_of_lt hP.card_pos) hC
  exact ⟨y,hy,Q,Finset.filter_subset _ _,hQ,hC,fun x hx=>by
    rw [←(Finset.mem_filter.mp hx).2];exact (hg x (Finset.mem_filter.mp hx).1).2⟩

def perpProjection (W:Submodule ℝ E):E→L[ℝ]E:=Wᗮ.subtypeL.comp Wᗮ.orthogonalProjectionOnto

lemma perpProjection_apply (W:Submodule ℝ E)(x:E):
    perpProjection W x=(Wᗮ.orthogonalProjectionOnto x:E):=rfl
lemma perpProjection_norm (W:Submodule ℝ E)(x:E):‖perpProjection W x‖≤‖x‖:=by
  change ‖Wᗮ.orthogonalProjectionOnto x‖≤‖x‖
  calc
    _≤‖Wᗮ.orthogonalProjectionOnto‖*‖x‖:=ContinuousLinearMap.le_opNorm _ _
    _≤1*‖x‖:=mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le _) (norm_nonneg _)
    _=_:=one_mul _
lemma perpProjection_zero (W:Submodule ℝ E)(x:E)(hx:x∈W):perpProjection W x=0:=by
  rw [perpProjection_apply,show Wᗮ.orthogonalProjectionOnto x=0 from (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr (W.le_orthogonal_orthogonal hx)]
  rfl
lemma perpProjection_near_tube (W:Submodule ℝ E)(x c:E)(ρ:ℝ):
    ‖perpProjection W x-perpProjection W c‖≤ρ↔∃z:W,‖x-(c+(z:E))‖≤ρ:=by
  constructor
  · intro H
    refine ⟨W.orthogonalProjectionOnto (x-c),?_⟩
    have hDec:=W.starProjection_add_starProjection_orthogonal (x-c)
    simp only [Submodule.starProjection_apply] at hDec
    have he:x-(c+(W.orthogonalProjectionOnto (x-c):E))=perpProjection W (x-c):=by
      rw [perpProjection_apply]
      calc
        _=(x-c)-(W.orthogonalProjectionOnto (x-c):E):=by abel
        _=_:=by nth_rw 1 [←hDec];abel
    rw [he,map_sub]
    exact H
  · rintro ⟨z,hz⟩
    have H:=perpProjection_norm W (x-(c+(z:E)))
    rw [map_sub,map_add,perpProjection_zero W _ z.2,add_zero] at H
    exact H.trans hz

lemma projectionPack_exists (P:Finset E)(ρ:ℝ)(r:ℕ):
    ∃ m : ℕ, ∃ W : Submodule ℝ E, Module.finrank ℝ W ≤ r ∧ packingSize P (perpProjection W) ρ ≤ m :=
  ⟨P.card,⊥,by simp,packingSize_le P _ _⟩
def projectionPack (P:Finset E)(ρ:ℝ)(r:ℕ):ℕ:=Nat.find (projectionPack_exists P ρ r)
lemma projectionPack_spec (P:Finset E)(ρ:ℝ)(r:ℕ):
    ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧packingSize P (perpProjection W) ρ≤projectionPack P ρ r:=
  Nat.find_spec (projectionPack_exists P ρ r)
lemma projectionPack_min (P:Finset E)(ρ:ℝ)(r:ℕ)(W:Submodule ℝ E)(hW:Module.finrank ℝ W≤r):
    projectionPack P ρ r≤packingSize P (perpProjection W) ρ:=Nat.find_min' _ ⟨W,hW,le_rfl⟩
lemma projectionPack_le (P:Finset E)(ρ:ℝ)(r:ℕ):projectionPack P ρ r≤P.card:=
  (projectionPack_min P ρ r ⊥ (by simp)).trans (packingSize_le P _ _)
lemma projectionPack_pos (P:Finset E)(hP:P.Nonempty)(ρ:ℝ)(r:ℕ):0<projectionPack P ρ r:=by
  obtain ⟨W,hW,h⟩:=projectionPack_spec P ρ r
  exact (packingSize_pos P hP _ _).trans_le h

theorem projectionPack_heavy_tube (P:Finset E)(hP:P.Nonempty){ρ:ℝ}(hρ:0≤ρ)(r:ℕ):
    ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,∃Q⊆P,Q.Nonempty∧P.card≤projectionPack P ρ r*Q.card∧
      ∀x∈Q,∃z:W,‖x-(c+(z:E))‖≤ρ:=by
  obtain ⟨W,hW,h⟩:=projectionPack_spec P ρ r
  obtain ⟨c,hc,Q,hQ,hQn,hC,hNear⟩:=packing_heavy_ball P hP (perpProjection W) hρ
  exact ⟨W,hW,c,Q,hQ,hQn,hC.trans (Nat.mul_le_mul_right _ h),
    fun x hx=>(perpProjection_near_tube W x c ρ).mp (hNear x hx)⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZSeparatedSumTree -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def sumPairPoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(p:Param d×Param d):E:=
  framePoint b p.1+framePoint b p.2
def sumPairParent {d:ℕ}(L i:ℕ)(p:Param d×Param d):Param d×Param d:=
  (snap (baseScale L i) p.1,snap (baseScale L i) p.2)
def sumPairLevels {d:ℕ}(L i:ℕ)(P Q:Finset (Param d)):Finset (Param d×Param d):=
  cubeParent L i P×ˢcubeParent L i Q
def sumPairChildren {d:ℕ}(L i:ℕ)(P Q:Finset (Param d))(p:Param d×Param d):Finset (Param d×Param d):=
  cubeChildren L i (cubeParent L (i+1) P) p.1×ˢcubeChildren L i (cubeParent L (i+1) Q) p.2

lemma sumPairParent_nested {d L i j:ℕ}(hij:i≤j)(p:Param d×Param d):
    sumPairParent L i (sumPairParent L j p)=sumPairParent L i p:=by
  exact Prod.ext (snap_base_nested hij p.1) (snap_base_nested hij p.2)

lemma framePoint_snap_dist {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:Param d):
    ‖framePoint b x-framePoint b (snap (baseScale L i) x)‖≤(d:ℝ)*baseScale L i:=by
  apply orthGrid_same_cell_norm b (fun _=>0) (baseScale_pos L i)
  change rankCode b L i (framePoint b x)=rankCode b L i (framePoint b (snap (baseScale L i) x))
  rw [rankCode_framePoint,rankCode_framePoint,snap,R339.Frostman.gridIndex_center (baseScale_pos L i)]

lemma sumPairPoint_parent_dist {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(p:Param d×Param d):
    ‖sumPairPoint b p-sumPairPoint b (sumPairParent L i p)‖≤(2*(d:ℝ))*baseScale L i:=by
  unfold sumPairPoint sumPairParent
  rw [show framePoint b p.1+framePoint b p.2-(framePoint b (snap (baseScale L i) p.1)+framePoint b (snap (baseScale L i) p.2))=
    (framePoint b p.1-framePoint b (snap (baseScale L i) p.1))+(framePoint b p.2-framePoint b (snap (baseScale L i) p.2)) by abel]
  exact (norm_add_le _ _).trans (by linarith [framePoint_snap_dist b L i p.1,framePoint_snap_dist b L i p.2])

lemma sumPairChildren_mem {d L i:ℕ}{P Q:Finset (Param d)}{p z:Param d×Param d}
    (hz:z∈sumPairChildren L i P Q p):
    z∈sumPairLevels L (i+1) P Q∧sumPairParent L i z=p:=by
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hz
  exact ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1,(Finset.mem_filter.mp h2).1⟩,
    Prod.ext (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2⟩

lemma sumPair_self {d L i:ℕ}{P Q:Finset (Param d)}{p:Param d×Param d}(hp:p∈sumPairLevels L i P Q):
    sumPairParent L i p=p:=by
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hp
  exact Prod.ext (snap_id_grid (baseScale_pos L i) _ (cubeParent_grid L i P _ h1))
    (snap_id_grid (baseScale_pos L i) _ (cubeParent_grid L i Q _ h2))

def hierarchicalSep {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L j:ℕ)(F:Finset (Param d×Param d)):Prop:=
  ∀p∈F,∀z∈F,p≠z→∃i≤j,(4*(d:ℝ))*baseScale L i<
    ‖sumPairPoint b (sumPairParent L i p)-sumPairPoint b (sumPairParent L i z)‖

lemma hierarchicalSep_sum_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L j:ℕ)(F:Finset (Param d×Param d))
    (h:hierarchicalSep b L j F):Set.InjOn (sumPairPoint b) F:=by
  intro p hp z hz he
  by_contra hne
  obtain ⟨i,hi,hSep⟩:=h p hp z hz hne
  have h1:=sumPairPoint_parent_dist b L i p
  have h2:=sumPairPoint_parent_dist b L i z
  have H:‖sumPairPoint b (sumPairParent L i p)-sumPairPoint b (sumPairParent L i z)‖≤
      ‖sumPairPoint b p-sumPairPoint b (sumPairParent L i p)‖+
      ‖sumPairPoint b z-sumPairPoint b (sumPairParent L i z)‖:=by
    have HH:=dist_triangle (sumPairPoint b (sumPairParent L i p)) (sumPairPoint b p) (sumPairPoint b (sumPairParent L i z))
    rw [dist_comm (sumPairPoint b (sumPairParent L i p)) (sumPairPoint b p),he] at HH
    rw [←he] at HH
    simpa [dist_eq_norm,he] using HH
  linarith

/-- Genuine multiscale separated-sum product, for arbitrary
actual finite child pair selections at every occupied parent.
Retained pairs are separated at some ancestral level; this
avoids any unsupported assertion of additive independence
between consecutive scales. -/
theorem separated_sum_tree {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d))
    (hP:P.Nonempty)(hQ:Q.Nonempty)(hPg:GridPoints (baseScale L n) P)(hQg:GridPoints (baseScale L n) Q)
    (c:ℕ→ℝ)(hc:∀i<n,0≤c i)
    (hLocal:∀i<n,∀p∈sumPairLevels L i P Q,
      ∃F⊆sumPairChildren L i P Q p,(c i:ℝ)≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖):
    (∏i∈Finset.range n,c i)≤((P+Q).card:ℝ):=by
  have hLevels:∀j≤n,∃F⊆sumPairLevels L j P Q,hierarchicalSep b L j F∧(∏i∈Finset.range j,c i)≤F.card:=by
    intro j hj
    induction j with
    |zero=>
      obtain ⟨p,hp⟩:=hP.image (snap (baseScale L 0))
      obtain ⟨q,hq⟩:=hQ.image (snap (baseScale L 0))
      refine ⟨{(p,q)},Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨hp,hq⟩),?_,by simp⟩
      intro x hx y hy hne
      exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    |succ j ih=>
      obtain ⟨F,hF,hSep,hCard⟩:=ih (by omega:j≤n)
      have hj':j<n:=by omega
      have hChoice:∀p:Param d×Param d,∃G:Finset (Param d×Param d),p∈F→
          G⊆sumPairChildren L j P Q p∧c j≤G.card∧
            ∀x∈G,∀y∈G,x≠y→(4*(d:ℝ))*baseScale L (j+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
        intro p
        by_cases hp:p∈F
        · obtain ⟨G,hG,hCg,hS⟩:=hLocal j hj' p (hF hp)
          exact ⟨G,fun _=>⟨hG,hCg,hS⟩⟩
        · exact ⟨∅,fun H=>(hp H).elim⟩
      choose G hG using hChoice
      let F':=F.biUnion G
      have hF':F'⊆sumPairLevels L (j+1) P Q:=by
        intro x hx
        obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
        exact (sumPairChildren_mem ((hG p hp).1 hx)).1
      have hSep':hierarchicalSep b L (j+1) F':=by
        intro x hx y hy hne
        obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
        obtain ⟨q,hq,hyq⟩:=Finset.mem_biUnion.mp hy
        have hxPar:= (sumPairChildren_mem ((hG p hp).1 hxp)).2
        have hyPar:= (sumPairChildren_mem ((hG q hq).1 hyq)).2
        by_cases he:p=q
        · have hyq':y∈G p:=he.symm ▸ hyq
          have H:= (hG p hp).2.2 x hxp y hyq' hne
          refine ⟨j+1,le_rfl,?_⟩
          rw [sumPair_self (hF' hx),sumPair_self (hF' hy)]
          exact H
        · obtain ⟨i,hi,hS⟩:=hSep p hp q hq he
          refine ⟨i,hi.trans (Nat.le_succ j),?_⟩
          rw [←sumPairParent_nested hi x,←sumPairParent_nested hi y,hxPar,hyPar]
          exact hS
      have hD:∀p∈F,∀q∈F,p≠q→Disjoint (G p) (G q):=by
        intro p hp q hq hpq
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact hpq (((sumPairChildren_mem ((hG p hp).1 hz1)).2).symm.trans (sumPairChildren_mem ((hG q hq).1 hz2)).2)
      have hC:(F.card:ℝ)*c j≤F'.card:=by
        unfold F'
        rw [Finset.card_biUnion hD,Nat.cast_sum]
        calc
          _=∑p∈F,c j:=by simp
          _≤_:=Finset.sum_le_sum fun p hp=>(hG p hp).2.1
      refine ⟨F',hF',hSep',?_⟩
      rw [Finset.prod_range_succ]
      exact (mul_le_mul_of_nonneg_right hCard (hc j hj')).trans hC
  obtain ⟨F,hF,hSep,hCard⟩:=hLevels n le_rfl
  have hFSub:F⊆P×ˢQ:=by
    simpa [sumPairLevels,cubeParent_id hPg,cubeParent_id hQg] using hF
  have H:(F.image (sumPairPoint b)).card=F.card:=Finset.card_image_of_injOn (hierarchicalSep_sum_injective b L n F hSep)
  have hOut:F.image (sumPairPoint b)⊆P.image (framePoint b)+Q.image (framePoint b):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp (hFSub hp)
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image_of_mem _ h1,_,Finset.mem_image_of_mem _ h2,rfl⟩
  have hUp:=Finset.card_le_card hOut
  rw [H,framePoint_sumset_card] at hUp
  exact hCard.trans (by exact_mod_cast hUp)

end
end R339.CSWZ

end

/-! ## R339.CSWZLocalSumPacking -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) cswzLocalSumPackingLatticeDecidable {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma packing_card_grid {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P:Finset E)(hP:P.Nonempty)(C:ℕ)(hInj:Set.InjOn (orthGridCode b a h) P):
    P.card≤packingSize P id ((C:ℝ)*h)*(4*C+3)^d:=by
  obtain ⟨y,hy,Q,hQ,hQn,hC,hBall⟩:=packing_heavy_ball P hP id (mul_nonneg (Nat.cast_nonneg C) hh.le)
  have hDiam:∀x∈Q,∀z∈Q,‖x-z‖≤((2*C:ℕ):ℝ)*h:=by
    intro x hx z hz
    have h1:=hBall x hx
    have h2:=hBall z hz
    change ‖x-y‖≤(C:ℝ)*h at h1
    change ‖z-y‖≤(C:ℝ)*h at h2
    have H:=dist_triangle x y z
    rw [dist_eq_norm,dist_eq_norm,dist_comm y z,dist_eq_norm] at H
    push_cast
    linarith
  have hCard:=orthGrid_code_card_diameter b a hh Q (2*C) hDiam
  rw [Finset.card_image_of_injOn (hInj.mono hQ)] at hCard
  exact hC.trans (Nat.mul_le_mul_left _ (by simpa [show 2*(2*C)+3=4*C+3 by omega] using hCard))

def sumPackConstant (d:ℕ):ℕ:=(16*d+3)^d

theorem local_max_sum_pairs {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P Q:Finset E)(hP:P.Nonempty)(hQ:Q.Nonempty)
    (hPI:Set.InjOn (orthGridCode b a h) P)(hQI:Set.InjOn (orthGridCode b a h) Q):
    ∃F⊆P×ˢQ,((max P.card Q.card:ℕ):ℝ)/(sumPackConstant d:ℝ)≤F.card∧
      ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*h<‖(x.1+x.2)-(y.1+y.2)‖:=by
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  rcases le_total P.card Q.card with hpq|hqp
  · obtain ⟨p,hp⟩:=hP
    let V:=maxSepSet Q id (((4*d:ℕ):ℝ)*h)
    let F:Finset (E×E):={p}×ˢV
    have hV:=maxSepSet_spec Q id (((4*d:ℕ):ℝ)*h)
    have hCard:=packing_card_grid b a hh Q hQ (4*d) hQI
    refine ⟨F,Finset.product_subset_product (Finset.singleton_subset_iff.mpr hp) hV.1,?_,?_⟩
    · rw [max_eq_right hpq,div_le_iff₀ hC]
      have hF:F.card=V.card:=by simp [F]
      rw [hF]
      exact_mod_cast (show Q.card≤V.card*sumPackConstant d by simpa [V,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard)
    · intro x hx y hy hne
      obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
      obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
      have he:x.1=y.1:=(Finset.mem_singleton.mp hx1).trans (Finset.mem_singleton.mp hy1).symm
      have hne':x.2≠y.2:=fun H=>hne (Prod.ext he H)
      have HS:=hV.2.1 x.2 hx2 y.2 hy2 hne'
      rw [he,add_sub_add_left_eq_sub]
      push_cast at HS
      exact HS
  · obtain ⟨q,hq⟩:=hQ
    let U:=maxSepSet P id (((4*d:ℕ):ℝ)*h)
    let F:Finset (E×E):=U×ˢ{q}
    have hU:=maxSepSet_spec P id (((4*d:ℕ):ℝ)*h)
    have hCard:=packing_card_grid b a hh P hP (4*d) hPI
    refine ⟨F,Finset.product_subset_product hU.1 (Finset.singleton_subset_iff.mpr hq),?_,?_⟩
    · rw [max_eq_left hqp,div_le_iff₀ hC]
      have hF:F.card=U.card:=by simp [F]
      rw [hF]
      exact_mod_cast (show P.card≤U.card*sumPackConstant d by simpa [U,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard)
    · intro x hx y hy hne
      obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
      obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
      have he:x.2=y.2:=(Finset.mem_singleton.mp hx2).trans (Finset.mem_singleton.mp hy2).symm
      have hne':x.1≠y.1:=fun H=>hne (Prod.ext H he)
      have HS:=hU.2.1 x.1 hx1 y.1 hy1 hne'
      rw [he,add_sub_add_right_eq_sub]
      push_cast at HS
      exact HS

/-- Lower local separated sum count via a genuine transverse
projection packing of P and genuine near-plane geometry of Q.
This is the finite geometric step underlying Shmerkin Lemma3.4. -/
theorem local_projection_sum_pairs {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)
    (P Q:Finset E)(hQ:Q.Nonempty)(hQI:Set.InjOn (orthGridCode b a h) Q)
    (W:Submodule ℝ E)(c:E)(T:ℝ)(hT:0≤T)(hTube:∀x∈Q,∃z:W,‖x-(c+(z:E))‖≤T*h):
    ∃F⊆P×ˢQ,(packingSize P (perpProjection W) ((2*T+4*d)*h):ℝ)*(Q.card:ℝ)/(sumPackConstant d:ℝ)≤F.card∧
      ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*h<‖(x.1+x.2)-(y.1+y.2)‖:=by
  let U:=maxSepSet P (perpProjection W) ((2*T+4*d)*h)
  let V:=maxSepSet Q id (((4*d:ℕ):ℝ)*h)
  let F:=U×ˢV
  have hU:=maxSepSet_spec P (perpProjection W) ((2*T+4*d)*h)
  have hV:=maxSepSet_spec Q id (((4*d:ℕ):ℝ)*h)
  have hCard:=packing_card_grid b a hh Q hQ (4*d) hQI
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  refine ⟨F,Finset.product_subset_product hU.1 hV.1,?_,?_⟩
  · rw [div_le_iff₀ hC]
    have hF:F.card=U.card*V.card:=Finset.card_product _ _
    rw [hF,Nat.cast_mul]
    have H:Q.card≤V.card*sumPackConstant d:=by
      simpa [V,packingSize,sumPackConstant,show 4*(4*d)+3=16*d+3 by omega] using hCard
    have HR:(Q.card:ℝ)≤(V.card:ℝ)*sumPackConstant d:=by exact_mod_cast H
    change (U.card:ℝ)*(Q.card:ℝ)≤_
    exact (mul_le_mul_of_nonneg_left HR (Nat.cast_nonneg _)).trans_eq (by ring)
  · intro x hx y hy hne
    obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
    obtain ⟨hy1,hy2⟩:=Finset.mem_product.mp hy
    by_cases he:x.1=y.1
    · have hne':x.2≠y.2:=fun H=>hne (Prod.ext he H)
      have HS:=hV.2.1 x.2 hx2 y.2 hy2 hne'
      rw [he,add_sub_add_left_eq_sub]
      push_cast at HS
      exact HS
    · have hSep:=hU.2.1 x.1 hx1 y.1 hy1 he
      have hNearx:‖perpProjection W x.2-perpProjection W c‖≤T*h:=
        (perpProjection_near_tube W x.2 c _).mpr (hTube x.2 (hV.1 hx2))
      have hNeary:‖perpProjection W y.2-perpProjection W c‖≤T*h:=
        (perpProjection_near_tube W y.2 c _).mpr (hTube y.2 (hV.1 hy2))
      have hTri:‖perpProjection W x.2-perpProjection W y.2‖≤2*T*h:=by
        have H:=dist_triangle (perpProjection W x.2) (perpProjection W c) (perpProjection W y.2)
        rw [dist_eq_norm,dist_eq_norm,dist_comm (perpProjection W c),dist_eq_norm] at H
        linarith
      have H:=perpProjection_norm W ((x.1+x.2)-(y.1+y.2))
      have hRev:‖perpProjection W x.1-perpProjection W y.1‖≤
        ‖perpProjection W ((x.1+x.2)-(y.1+y.2))‖+‖perpProjection W x.2-perpProjection W y.2‖:=by
        have he:perpProjection W x.1-perpProjection W y.1=
            perpProjection W ((x.1+x.2)-(y.1+y.2))-(perpProjection W x.2-perpProjection W y.2):=by
          simp only [map_sub,map_add]
          abel
        rw [he]
        exact norm_sub_le _ _
      exact lt_of_lt_of_le (by linarith : (4*(d:ℝ))*h<‖perpProjection W ((x.1+x.2)-(y.1+y.2))‖) H

end
end R339.CSWZ

end

/-! ## R339.CSWZMaxBranchSum -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def branchData {d:ℕ}(L n:ℕ)(P:Finset (Param d))(R:ℕ→ℕ):Prop:=
  CubeUniform L n P∧∀i<n,0<R i∧R i≤(2^L)^d∧
    ∀u∈cubeParent L i P,(cubeChildren L i (cubeParent L (i+1) P) u).card=R i

lemma rankTree_branchData {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){P:Finset (Param d)}{r R:ℕ→ℕ}
    (h:rankTreeData b L n P r R):branchData L n P R:=
  ⟨h.1,fun i hi=>⟨(h.2 i hi).2.1,(h.2 i hi).2.2.1,fun u hu=>((h.2 i hi).2.2.2.2 u hu).1⟩⟩

lemma branchData_exists {d L n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:CubeUniform L n P):
    ∃R:ℕ→ℕ,branchData L n P R:=by
  have H:∀i:ℕ,∃R:ℕ,i<n→0<R∧R≤(2^L)^d∧∀u∈cubeParent L i P,
      (cubeChildren L i (cubeParent L (i+1) P) u).card=R:=by
    intro i
    by_cases hi:i<n
    · obtain ⟨R,hR,H⟩:=(cubeUniform_levels hPg h).2 i hi
      obtain ⟨u,hu⟩:=(cubeUniform_nonempty h).image (snap (baseScale L i))
      have HC:=cubeChildren_count_bound (cubeParent_grid L (i+1) P) (cubeParent_half hHalf) u
        (by rwa [cubeParent_nested (Nat.le_succ i)])
      rw [H u hu] at HC
      exact ⟨R,fun _=>⟨hR,HC,H⟩⟩
    · exact ⟨1,fun H=>(hi H).elim⟩
  choose R hR using H
  exact ⟨R,h,fun i hi=>hR i hi⟩

lemma branchData_step_card {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}
    (h:branchData L n P R){i:ℕ}(hi:i<n):
    (cubeParent L (i+1) P).card=(cubeParent L i P).card*R i:=by
  rw [cubeChildren_card_sum L i,cubeParent_nested (Nat.le_succ i)]
  rw [Finset.sum_congr rfl (fun u hu=>(h.2 i hi).2.2 u hu)]
  simp

lemma branchData_log_card {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:branchData L n P R):
    Real.log P.card=∑i∈Finset.range n,Real.log (R i):=by
  have H:∀j≤n,(cubeParent L j P).card=∏i∈Finset.range j,R i:=by
    intro j hj
    induction j with
    |zero=>rw [cubeParent_zero_card (cubeUniform_nonempty h.1) hHalf];simp
    |succ j ih=>rw [branchData_step_card h (by omega:j<n),ih (by omega:j≤n),Finset.prod_range_succ]
  rw [←cubeParent_id hPg,H n le_rfl,Nat.cast_prod,Real.log_prod]
  intro i hi
  exact_mod_cast (h.2 i (Finset.mem_range.mp hi)).1.ne'

lemma frame_gridCode_injOn {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))
    (hPg:GridPoints (baseScale L i) P):
    Set.InjOn (orthGridCode b (fun _=>0) (baseScale L i)) (P.image (framePoint b):Set E):=by
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  change rankCode b L i (framePoint b p)=rankCode b L i (framePoint b q) at he
  rw [rankCode_framePoint,rankCode_framePoint] at he
  congr 1
  calc
    p=snap (baseScale L i) p:=(snap_id_grid (baseScale_pos L i) p (hPg p hp)).symm
    _=snap (baseScale L i) q:=congrArg (gridCenter (baseScale L i)) he
    _=q:=snap_id_grid (baseScale_pos L i) q (hPg q hq)

lemma framePair_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):
    Function.Injective (fun p:Param d×Param d=>(framePoint b p.1,framePoint b p.2)):=by
  intro p q he
  exact Prod.ext (framePoint_injective b (congrArg Prod.fst he)) (framePoint_injective b (congrArg Prod.snd he))

lemma framePair_product {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d)):
    (P×ˢQ).image (fun p=>(framePoint b p.1,framePoint b p.2))=
      P.image (framePoint b)×ˢQ.image (framePoint b):=by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).1,Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).2⟩
  · intro hx
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hx
    obtain ⟨p,hp,he1⟩:=Finset.mem_image.mp h1
    obtain ⟨q,hq,he2⟩:=Finset.mem_image.mp h2
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,Prod.ext he1 he2⟩

theorem physical_sum_pair_pullback {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d))
    (F:Finset (E×E))(hF:F⊆P.image (framePoint b)×ˢQ.image (framePoint b)):
    ∃G⊆P×ˢQ,G.card=F.card∧
      ∀p∈G,(framePoint b p.1,framePoint b p.2)∈F:=by
  let f:=fun p:Param d×Param d=>(framePoint b p.1,framePoint b p.2)
  let G:=(P×ˢQ).filter fun p=>f p∈F
  have hImage:G.image f=F:=by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      have hx':x∈(P×ˢQ).image f:=by rw [framePair_product b P Q];exact hF hx
      obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hx'
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he.symm ▸ hx⟩,he⟩
  exact ⟨G,Finset.filter_subset _ _,by rw [←hImage,Finset.card_image_of_injective _ (framePair_injective b)],fun p hp=>(Finset.mem_filter.mp hp).2⟩

/-- A uniform pair of actual trees gives the sumset lower bound
with the maximum branch at every scale. This specialized
full-rank comparison is enough for the A side of CSWZ I Thm3.4. -/
theorem actual_max_branch_sum {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P Q:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hQg:GridPoints (baseScale L n) Q)
    (R S:ℕ→ℕ)(hP:branchData L n P R)(hQ:branchData L n Q S):
    (∑i∈Finset.range n,Real.log (max (R i) (S i):ℕ))≤Real.log (P+Q).card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let c:=fun i:ℕ=>((max (R i) (S i):ℕ):ℝ)/(sumPackConstant d:ℝ)
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  have H:=separated_sum_tree b P Q (cubeUniform_nonempty hP.1) (cubeUniform_nonempty hQ.1) hPg hQg c
    (fun i hi=>div_nonneg (Nat.cast_nonneg _) hC.le)
  have hLocal:∀i<n,∀p∈sumPairLevels L i P Q,
      ∃F⊆sumPairChildren L i P Q p,c i≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
    intro i hi p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
    let A:=cubeChildren L i (cubeParent L (i+1) P) p.1
    let B:=cubeChildren L i (cubeParent L (i+1) Q) p.2
    have hA:A.card=R i:=(hP.2 i hi).2.2 p.1 hp1
    have hB:B.card=S i:=(hQ.2 i hi).2.2 p.2 hp2
    have hAn:A.Nonempty:=Finset.card_pos.mp (hA.symm ▸ (hP.2 i hi).1)
    have hBn:B.Nonempty:=Finset.card_pos.mp (hB.symm ▸ (hQ.2 i hi).1)
    have hAg:GridPoints (baseScale L (i+1)) A:=gridPoint_subset (cubeParent_grid L (i+1) P) (Finset.filter_subset _ _)
    have hBg:GridPoints (baseScale L (i+1)) B:=gridPoint_subset (cubeParent_grid L (i+1) Q) (Finset.filter_subset _ _)
    obtain ⟨F,hF,hCard,hSep⟩:=local_max_sum_pairs b (fun _=>0) (baseScale_pos L (i+1))
      (A.image (framePoint b)) (B.image (framePoint b)) (hAn.image _) (hBn.image _)
      (frame_gridCode_injOn b L (i+1) A hAg) (frame_gridCode_injOn b L (i+1) B hBg)
    obtain ⟨G,hG,hGC,hMap⟩:=physical_sum_pair_pullback b A B F hF
    refine ⟨G,hG,?_,?_⟩
    · rw [hGC]
      rw [Finset.card_image_of_injective _ (framePoint_injective b),Finset.card_image_of_injective _ (framePoint_injective b),hA,hB] at hCard
      exact hCard
    · intro x hx y hy hne
      exact hSep _ (hMap x hx) _ (hMap y hy) (fun H=>hne (framePair_injective b H))
  have hProd:=H hLocal
  have hc:∀i∈Finset.range n,0<c i:=by
    intro i hi
    apply div_pos _ hC
    exact_mod_cast (lt_of_lt_of_le (hP.2 i (Finset.mem_range.mp hi)).1 (le_max_left _ _))
  have hPos:0<∏i∈Finset.range n,c i:=Finset.prod_pos hc
  have hLog:=Real.log_le_log hPos hProd
  rw [Real.log_prod (fun i hi=>(hc i hi).ne')] at hLog
  have he: ∑i∈Finset.range n,Real.log (c i)=
      (∑i∈Finset.range n,Real.log (max (R i) (S i):ℕ))-(n:ℝ)*Real.log (sumPackConstant d):=by
    have H':∀i∈Finset.range n,Real.log (c i)=Real.log (max (R i) (S i):ℕ)-Real.log (sumPackConstant d):=by
      intro i hi
      unfold c
      rw [Real.log_div (by exact_mod_cast (lt_of_lt_of_le (hP.2 i (Finset.mem_range.mp hi)).1 (le_max_left _ _)).ne') hC.ne']
    rw [Finset.sum_congr rfl H',Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  rw [he] at hLog
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZProjectionTransport -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000
variable {I J F G E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma packingSize_image_transport [NormedAddCommGroup F][NormedAddCommGroup G]
    (P:Finset I)(t:I→J)(ht:Function.Injective t)(f:I→F)(g:J→G)(ρ σ:ℝ)
    (hEq:∀x y:I,ρ<‖f x-f y‖↔σ<‖g (t x)-g (t y)‖):
    packingSize (P.image t) g σ=packingSize P f ρ:=by
  apply le_antisymm
  · let U:=maxSepSet (P.image t) g σ
    let V:=P.filter (fun x=>t x∈U)
    have hU:=maxSepSet_spec (P.image t) g σ
    have hV:V.image t=U:=by
      ext y
      constructor
      · intro hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (hU.1 hy)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hy⟩,he⟩
    have hCard:U.card=V.card:=by rw [←hV,Finset.card_image_of_injective _ ht]
    have hSep:separatedSubset f ρ V:=by
      intro x hx y hy hne
      exact (hEq x y).mpr (hU.2.1 _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (fun he=>hne (ht he)))
    change U.card≤packingSize P f ρ
    rw [hCard]
    exact (maxSepSet_spec P f ρ).2.2 V (Finset.filter_subset _ _) hSep
  · let U:=maxSepSet P f ρ
    have hU:=maxSepSet_spec P f ρ
    have hSep:separatedSubset g σ (U.image t):=by
      intro x hx y hy hne
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
      exact (hEq u v).mp (hU.2.1 u hu v hv (fun H=>hne (congrArg t H)))
    have H:=(maxSepSet_spec (P.image t) g σ).2.2 (U.image t) (Finset.image_subset_image hU.1) hSep
    rw [Finset.card_image_of_injective _ ht] at H
    exact H

def affineScalePoint (s:ℝ)(u x:E):E:=u+s•x
lemma affineScalePoint_injective {s:ℝ}(hs:0< s)(u:E):Function.Injective (affineScalePoint s u):=by
  intro x y h
  have H:s•x=s•y:=add_left_cancel h
  have H':=congrArg (fun v:E=>s⁻¹•v) H
  simpa [smul_smul,inv_mul_cancel₀ hs.ne'] using H'
lemma projectionPacking_affine (P:Finset E)(W:Submodule ℝ E)(ρ:ℝ){s:ℝ}(hs:0< s)(u:E):
    packingSize (P.image (affineScalePoint s u)) (perpProjection W) (s*ρ)=packingSize P (perpProjection W) ρ:=by
  apply packingSize_image_transport P (affineScalePoint s u) (affineScalePoint_injective hs u)
  intro x y
  unfold affineScalePoint
  simp only [←map_sub]
  rw [add_sub_add_left_eq_sub,←smul_sub,map_smul,norm_smul,Real.norm_of_nonneg hs.le]
  exact ⟨fun h=>mul_lt_mul_of_pos_left h hs,fun h=>lt_of_mul_lt_mul_left h hs.le⟩
lemma projectionPack_affine (P:Finset E)(r:ℕ)(ρ:ℝ){s:ℝ}(hs:0< s)(u:E):
    projectionPack (P.image (affineScalePoint s u)) (s*ρ) r=projectionPack P ρ r:=by
  apply le_antisymm
  · obtain ⟨W,hW,hPack⟩:=projectionPack_spec P ρ r
    exact (projectionPack_min _ _ _ W hW).trans ((projectionPacking_affine P W ρ hs u).le.trans hPack)
  · obtain ⟨W,hW,hPack⟩:=projectionPack_spec (P.image (affineScalePoint s u)) (s*ρ) r
    exact (projectionPack_min _ _ _ W hW).trans ((projectionPacking_affine P W ρ hs u).ge.trans hPack)

end
end R339.CSWZ

end

/-! ## R339.CSWZPackLabelTree -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def projectionRadius (d:ℕ):ℝ:=2*((2*d+1:ℕ):ℝ)+4*d

def digitPack {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d)):ℕ:=
  projectionPack (S.image (digitPoint b L)) (projectionRadius d*dyScale L) r

lemma digitPack_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d)):
    digitPack b L r S≤(2^L)^d:=by
  unfold digitPack
  refine (projectionPack_le _ _ _).trans (Finset.card_image_le.trans ?_)
  simpa [CubeAlphabet,Fintype.card_fun] using Finset.card_le_univ S
lemma digitPack_pos {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d))(hS:S.Nonempty):
    0<digitPack b L r S:=projectionPack_pos _ (hS.image _) _ _

def digitPackLabel {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)(S:Finset (CubeAlphabet L d)):Fin (L*d+1):=
  ⟨Nat.log 2 (digitPack b L (r i) S),by
    have H:Nat.log 2 (digitPack b L (r i) S)≤L*d:=by
      have hEq:Nat.log 2 ((2:ℕ)^(L*d))=L*d:=by rw [Nat.log_pow (by norm_num)]
      rw [←hEq]
      apply Nat.log_monotone
      rw [pow_mul]
      exact digitPack_le b L _ S
    omega⟩

lemma digitPackLabel_lower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)
    (S:Finset (CubeAlphabet L d))(hS:S.Nonempty):
    2^(digitPackLabel b L r i S).val≤digitPack b L (r i) S:=
  Nat.pow_log_le_self 2 (digitPack_pos b L _ S hS).ne'
lemma digitPackLabel_upper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)
    (S:Finset (CubeAlphabet L d)):
    digitPack b L (r i) S<2^((digitPackLabel b L r i S).val+1):=
  Nat.lt_pow_succ_log_self (by norm_num) _

lemma frame_child_digit_image {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    (cubeChildren L n (P.image (cubePoint (n+1))) (cubePoint n v)).image (framePoint b)=
    (((wordFiber P v).image (fun w=>w (Fin.last n))).image (digitPoint b L)).image
      (affineScalePoint (baseScale L n) (framePoint b (cubePoint n v))):=by
  rw [cubeChildren_image_eq,Finset.image_image,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro w hw
  simp only [Function.comp_def,affineScalePoint]
  rw [framePoint_cube_succ,(Finset.mem_filter.mp hw).2]

lemma frame_child_digitPack {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n)(r:ℕ):
    projectionPack ((cubeChildren L n (P.image (cubePoint (n+1))) (cubePoint n v)).image (framePoint b))
      (projectionRadius d*baseScale L (n+1)) r=
      digitPack b L r ((wordFiber P v).image (fun w=>w (Fin.last n))):=by
  rw [frame_child_digit_image]
  have hScale:baseScale L (n+1)=baseScale L n*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
  rw [hScale,show projectionRadius d*(baseScale L n*dyScale L)=baseScale L n*(projectionRadius d*dyScale L) by ring,
    projectionPack_affine _ _ _ (baseScale_pos L n)]
  rfl

def packTreeData {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L n:ℕ)(P:Finset (Param d))(r m R:ℕ→ℕ):Prop:=
  branchData L n P R∧∀i<n,m i≤L*d∧∀u∈cubeParent L i P,
    let K:=projectionPack ((cubeChildren L i (cubeParent L (i+1) P) u).image (framePoint b))
      (projectionRadius d*baseScale L (i+1)) (r i)
    2^(m i)≤K∧K<2^(m i+1)

theorem packTree_of_labelUniform {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ→ℕ)
    (P:Finset (TreeWords (CubeAlphabet L d) n))(h:LabelUniformTree (digitPackLabel b L r) n P):
    ∃m R:ℕ→ℕ,packTreeData b L n (P.image (cubePoint n)) r m R:=by
  have hU:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ h)
  have hPg:GridPoints (baseScale L n) (P.image (cubePoint n)):=by
    intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_grid _ w
  have hHalf:∀x∈P.image (cubePoint n),∀i,0≤x i∧x i<1:=by
    intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_half _ w
  obtain ⟨R,hR⟩:=branchData_exists hPg hHalf hU
  have H:∃m:ℕ→ℕ,∀i<n,m i≤L*d∧∀u∈cubeParent L i (P.image (cubePoint n)),
    let K:=projectionPack ((cubeChildren L i (cubeParent L (i+1) (P.image (cubePoint n))) u).image (framePoint b))
      (projectionRadius d*baseScale L (i+1)) (r i)
    2^(m i)≤K∧K<2^(m i+1):=by
    clear R hR hU hPg hHalf
    induction n with
    |zero=>exact ⟨fun _=>0,by simp⟩
    |succ n ih=>
      obtain ⟨R0,hR0,z,hPar,hFib,hLab⟩:=h
      obtain ⟨m,hm⟩:=ih (parentWords P) hPar
      let m':ℕ→ℕ:=fun i=>if i=n then z.val else m i
      refine ⟨m',?_⟩
      intro i hi
      by_cases he:i=n
      · subst i
        simp only [m',↓reduceIte]
        refine ⟨Nat.le_of_lt_succ z.isLt,?_⟩
        intro u hu
        rw [cubeParent_image_eq] at hu
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
        have hg:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
          intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_grid _ w
        rw [cubeParent_id hg,frame_child_digitPack]
        let D:=(wordFiber P v).image (fun w=>w (Fin.last n))
        have hD:D.Nonempty:=(wordFiber_nonempty hv).image _
        have heq:(digitPackLabel b L r n D).val=z.val:=congrArg Fin.val (hLab v hv)
        exact ⟨by rw [←heq];exact digitPackLabel_lower b L r n D hD,by rw [←heq];exact digitPackLabel_upper b L r n D⟩
      · have hi':i<n:=by omega
        simp only [m',if_neg he]
        have H:=hm i hi'
        rw [←cubeParent_image_eq P,cubeParent_nested hi'.le] at H
        refine ⟨H.1,?_⟩
        intro u hu
        have H':=H.2 u hu
        rwa [cubeParent_nested (by omega:i+1≤n)] at H'
  obtain ⟨m,hm⟩:=H
  exact ⟨m,R,hR,hm⟩

theorem pack_tree_extract {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ→ℕ)(P:Finset (Param d))
    (hP:P.Nonempty)(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,∃m R:ℕ→ℕ,packTreeData b L n Q r m R∧P.card≤(2*(L*d+1)^2)^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet L d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hLabel,hLoss⟩:=label_uniform_tree_extract (digitPackLabel b L r) n W hWn
  obtain ⟨m,R,hD⟩:=packTree_of_labelUniform b r V hLabel
  refine ⟨V.image (cubePoint n),?_,m,R,hD,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet L d)=(2:ℕ)^(L*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet L d))=L*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hWcard,hConst,Fintype.card_fin] at hLoss
    rw [Finset.card_image_of_injective _ (cubePoint_inj n)]
    simpa [pow_two,mul_assoc] using hLoss

end
end R339.CSWZ

end

/-! ## R339.CSWZProjectionBranchSum -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual projection branch lower. A is the packing-label
uniform tree (B in Shmerkin's comparison); H carries actual
rank geometry. The log factor is exactly the actual cardinal
of H, not an approximate replacement by its formal dimension. -/
theorem actual_projection_branch_sum {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P H:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHg:GridPoints (baseScale L n) H)
    (hHHalf:∀x∈H,∀i,0≤x i∧x i<1)
    (r m R S:ℕ→ℕ)(hP:packTreeData b L n P r m R)(hH:rankTreeData b L n H r S):
    Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+Real.log H.card≤
      Real.log (P+H).card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let c:=fun i:ℕ=>((2^(m i):ℕ):ℝ)*(S i:ℝ)/(sumPackConstant d:ℝ)
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  have hLocal:∀i<n,∀p∈sumPairLevels L i P H,
      ∃F⊆sumPairChildren L i P H p,c i≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
    intro i hi p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
    let A:=cubeChildren L i (cubeParent L (i+1) P) p.1
    let B:=cubeChildren L i (cubeParent L (i+1) H) p.2
    let A':=A.image (framePoint b)
    let B':=B.image (framePoint b)
    let h:=baseScale L (i+1)
    let T:ℝ:=((2*d+1:ℕ):ℝ)
    have hA:A.card=R i:=(hP.1.2 i hi).2.2 p.1 hp1
    have hB:B.card=S i:=((hH.2 i hi).2.2.2.2 p.2 hp2).1
    have hBn:B.Nonempty:=Finset.card_pos.mp (hB.symm ▸ (hH.2 i hi).2.1)
    have hBg:GridPoints h B:=gridPoint_subset (cubeParent_grid L (i+1) H) (Finset.filter_subset _ _)
    obtain ⟨W,hW,u,hTube⟩:=((hH.2 i hi).2.2.2.2 p.2 hp2).2.1
    have hBTube:∀x∈B',∃z:W,‖x-(u+(z:E))‖≤T*h:=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact hTube y hy
    have hPack:2^(m i)≤packingSize A' (perpProjection W) ((2*T+4*d)*h):=by
      have H1:2^(m i)≤projectionPack A' (projectionRadius d*h) (r i):=((hP.2 i hi).2 p.1 hp1).1
      exact H1.trans (projectionPack_min A' _ _ W hW)
    obtain ⟨F,hF,hCard,hSep⟩:=local_projection_sum_pairs b (fun _=>0) (baseScale_pos L (i+1))
      A' B' (hBn.image _) (frame_gridCode_injOn b L (i+1) B hBg) W u T (by positivity) hBTube
    obtain ⟨G,hG,hGC,hMap⟩:=physical_sum_pair_pullback b A B F hF
    refine ⟨G,hG,?_,?_⟩
    · rw [hGC]
      refine le_trans ?_ hCard
      have hBCard:B'.card=S i:=by unfold B';rw [Finset.card_image_of_injective _ (framePoint_injective b),hB]
      rw [hBCard]
      unfold c
      apply div_le_div_of_nonneg_right _ hC.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPack) (Nat.cast_nonneg _)
    · intro x hx y hy hne
      exact hSep _ (hMap x hx) _ (hMap y hy) (fun H=>hne (framePair_injective b H))
  have hProd:=separated_sum_tree b P H (cubeUniform_nonempty hP.1.1) (cubeUniform_nonempty hH.1)
    hPg hHg c (fun i hi=>by unfold c;positivity) hLocal
  have hcp:∀i∈Finset.range n,0<c i:=by
    intro i hi
    have hS:0<(S i:ℝ):=by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi)).2.1
    unfold c
    positivity
  have hLog:=Real.log_le_log (Finset.prod_pos hcp) hProd
  rw [Real.log_prod (fun i hi=>(hcp i hi).ne')] at hLog
  have hSum:∑i∈Finset.range n,Real.log (c i)=
      Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+(∑i∈Finset.range n,Real.log (S i))-(n:ℝ)*Real.log (sumPackConstant d):=by
    have he:∀i∈Finset.range n,Real.log (c i)=(m i:ℝ)*Real.log 2+Real.log (S i)-Real.log (sumPackConstant d):=by
      intro i hi
      have hS:0<(S i:ℝ):=by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi)).2.1
      unfold c
      rw [Real.log_div (by positivity) hC.ne',Real.log_mul (by positivity) hS.ne']
      push_cast
      rw [Real.log_pow]
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,
      Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_comm _ (Real.log 2)]
  rw [hSum,←rankTree_log_card b hHg hHHalf hH] at hLog
  linarith

/-- A full-rank scale with a deficient A branch costs a positive
explicit log-sum increment. This true count controls the scales
where the final B needs to collapse. -/
theorem max_branch_bad_count {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P H:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHg:GridPoints (baseScale L n) H)
    (hPHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (r R S:ℕ→ℕ)(hP:branchData L n P R)(hH:rankTreeData b L n H r S)
    (ζ η:ℝ)(hη:η<ζ*d)(hL:0<L)
    (hHigh:∀i<n,((r i:ℝ)-η)*blockLog L≤Real.log (S i)):
    (((Finset.range n).filter (fun i=>r i=d ∧ Real.log (R i)<(1-ζ)*(d:ℝ)*blockLog L)).card:ℝ)*
        (ζ*d-η)*blockLog L≤Real.log (P+H).card-Real.log P.card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let A:=(Finset.range n).filter (fun i=>r i=d ∧ Real.log (R i)<(1-ζ)*(d:ℝ)*blockLog L)
  let G:=fun i=>Real.log (max (R i) (S i):ℕ)-Real.log (R i)
  have hG:∀i<n,0≤G i:=by
    intro i hi
    apply sub_nonneg.mpr
    exact Real.log_le_log (by exact_mod_cast (hP.2 i hi).1) (by exact_mod_cast le_max_left (R i) (S i))
  have hBad:∀i∈A,(ζ*d-η)*blockLog L≤G i:=by
    intro i hi
    obtain ⟨hi',he,hR⟩:=Finset.mem_filter.mp hi
    have hHigh':=hHigh i (Finset.mem_range.mp hi')
    rw [he] at hHigh'
    have H:Real.log (S i)≤Real.log (max (R i) (S i):ℕ):=Real.log_le_log
      (by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi')).2.1) (by exact_mod_cast le_max_right (R i) (S i))
    unfold G
    push_cast at hHigh'
    nlinarith
  have hLBound:(A.card:ℝ)*(ζ*d-η)*blockLog L≤∑i∈A,G i:=by
    calc
      _=∑i∈A,(ζ*d-η)*blockLog L:=by simp;ring
      _≤_:=Finset.sum_le_sum hBad
  refine hLBound.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>hG i (Finset.mem_range.mp hi))).trans ?_)
  have H:=actual_max_branch_sum b P H hPg hHg R S hP (rankTree_branchData b hH)
  unfold G
  rw [Finset.sum_sub_distrib,←branchData_log_card hPg hPHalf hP]
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZUniformBranchPruning -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

lemma branchData_parent {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}
    (hPg:GridPoints (baseScale L (n+1)) P)(h:branchData L (n+1) P R):
    branchData L n (cubeParent L n P) R:=by
  refine ⟨(cubeUniform_levels hPg h.1).1 n (Nat.le_succ n),?_⟩
  intro i hi
  obtain ⟨H1,H2,H⟩:=h.2 i (by omega)
  refine ⟨H1,H2,?_⟩
  rw [cubeParent_nested hi.le,cubeParent_nested (by omega:i+1≤n)]
  exact H

/-- General, exact downward branch pruning: at each level a
prescribed number of actual children can be retained inside any
monotone admissible class. The backwards construction retains
all admissible selected children at every kept parent. -/
theorem uniform_branch_prune {d L n:ℕ}{P:Finset (Param d)}{R R':ℕ→ℕ}
    (hPg:GridPoints (baseScale L n) P)(h:branchData L n P R)
    (Good:ℕ→Param d→Finset (Param d)→Prop)
    (hMono:∀i u A B,A⊆B→Good i u B→Good i u A)
    (hR:∀i<n,0<R' i∧R' i≤R i)
    (hChoose:∀i<n,∀u∈cubeParent L i P,
      ∃F⊆cubeChildren L i (cubeParent L (i+1) P) u,R' i≤F.card∧Good i u F):
    ∃Q⊆P,branchData L n Q R'∧
      ∀i<n,∀u∈cubeParent L i Q,Good i u (cubeChildren L i (cubeParent L (i+1) Q) u):=by
  induction n generalizing P with
  |zero=>exact ⟨P,Finset.Subset.refl _,⟨h.1,by simp⟩,by simp⟩
  |succ n ih=>
    let Ppar:=cubeParent L n P
    have hPgPar:=cubeParent_grid L n P
    have hDataPar:=branchData_parent hPg h
    have hChoosePar:∀i<n,∀u∈cubeParent L i Ppar,
      ∃F⊆cubeChildren L i (cubeParent L (i+1) Ppar) u,R' i≤F.card∧Good i u F:=by
      intro i hi u hu
      rw [cubeParent_nested hi.le] at hu
      rw [cubeParent_nested (by omega:i+1≤n)]
      exact hChoose i (by omega) u hu
    obtain ⟨U,hU,hUData,hUGood⟩:=ih hPgPar hDataPar (fun i hi=>hR i (by omega)) hChoosePar
    have hSelect:∀u:Param d,∃F:Finset (Param d),u∈U→
      F⊆cubeChildren L n P u∧F.card=R' n∧Good n u F:=by
      intro u
      by_cases hu:u∈U
      · obtain ⟨F,hF,hFC,hG⟩:=hChoose n (Nat.lt_succ_self n) u (hU hu)
        rw [cubeParent_id hPg] at hF
        obtain ⟨F',hF',hFcard⟩:=Finset.exists_subset_card_eq hFC
        exact ⟨F',fun _=>⟨hF'.trans hF,hFcard,hMono n u F' F hF' hG⟩⟩
      · exact ⟨∅,fun H=>(hu H).elim⟩
    choose F hF using hSelect
    let Q:=U.biUnion F
    have hQ:Q⊆P:=by
      intro x hx
      obtain ⟨u,hu,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF u hu).1 hx)).1
    have hQg:=gridPoint_subset hPg hQ
    have hParent:cubeParent L n Q=U:=by
      ext u
      constructor
      · intro hu
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
        obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
        rw [(Finset.mem_filter.mp ((hF v hv).1 hx)).2]
        exact hv
      · intro hu
        have hN:(F u).Nonempty:=Finset.card_pos.mp (by rw [(hF u hu).2.1];exact (hR n (Nat.lt_succ_self n)).1)
        obtain ⟨x,hx⟩:=hN
        exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨u,hu,hx⟩,(Finset.mem_filter.mp ((hF u hu).1 hx)).2⟩
    have hChild:∀u∈U,cubeChildren L n Q u=F u:=by
      intro u hu
      ext x
      constructor
      · intro hx
        obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
        obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hxQ
        have he:snap (baseScale L n) x=v:=(Finset.mem_filter.mp ((hF v hv).1 hx)).2
        rwa [←hxu,he]
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu,hx⟩,(Finset.mem_filter.mp ((hF u hu).1 hx)).2⟩
    have hQU:CubeUniform L (n+1) Q:=⟨R' n,(hR n (Nat.lt_succ_self n)).1,hParent.symm ▸ hUData.1,
      fun u hu=>by rw [hChild u (hParent ▸ hu),(hF u (hParent ▸ hu)).2.1]⟩
    have hQD:branchData L (n+1) Q R':=by
      refine ⟨hQU,?_⟩
      intro i hi
      by_cases he:i=n
      · subst i
        refine ⟨(hR n (Nat.lt_succ_self n)).1,(hR n (Nat.lt_succ_self n)).2.trans (h.2 n (Nat.lt_succ_self n)).2.1,?_⟩
        intro u hu
        rw [cubeParent_id hQg,hChild u (hParent ▸ hu),(hF u (hParent ▸ hu)).2.1]
      · have hi':i<n:=by omega
        obtain ⟨H1,H2,H⟩:=hUData.2 i hi'
        refine ⟨H1,H2,?_⟩
        rw [←hParent,cubeParent_nested hi'.le,cubeParent_nested (by omega:i+1≤n)] at H
        exact H
    refine ⟨Q,hQ,hQD,?_⟩
    intro i hi u hu
    by_cases he:i=n
    · subst i
      rw [cubeParent_id hQg,hChild u (hParent ▸ hu)]
      exact (hF u (hParent ▸ hu)).2.2
    · have hi':i<n:=by omega
      rw [←cubeParent_nested hi'.le,hParent] at hu
      have H:=hUGood i hi' u hu
      rwa [←hParent,cubeParent_nested (by omega:i+1≤n)] at H

end
end R339.CSWZ

end

/-! ## R339.CSWZExactHyperplanePruning -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def planeHitChildren {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(h:ℝ)(P:Finset (Param d)):Prop:=
  ∃e:E,‖e‖=1∧∃t:ℝ,∀x∈P,∃y:Param d,
    (∀a:Fin d,x a≤y a∧y a<x a+h)∧inner ℝ e (framePoint b y)=t

lemma planeHitChildren_mono {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(h:ℝ){P Q:Finset (Param d)}
    (hPQ:P⊆Q)(H:planeHitChildren b h Q):planeHitChildren b h P:=by
  obtain ⟨e,he,t,H⟩:=H
  exact ⟨e,he,t,fun x hx=>H x (hPQ hx)⟩

lemma unit_normal_of_proper {d:ℕ}(hd:Module.finrank ℝ E=d)(W:Submodule ℝ E)(hW:Module.finrank ℝ W<d):
    ∃e:E,‖e‖=1∧e∈Wᗮ:=by
  have hDim:=W.finrank_add_finrank_orthogonal
  rw [hd] at hDim
  have hPos:0<Module.finrank ℝ Wᗮ:=by omega
  have hne:Wᗮ≠⊥:=fun H=>by rw [H,finrank_bot] at hPos;omega
  obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹•v,?_,Wᗮ.smul_mem _ hv⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

lemma framePoint_coord_inverse {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):
    framePoint b (fun i=>basisCoord b i x)=x:=by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [←basisCoord_repr,framePoint_coord,basisCoord_repr]

lemma framePoint_center_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){h:ℝ}(hh:0<h)(x:Param d):
    ‖framePoint b (x+fun _=>h/2)-framePoint b x‖≤(d:ℝ)*h/2:=by
  rw [framePoint_add,add_sub_cancel_left]
  refine (basis_norm_le_sum b _).trans ?_
  simp only [framePoint_coord,abs_of_nonneg (show 0≤h/2 from by positivity),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- For a corner x and a unit normal, every plane whose offset
differs from the center's offset by <= h/4 hits the actual
interior of the half-open h-child cube. -/
lemma plane_hits_child_of_offset {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){h:ℝ}(hh:0<h)(x:Param d)
    (e:E)(he:‖e‖=1)(t:ℝ)
    (hNear:|t-inner ℝ e (framePoint b (x+fun _=>h/2))|≤h/4):
    ∃y:Param d,(∀a:Fin d,x a≤y a∧y a<x a+h)∧inner ℝ e (framePoint b y)=t:=by
  let z:=framePoint b (x+fun _=>h/2)
  let s:=t-inner ℝ e z
  let y:=fun i=>basisCoord b i (z+s•e)
  refine ⟨y,?_,?_⟩
  · intro a
    have hc:|basisCoord b a e|≤1:=by
      change |inner ℝ (b a) e|≤_
      simpa [b.orthonormal.1 a,he] using abs_real_inner_le_norm (b a) e
    have hD:|s*basisCoord b a e|≤h/4:=by
      rw [abs_mul]
      exact (mul_le_mul hNear hc (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    unfold y z
    rw [map_add,map_smul,smul_eq_mul,framePoint_coord,Pi.add_apply]
    rw [abs_le] at hD
    constructor <;> linarith
  · rw [framePoint_coord_inverse]
    have Hi:inner ℝ e e=1:=by rw [real_inner_self_eq_norm_sq,he,one_pow]
    rw [inner_add_right,real_inner_smul_right,Hi,mul_one]
    unfold s
    ring

def planeShiftConstant (d T:ℕ):ℕ:=2*(4*(T+d)+2)+1

/-- Every genuine finite set of child corners near a proper
affine plane has a large subset whose *actual half-open child
cubes* intersect one hyperplane. Explicit finite shift family,
not replacement by a thickened plane. -/
theorem tube_to_exact_plane {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(P:Finset (Param d))(hP:P.Nonempty)(W:Submodule ℝ E)(hW:Module.finrank ℝ W<d)
    (c:E)(T:ℕ)(hTube:∀x∈P,∃z:W,‖framePoint b x-(c+(z:E))‖≤(T:ℝ)*h):
    ∃Q⊆P,Q.Nonempty∧P.card≤planeShiftConstant d T*Q.card∧planeHitChildren b h Q:=by
  obtain ⟨e,he,hE⟩:=unit_normal_of_proper hd W hW
  let center:=fun x:Param d=>framePoint b (x+fun _=>h/2)
  let q:=fun x:Param d=>4*(inner ℝ e (center x)-inner ℝ e c)/h
  let f:=fun x=>⌊q x⌋
  let J:ℕ:=4*(T+d)+2
  have hJ:∀x∈P,f x∈Finset.Icc (-(J:ℤ)) (J:ℤ):=by
    intro x hx
    obtain ⟨z,hz⟩:=hTube x hx
    have hOrth:inner ℝ e (z:E)=0:=by
      have H:inner ℝ (z:E) e=0:=(Submodule.mem_orthogonal W e).mp hE _ z.2
      simpa [real_inner_comm] using H
    have hDiff:|inner ℝ e (framePoint b x)-inner ℝ e c|≤(T:ℝ)*h:=by
      have H:=abs_real_inner_le_norm e (framePoint b x-(c+(z:E)))
      rw [inner_sub_right,inner_add_right,hOrth,add_zero,he,one_mul] at H
      exact H.trans hz
    have hNorm:=framePoint_center_norm b hh x
    have hCenter:|inner ℝ e (center x)-inner ℝ e (framePoint b x)|≤(d:ℝ)*h/2:=by
      rw [←inner_sub_right]
      have H:|inner ℝ e (center x-framePoint b x)|≤‖center x-framePoint b x‖:=by simpa [he] using abs_real_inner_le_norm e (center x-framePoint b x)
      exact H.trans hNorm
    have hQ:|q x|≤4*((T:ℝ)+d):=by
      unfold q
      rw [abs_div,abs_of_pos hh,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))]
      have hTri:|inner ℝ e (center x)-inner ℝ e c|≤
          |inner ℝ e (center x)-inner ℝ e (framePoint b x)|+|inner ℝ e (framePoint b x)-inner ℝ e c|:=by
        simpa [Real.dist_eq] using dist_triangle (inner ℝ e (center x)) (inner ℝ e (framePoint b x)) (inner ℝ e c)
      apply (div_le_iff₀ hh).mpr
      nlinarith
    have hf1:=Int.floor_le (q x)
    have hf2:=Int.lt_floor_add_one (q x)
    rw [abs_le] at hQ
    apply Finset.mem_Icc.mpr
    have H0:-(J:ℝ)≤(f x:ℝ)∧(f x:ℝ)≤J:=by unfold J f;push_cast;constructor <;> linarith
    exact ⟨by exact_mod_cast H0.1,by exact_mod_cast H0.2⟩
  let V:=Finset.Icc (-(J:ℤ)) (J:ℤ)
  have hV:V.Nonempty:=⟨0,Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  obtain ⟨k,hk,hMax⟩:=Finset.exists_max_image V (fun k=>(P.filter fun x=>f x=k).card) hV
  let Q:=P.filter (fun x=>f x=k)
  have hC:P.card≤V.card*Q.card:=by
    rw [Finset.card_eq_sum_card_fiberwise hJ]
    calc
      _≤∑j∈V,Q.card:=Finset.sum_le_sum fun j hj=>hMax j hj
      _=_:=by simp
  have hVC:V.card=planeShiftConstant d T:=by
    unfold V J planeShiftConstant
    rw [Int.card_Icc]
    omega
  have hQ:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra H
    have hZero:Q.card=0:=Nat.eq_zero_of_not_pos H
    rw [hZero,mul_zero] at hC
    exact (Nat.not_le_of_lt hP.card_pos) hC
  refine ⟨Q,Finset.filter_subset _ _,hQ,hVC ▸ hC,e,he,inner ℝ e c+(k:ℝ)*h/4,?_⟩
  intro x hx
  have hxF:f x=k:=(Finset.mem_filter.mp hx).2
  have hf1:=Int.floor_le (q x)
  have hf2:=Int.lt_floor_add_one (q x)
  change (f x:ℝ)≤q x at hf1
  change q x<(f x:ℝ)+1 at hf2
  rw [hxF] at hf1 hf2
  have H1 : ((k:ℝ)*h/4) ≤ inner ℝ e (center x)-inner ℝ e c:=by
    unfold q at hf1
    nlinarith [(le_div_iff₀ hh).mp hf1]
  have H2:inner ℝ e (center x)-inner ℝ e c≤((k:ℝ)+1)*h/4:=by
    unfold q at hf2
    nlinarith [(div_lt_iff₀ hh).mp hf2]
  apply plane_hits_child_of_offset b hh x e he
  change |inner ℝ e c+(k:ℝ)*h/4-inner ℝ e (center x)|≤h/4
  rw [abs_le]
  constructor <;> linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZPackPlanePrune -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma framePoint_preimage_subset {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P:Finset (Param d))(F:Finset E)
    (hF:F⊆P.image (framePoint b)):
    ∃Q⊆P,Q.card=F.card∧Q.image (framePoint b)=F:=by
  let Q:=P.filter (fun x=>framePoint b x∈F)
  have he:Q.image (framePoint b)=F:=by
    ext x
    constructor
    · intro hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,he⟩:=Finset.mem_image.mp (hF hx)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,he.symm ▸ hx⟩,he⟩
  exact ⟨Q,Finset.filter_subset _ _,by rw [←he,Finset.card_image_of_injective _ (framePoint_injective b)],he⟩

def packPlaneLoss (d m:ℕ):ℕ:=2^(m+1)*planeShiftConstant d (8*d+2)
lemma packPlaneLoss_pos (d m:ℕ):0<packPlaneLoss d m:=by unfold packPlaneLoss planeShiftConstant;positivity

/-- Recover actual hyperplane-intersecting children from a
transverse pack label with a single dimension-only finite loss. -/
theorem pack_label_exact_plane {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(P:Finset (Param d))(hP:P.Nonempty)(r m:ℕ)(hr:r<d)
    (hPack:projectionPack (P.image (framePoint b)) (projectionRadius d*h) r<2^(m+1)):
    ∃Q⊆P,Q.Nonempty∧P.card≤packPlaneLoss d m*Q.card∧planeHitChildren b h Q:=by
  let P':=P.image (framePoint b)
  have hRad:0≤projectionRadius d*h:=by unfold projectionRadius;positivity
  obtain ⟨W,hW,c,F,hF,hFn,hFC,hTube⟩:=projectionPack_heavy_tube P' (hP.image _) hRad r
  obtain ⟨U,hU,hUC,hUE⟩:=framePoint_preimage_subset b P F hF
  have hUn:U.Nonempty:=Finset.card_pos.mp (hUC.symm ▸ hFn.card_pos)
  have hUT:∀x∈U,∃z:W,‖framePoint b x-(c+(z:E))‖≤((8*d+2:ℕ):ℝ)*h:=by
    intro x hx
    have H:framePoint b x∈F:=by rw [←hUE];exact Finset.mem_image_of_mem _ hx
    obtain ⟨z,hz⟩:=hTube _ H
    refine ⟨z,?_⟩
    unfold projectionRadius at hz
    push_cast at hz ⊢
    linarith
  obtain ⟨Q,hQ,hQn,hQC,hPlane⟩:=tube_to_exact_plane hd b hh U hUn W (hW.trans_lt hr) c (8*d+2) hUT
  have hPCard:P'.card=P.card:=Finset.card_image_of_injective _ (framePoint_injective b)
  rw [hPCard,←hUC] at hFC
  refine ⟨Q,hQ.trans hU,hQn,?_,hPlane⟩
  unfold packPlaneLoss
  exact (hFC.trans (Nat.mul_le_mul hPack.le hQC)).trans_eq (by ring)

lemma planeHit_singleton {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(x:Param d):planeHitChildren b h {x}:=by
  obtain ⟨e,he,_⟩:=unit_normal_of_proper hd (⊥:Submodule ℝ E) (by simpa using hd0)
  refine ⟨e,he,inner ℝ e (framePoint b x),?_⟩
  intro y hy
  have H:y=x:=Finset.mem_singleton.mp hy
  subst y
  exact ⟨x,fun i=>⟨le_rfl,by linarith⟩,rfl⟩

def packPrunedBranch (d:ℕ)(A:Finset ℕ)(m R:ℕ→ℕ):ℕ→ℕ:=
  fun i=>if i∈A then 1 else ⌈(R i:ℝ)/(packPlaneLoss d (m i):ℝ)⌉₊

/-- Prune a packing-label uniform B tree. At scales in A
collapse to one actual child; when r<d retain actual
hyperplane-intersecting children. All costs are explicit:
sum of projection labels, one dimension constant per level,
and at most d*L log2 for each collapsed level. -/
theorem actual_pack_plane_prune {d L n:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (r m R:ℕ→ℕ)(hP:packTreeData b L n P r m R)(A:Finset ℕ)(hA:A⊆Finset.range n):
    ∃Q⊆P,Q.Nonempty∧
      Real.log P.card-Real.log Q.card≤
        Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+
        (n:ℝ)*(Real.log 2+Real.log (planeShiftConstant d (8*d+2)))+
        (A.card:ℝ)*(d:ℝ)*blockLog L∧
      ∀i<n,(i∈A∨r i<d)→∀u∈cubeParent L i Q,
        planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) Q) u):=by
  let R':=packPrunedBranch d A m R
  let Good:=fun (i:ℕ) (u:Param d) (F:Finset (Param d))=>(i∈A∨r i<d)→planeHitChildren b (baseScale L (i+1)) F
  have hR:∀i<n,0<R' i∧R' i≤R i:=by
    intro i hi
    have hRR:0<R i:=(hP.1.2 i hi).1
    by_cases hAi:i∈A
    · simp [R',packPrunedBranch,hAi]
      exact Nat.succ_le_of_lt hRR
    · simp only [R',packPrunedBranch,if_neg hAi]
      have hK:0<(packPlaneLoss d (m i):ℝ):=by exact_mod_cast packPlaneLoss_pos d (m i)
      have hk:1≤(packPlaneLoss d (m i):ℝ):=by exact_mod_cast Nat.succ_le_of_lt (packPlaneLoss_pos d (m i))
      have hRpos:0<(R i:ℝ):=by exact_mod_cast hRR
      exact ⟨Nat.ceil_pos.mpr (div_pos hRpos hK),Nat.ceil_le.mpr (div_le_self hRpos.le hk)⟩
  have hChoose:∀i<n,∀u∈cubeParent L i P,∃F⊆cubeChildren L i (cubeParent L (i+1) P) u,
      R' i≤F.card∧Good i u F:=by
    intro i hi u hu
    let S:=cubeChildren L i (cubeParent L (i+1) P) u
    have hSCard:S.card=R i:=(hP.1.2 i hi).2.2 u hu
    have hSn:S.Nonempty:=Finset.card_pos.mp (hSCard.symm ▸ (hP.1.2 i hi).1)
    by_cases hAi:i∈A
    · obtain ⟨x,hx⟩:=hSn
      refine ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp [R',packPrunedBranch,hAi],?_⟩
      intro _
      exact planeHit_singleton hd hd0 b (baseScale_pos L (i+1)) x
    · by_cases hr:r i<d
      · have hPack:=((hP.2 i hi).2 u hu).2
        obtain ⟨F,hF,hFn,hC,hPlane⟩:=pack_label_exact_plane hd b (baseScale_pos L (i+1)) S hSn (r i) (m i) hr hPack
        refine ⟨F,hF,?_,fun _=>hPlane⟩
        simp only [R',packPrunedBranch,if_neg hAi]
        apply Nat.ceil_le.mpr
        apply (div_le_iff₀ (by exact_mod_cast packPlaneLoss_pos d (m i))).mpr
        rw [←hSCard]
        exact_mod_cast (by simpa [mul_comm] using hC : S.card≤F.card*packPlaneLoss d (m i))
      · exact ⟨S,Finset.Subset.refl _,hSCard.symm ▸ (hR i hi).2,fun H=>(H.elim hAi hr).elim⟩
  obtain ⟨Q,hQ,hQD,hGood⟩:=uniform_branch_prune hPg hP.1 Good
    (fun i u U V hUV hG H=>planeHitChildren_mono b _ hUV (hG H)) hR hChoose
  have hQn:=cubeUniform_nonempty hQD.1
  have hQg:=gridPoint_subset hPg hQ
  have hQHalf:∀x∈Q,∀i,0≤x i∧x i<1:=fun x hx=>hHalf x (hQ hx)
  refine ⟨Q,hQ,hQn,?_,fun i hi hBad u hu=>hGood i hi u hu hBad⟩
  have hLogP:=branchData_log_card hPg hHalf hP.1
  have hLogQ:=branchData_log_card hQg hQHalf hQD
  have hCost:∀i<n,Real.log (R i)-Real.log (R' i)≤
      (if i∈A then (d:ℝ)*blockLog L else 0)+
      ((m i:ℝ)+1)*Real.log 2+Real.log (planeShiftConstant d (8*d+2)):=by
    intro i hi
    have hRpos:0<(R i:ℝ):=by exact_mod_cast (hP.1.2 i hi).1
    have hR'pos:0<(R' i:ℝ):=by exact_mod_cast (hR i hi).1
    have hC:0<(planeShiftConstant d (8*d+2):ℝ):=by unfold planeShiftConstant;positivity
    have hC1:1≤(planeShiftConstant d (8*d+2):ℝ):=by exact_mod_cast Nat.succ_le_of_lt (show 0<planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity)
    have hClog:=Real.log_nonneg hC1
    have hExtra:0≤((m i:ℝ)+1)*Real.log 2:=by positivity
    by_cases hAi:i∈A
    · simp only [if_pos hAi,R',packPrunedBranch,Nat.cast_one,Real.log_one,sub_zero]
      have H:=Real.log_le_log hRpos (by exact_mod_cast (hP.1.2 i hi).2.1 : (R i:ℝ)≤(((2^L)^d:ℕ):ℝ))
      have he:Real.log (((2^L)^d:ℕ):ℝ)=(d:ℝ)*blockLog L:=by rw [Nat.cast_pow,Real.log_pow];rfl
      rw [he] at H
      linarith
    · have hKpos:0<(packPlaneLoss d (m i):ℝ):=by exact_mod_cast packPlaneLoss_pos d (m i)
      have H:(R i:ℝ)/(packPlaneLoss d (m i):ℝ)≤R' i:=by
        unfold R' packPrunedBranch
        rw [if_neg hAi]
        exact Nat.le_ceil _
      have HH:=Real.log_le_log (div_pos hRpos hKpos) H
      rw [Real.log_div hRpos.ne' hKpos.ne'] at HH
      have he:Real.log (packPlaneLoss d (m i))=((m i:ℝ)+1)*Real.log 2+Real.log (planeShiftConstant d (8*d+2)):=by
        unfold packPlaneLoss
        rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) hC.ne',Real.log_pow,Nat.cast_add,Nat.cast_one]
        norm_num
      rw [he] at HH
      rw [if_neg hAi]
      linarith
  have Hsum:=Finset.sum_le_sum (fun i hi=>hCost i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,←hLogP,←hLogQ,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_range] at Hsum
  have hI:(∑i∈Finset.range n,if i∈A then (d:ℝ)*blockLog L else 0)=(A.card:ℝ)*(d:ℝ)*blockLog L:=by
    rw [←Finset.sum_filter,show (Finset.range n).filter (fun i=>i∈A)=A from by ext i;simp only [Finset.mem_filter];exact ⟨And.right,fun hi=>⟨hA hi,hi⟩⟩,
      Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hI] at Hsum
  linarith

end
end R339.CSWZ

end
