module

public import Gilbert.JointLowerReceiver

/-! ## Gilbert.CrossPolytope -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open EqualLadder Signs
set_option maxHeartbeats 1800000

/-- One dimensional endpoint criterion in the paper's cross-polytope
corollary, with q=d−1. -/
def crossEndpoint (q:ℕ) (p:ℝ):Prop :=
    (q:ℝ)^(2*p-1)-1 ≥ ((q:ℝ)-1)*(2*(q:ℝ))^(2*(p-1))

lemma endpoint_square {q:ℕ}{p:ℝ}(hq:1≤q):
    ((2*(q:ℝ))^(p-1))^2=(2*(q:ℝ))^(2*(p-1)) := by
  rw [←Real.rpow_mul_natCast (by positivity)]
  push_cast;ring_nf

lemma endpoint_budget {q:ℕ}{p s:ℝ}(hq:2≤q)(hp:1/2<p)(hp':p<1)
    (hs:1≤ s)(hsq:s≤(q:ℝ))(H:crossEndpoint q p):
    (1-((2*(q:ℝ))^(p-1))^2)*s ≤ fbudget (2*(q:ℝ)) p s := by
  let Q:ℝ:=q
  have Q2:2≤Q:=by dsimp only [Q];exact_mod_cast hq
  let b:=((2*Q)^(p-1))^2
  have Hb: (Q:ℝ)^(2*p-1)-1 ≥ (Q-1)*b:=by unfold crossEndpoint at H;dsimp[b,Q];rwa [endpoint_square (by omega:1≤q)]
  let w:ℝ:=(s-1)/(Q-1)
  have w0:0≤w:=div_nonneg (by linarith) (by linarith)
  have w1:w≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have wQ:w*(Q-1)=s-1:=div_mul_cancel₀ _ (by linarith)
  have hw:1-w+w*Q=s:=by linarith
  have C:ConcaveOn ℝ (Set.Ici 0) (fun x:ℝ=>x^(2*p-1)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have ch:=C.2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
      (show Q∈Set.Ici 0 by change 0≤Q;linarith) (show 0≤1-w by linarith) w0 (show 1-w+w=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at ch
  rw [hw] at ch
  have E:=mul_le_mul_of_nonneg_left Hb w0
  have T:1+(s-1)*b≤ s^(2*p-1):=by
    nlinarith only [ch,E,show w*(Q-1)*b=(s-1)*b by rw [wQ]]
  have E2:=mul_le_mul_of_nonneg_right T (show 0≤ s by linarith)
  have P:s^(2*p-1)*s=s^(2*p):=by rw [←Real.rpow_add_one (by linarith:s≠0)];congr 1;ring
  rw [P] at E2
  change (1-b)*s≤ s^(2*p)-s^2*b
  nlinarith

lemma orthonormal_word_sq {q:ℕ}(E:Fin q→Space q)(o:Orthonormal ℝ E)(w:Word q):
    ‖∑ i,wordCoeff w i • E i‖^2=(w.1.card:ℝ) := by
  rw [←real_inner_self_eq_norm_sq, o.inner_sum]
  simp only [RCLike.conj_to_real]
  have Q (i:Fin q):wordCoeff w i*wordCoeff w i=(if i∈w.1 then 1 else 0):=by
    by_cases h:i∈w.1
    · simp only [wordCoeff,dif_pos h,if_pos h];cases w.2 ⟨i,h⟩ <;> norm_num [bit]
    · simp [wordCoeff,h]
  simp [Q]

theorem crosspolytope_signed_test_iff {q:ℕ}(hq:2≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (∀ w:Word q,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
        (w.1.card:ℝ)*lambda (2*(q:ℝ)) p w.1.card) ↔ crossEndpoint q p := by
  let N:=2*(q:ℝ)
  let b:=N^(p-1)
  have Q2: (2:ℝ)≤q:=by exact_mod_cast hq
  have N1:1<N:=by dsimp[N];linarith
  have b0:0<b:=Real.rpow_pos_of_pos (by linarith) _
  have b1:b<1:=Real.rpow_lt_one_of_one_lt_of_neg N1 (by linarith)
  have B:0<1-b^2:=by nlinarith [mul_pos (sub_pos.mpr b1) (show 0<1+b by linarith)]
  constructor
  · intro H
    let w:Word q:=⟨Finset.univ,fun _=>true⟩
    have wn:w.1.Nonempty:=Finset.card_pos.mp (by simp [w];omega)
    have F:=H w wn
    rw [orthonormal_word_sq E o] at F
    change (Finset.univ.card:ℝ)≤_ at F
    simp only [w,Finset.card_univ,Fintype.card_fin] at F
    change (q:ℝ)≤(q:ℝ)*lambda N p q at F
    have C:=mul_le_mul_of_nonneg_left F B.le
    rw [show b=N^(p-1) from rfl,lambda_identity N1 hp' (by linarith)] at C
    unfold fbudget at C
    have P:(q:ℝ)^(2*p)=(q:ℝ)^(2*p-1)*(q:ℝ) :=by
      rw [←Real.rpow_add_one (by positivity:(q:ℝ)≠0)];congr 1;ring
    rw [P] at C
    have K:(q:ℝ)*(1+((q:ℝ)-1)*b^2)≤(q:ℝ)*(q:ℝ)^(2*p-1):=by
      rw [←show b=N^(p-1) from rfl] at C;nlinarith
    have K' := le_of_mul_le_mul_left K (show 0<(q:ℝ) by linarith)
    unfold crossEndpoint
    rw [←endpoint_square (by omega:1≤q)]
    change (q:ℝ)^(2*p-1)-1≥((q:ℝ)-1)*b^2
    linarith
  · intro H w hw
    rw [orthonormal_word_sq E o]
    have hs:(1:ℝ)≤w.1.card:=by exact_mod_cast (Finset.one_le_card.mpr hw)
    have ht:(w.1.card:ℝ)≤q:=by exact_mod_cast (by simpa using Finset.card_le_univ w.1)
    have K:=endpoint_budget hq hp hp' hs ht H
    change (1-b^2)*(w.1.card:ℝ)≤fbudget N p w.1.card at K
    rw [←lambda_identity N1 hp' (by linarith:0<(w.1.card:ℝ))] at K
    exact le_of_mul_le_mul_left K B

theorem crosspolytope_optimal_star {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1)(H:crossEndpoint q p):
    2*q∈equalMassCounts (q+1) p := by
  have unit:∀ i,‖E i‖=1:=o.norm_eq_one
  apply realized_lambda (by omega) E unit hp hp' (μ:=0) le_rfl zero_lt_one
  · intro i j ne;rw [o.2 ne,abs_zero]
  · exact (crosspolytope_signed_test_iff (by omega) E o hp hp').2 H

end GS.JointLower

end
end

/-! ## Gilbert.CrossCanonical -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
set_option maxHeartbeats 1800000

/-- Actual star with one incoming edge (index zero) and equal-mass outgoing
edges (successor indices). Defined independently of its optimality. -/
def equalCentralNetwork {d k:ℕ} (hk:0<k) (e:Fin k→Space d) (u:Space d)
    (unit:∀ i,‖e i‖=1)(inj:Function.Injective e)(hu:‖u‖=1)(sep:∀ i,e i≠-u):Network d :=
  let F:=sourceStar e (fun _=>1) (fun _=>by norm_num) unit inj
  F.append (-u) 0 k (by
    intro E;have h:=norm_neg u;rw [E,norm_zero,hu] at h;norm_num at h)
    (Nat.cast_pos.mpr hk)
    (by
      intro i h
      rcases h with h|h
      · have hh:=norm_neg u;rw [←h.1,show F.tail i=0 from rfl,norm_zero,hu] at hh;norm_num at hh
      · exact sep i h.2)

theorem equalCentralNetwork_optimal_iff {d k:ℕ} (hk:0<k) (e:Fin k→Space d)(u:Space d)
    (unit:∀ i,‖e i‖=1)(inj:Function.Injective e)(hu:‖u‖=1)(sep:∀ i,e i≠-u)
    {p:ℝ}(hp:0<p)(hp':p<1)
    (bal:∑ i,e i=(k:ℝ)^p • u):
    (equalCentralNetwork hk e u unit inj hu sep).IsOptimal p ↔
      ∀ I:Finset (Fin k),‖∑ i∈I,e i‖≤(I.card:ℝ)^p := by
  let G:=equalCentralNetwork hk e u unit inj hu sep
  let F:=sourceStar e (fun _=>1) (fun _=>by norm_num) unit inj
  have tail (i:Fin k):G.tail i.succ=0:=rfl
  have head (i:Fin k):G.head i.succ=e i:=rfl
  have mass (i:Fin k):G.mass i.succ=1:=rfl
  have nz (i:Fin k):e i≠0:=by
    intro eq;have H:=unit i;rw [eq,norm_zero] at H;norm_num at H
  constructor
  · intro opt I
    let lift:Fin k↪Fin G.n:=⟨Fin.succ,Fin.succ_injective _⟩
    have D:=G.split_weighted p opt 0 (I.map lift)
    rw [Finset.sum_map,Finset.sum_map] at D
    have w (i:Fin k):G.mass (lift i)^p • G.outward 0 (lift i)=e i:=by
      change G.mass i.succ^p • G.outward 0 i.succ=e i
      simp [Network.outward,tail,head,mass,unit,Real.one_rpow]
    have m (i:Fin k):G.signedIn 0 (lift i)= -1:=by
      change G.signedIn 0 i.succ= -1
      simp [Network.signedIn,tail,head,mass,nz]
    simp only [Function.Embedding.coeFn_mk,w,m,Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one,abs_neg] at D
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) I.card)] using D
  · intro test
    obtain ⟨H,j,op,bd,_,_,_,cost,_,_,_⟩:=centralStar_optimal e (fun _=>1) u
      (fun _=>by norm_num) unit inj hu sep hk hp hp' (by simpa using bal) (by simpa using test)
    have eqBd:G.boundary=Network.sinkBoundary (-u) e (fun _=>1):=by
      dsimp only [G,equalCentralNetwork]
      rw [Network.append_boundary,sourceStar_boundary]
      simpa using sink_move_boundary e (fun _=>1) (-u)
    have eqCost:G.cost p=(k:ℝ)+(k:ℝ)^p:=by
      dsimp only [G,equalCentralNetwork]
      rw [Network.append_cost,sourceStar_cost]
      simp [hu]
    have eqCostH:H.cost p=(k:ℝ)+(k:ℝ)^p:=by simpa using cost
    intro N b
    rw [eqCost,←eqCostH]
    exact op N (b.trans (eqBd.trans bd.symm))
end GS

end
end

/-! ## Gilbert.CrossCuts -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1800000
lemma anti_cut_of_lambda {q:ℕ}(hq:0<q)(E:Fin q→Space q)
    {p:ℝ}(hp:1/2<p)(hp':p<1)
    (test:∀ w:Word q,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
      (w.1.card:ℝ)*lambda (2*(q:ℝ)) p w.1.card):
    ∀ I:Finset (Fin q×Bool),let t:=(I.card:ℝ);let b:=(2*(q:ℝ))^(p-1);
      (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget (2*(q:ℝ)) p t := by
  have card : Fintype.card (Fin q×Bool)=2*q := by simp [mul_comm]
  intro I
  let n := 2*(q:ℝ)
  let t := (I.card:ℝ)
  let s := ((mask I).1.card:ℝ)
  let b := n^(p-1)
  have eq : (Fintype.card (Fin q×Bool):ℝ)=n := by rw [card];push_cast; rfl
  dsimp only
  change (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget n p t
  have hk1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn:1<n := by dsimp[n];linarith
  have ht:0 ≤ t := Nat.cast_nonneg _
  have htN:t ≤ n := by rw [←eq];dsimp[t];exact_mod_cast Finset.card_le_univ I
  have hm := mask_card I
  have tc : (Iᶜ.card:ℝ)=n-t := by rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ I),eq]
  have hs1 : s ≤ t := by dsimp[s,t];exact_mod_cast (le_trans hm (min_le_left _ _))
  have hs2 : s ≤ n-t := by rw [←tc];dsimp[s];exact_mod_cast (le_trans hm (min_le_right _ _))
  have hb0:0<b := Real.rpow_pos_of_pos (by linarith) _
  have hb1:b<1 := Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have hb:0 ≤ 1-b^2 := by nlinarith
  rw [mask_sum]
  by_cases h:(mask I).1.Nonempty
  · have hs:0<s := by dsimp[s];exact_mod_cast Finset.card_pos.mpr h
    have H := mul_le_mul_of_nonneg_left (test (mask I) h) hb
    change (1-b^2)*‖∑ i,wordCoeff (mask I) i • E i‖^2 ≤ (1-b^2)*(s*lambda n p s) at H
    rw [show b=n^(p-1) by rfl,lambda_identity hn hp' hs] at H
    exact H.trans (budget_mono hp hp' hs hs1 (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have H : ∑ i,wordCoeff (mask I) i • E i=0 := by apply Finset.sum_eq_zero;intro i _;simp [wordCoeff,h]
    rw [H,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,normalized_budget (by linarith : 0<n) ht]
    apply mul_nonneg (Real.rpow_nonneg (show 0≤n by linarith) _)
    have htn : t/n ≤ 1 := (div_le_one (by linarith)).mpr htN
    by_cases htz:t=0
    · simp [htz,Real.zero_rpow (by linarith:2*p≠0)]
    · have htp:0<t := lt_of_le_of_ne ht (Ne.symm htz)
      have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos htp (show 0<n by linarith)) htn (show 2*p ≤ 2 by linarith)
      rw [Real.rpow_two] at hh; exact sub_nonneg.mpr hh
end GS.JointLower

end
end

/-! ## Gilbert.CrossFinal -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open EqualLadder Signs
set_option maxHeartbeats 2000000

def crossN (q:ℕ):ℕ := Fintype.card (Fin q×Bool)
@[simp] theorem crossN_eq (q:ℕ):crossN q=2*q:=by simp [crossN,mul_comm]

def crossAxial (q:ℕ):Space (q+1):=cat 1 0
def crossDirs {q:ℕ}(E:Fin q→Space q)(p:ℝ):Fin q×Bool→Space (q+1) :=
  fun i=>latitude ((2*(q:ℝ))^(p-1)) (anti E i)

lemma crossAxial_unit (q:ℕ):‖crossAxial q‖=1:=by
  have H:=cat_norm 1 (0:Space q)
  simp only [norm_zero,zero_pow (by decide:(2:ℕ)≠0),one_pow,add_zero] at H
  change ‖cat 1 (0:Space q)‖=1
  nlinarith [norm_nonneg (cat 1 (0:Space q))]

lemma cross_latitude_range {q:ℕ}(hq:3≤q){p:ℝ}(hp:p<1):
    0<(2*(q:ℝ))^(p-1) ∧ (2*(q:ℝ))^(p-1)<1:=by
  have Q:(3:ℝ)≤q:=by exact_mod_cast hq
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)⟩

lemma crossDirs_unit {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E){p:ℝ}(hp:p<1)(i:Fin q×Bool):
    ‖crossDirs E p i‖=1:=by
  obtain ⟨l,r⟩:=cross_latitude_range hq hp
  exact latitude_norm (by nlinarith) (anti_norm E o.norm_eq_one i)

lemma crossDirs_injective {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E){p:ℝ}(hp:p<1):
    Function.Injective (crossDirs E p):=by
  have inj:Function.Injective (anti E):=anti_injective E o.norm_eq_one (μ:=0) le_rfl zero_lt_one
    (by intro i j ne;rw [o.2 ne,abs_zero])
  obtain ⟨l,r⟩:=cross_latitude_range hq hp
  have h:0<1-((2*(q:ℝ))^(p-1))^2:=by nlinarith [mul_pos (sub_pos.mpr r) (show 0<1+(2*(q:ℝ))^(p-1) by linarith)]
  intro i j eq
  exact inj (smul_right_injective _ (Real.sqrt_pos.mpr h).ne' (cat_injective_right _ eq))

lemma crossDirs_sep {q:ℕ}(hq:3≤q)(E:Fin q→Space q){p:ℝ}(hp:p<1)(i:Fin q×Bool):
    crossDirs E p i≠-crossAxial q:=by
  intro eq;have h:=congrArg (fun x:Space (q+1)=>x 0) eq
  change (2*(q:ℝ))^(p-1)= -1 at h
  linarith [(cross_latitude_range hq hp).1]

lemma crossDirs_balance {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(p:ℝ):
    ∑ i,crossDirs E p i=(crossN q:ℝ)^p • crossAxial q:=by
  have Q:(3:ℝ)≤q:=by exact_mod_cast hq
  have np:0<2*(q:ℝ):=by linarith
  change (∑ i,latitude ((2*(q:ℝ))^(p-1)) (anti E i))=_
  rw [latitude_sum,anti_sum_all,smul_zero,Finset.card_univ,show Fintype.card (Fin q×Bool)=crossN q by rfl,crossN_eq]
  rw [crossAxial,cat_smul,mul_one,smul_zero]
  push_cast
  apply congrArg (fun r:ℝ=>cat r (0:Space q))
  have H:=Real.rpow_add np (1:ℝ) (p-1)
  rw [show 1+(p-1)=p by ring,Real.rpow_one] at H
  exact H.symm

lemma crossCuts_iff_endpoint {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (∀ I:Finset (Fin q×Bool),‖∑ i∈I,crossDirs E p i‖≤(I.card:ℝ)^p)↔crossEndpoint q p:=by
  let N:=2*(q:ℝ);let b:=N^(p-1)
  have Q: (3:ℝ)≤q:=by exact_mod_cast hq
  have N1:1<N:=by dsimp[N];linarith
  obtain ⟨l,r⟩:=cross_latitude_range hq hp'
  change 0<b at l
  change b<1 at r
  have B:0≤1-b^2:=by nlinarith
  have equivalence (I:Finset (Fin q×Bool)):
      ‖∑ i∈I,crossDirs E p i‖≤(I.card:ℝ)^p ↔
      (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget N p I.card:=by
    have h:=latitude_budget (anti E) B I
    change ‖∑ i∈I,crossDirs E p i‖^2=((I.card:ℝ)*b)^2+(1-b^2)*‖∑ i∈I,anti E i‖^2 at h
    have Y:0≤(I.card:ℝ)^p:=Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [←sq_le_sq₀ (norm_nonneg _) Y, h,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast; rw [show p*2=2*p by ring]
    unfold fbudget
    change _ ↔ (1-b^2)*‖∑ i∈I,anti E i‖^2≤(I.card:ℝ)^(2*p)-(I.card:ℝ)^2*b^2
    ring_nf
    constructor <;> intro H <;> linarith
  constructor
  · intro H
    let en:Fin q↪(Fin q×Bool):=⟨fun i=>(i,true),fun i j h=>congrArg Prod.fst h⟩
    let I:=Finset.univ.map en
    have hI:I.card=q:=by simp [I]
    have T:‖∑ i∈I,anti E i‖^2=q:=by
      unfold I
      rw [Finset.sum_map]
      have H0:∑ i:Fin q,anti E (en i)=∑ i:Fin q, (1:ℝ) • E i:=by
        apply Finset.sum_congr rfl;intro i _;change anti E (i,true) = (1:ℝ) • E i; simp [anti,bit]
      rw [H0,←real_inner_self_eq_norm_sq,o.inner_sum]
      simp
    have h:=(equivalence I).1 (H I)
    rw [hI,T,fbudget] at h
    have P:(q:ℝ)^(2*p)=(q:ℝ)^(2*p-1)*(q:ℝ):=by
      rw [←Real.rpow_add_one (by positivity:(q:ℝ)≠0)];congr 1;ring
    rw [P] at h
    have K:(q:ℝ)*(1+((q:ℝ)-1)*b^2)≤(q:ℝ)*(q:ℝ)^(2*p-1):=by
      change (1-b^2)*(q:ℝ)≤(q:ℝ)^(2*p-1)*(q:ℝ)-(q:ℝ)^2*b^2 at h
      nlinarith
    have K' := le_of_mul_le_mul_left K (show 0<(q:ℝ) by linarith)
    unfold crossEndpoint
    rw [←endpoint_square (by omega:1≤q)]
    change (q:ℝ)^(2*p-1)-1≥((q:ℝ)-1)*b^2
    linarith
  · intro H I
    exact (equivalence I).2 (anti_cut_of_lambda (by omega) E hp hp'
      ((crosspolytope_signed_test_iff (by omega) E o hp hp').2 H) I)


def crossEnumeration (q:ℕ):Fin (crossN q)≃Fin q×Bool := (Fintype.equivFin _).symm

/-- The actual cross-polytope star: free center at zero, source at negative
axial unit vector, with the prescribed latitude embedding of every basis
vector and its negative as separate unit-length, unit-mass sinks. -/
def crossNetwork {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):Network (q+1) :=
  equalCentralNetwork (by rw [crossN_eq];omega)
    (crossDirs E p ∘ crossEnumeration q) (crossAxial q)
    (fun i=>crossDirs_unit hq E o hp _) ((crossDirs_injective hq E o hp).comp (crossEnumeration q).injective)
    (crossAxial_unit q) (fun i=>crossDirs_sep hq E hp _)

/-- Original Corollary 4.1, in the paper's variable q=d−1. The equivalence is
global optimality of the actual star, not merely positivity of a scalar
or existence of some star with the same number of sinks. -/
theorem crossNetwork_optimal_iff {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (crossNetwork hq E o hp').IsOptimal p ↔
      (q:ℝ)^(2*p-1)-1 ≥ ((q:ℝ)-1)*(2*(q:ℝ))^(-2*(1-p)):=by
  have bal:∑ i,(crossDirs E p ∘ crossEnumeration q) i=(crossN q:ℝ)^p • crossAxial q:=by
    simp only [Function.comp_apply,(crossEnumeration q).sum_comp];exact crossDirs_balance hq E p
  have eq := equalCentralNetwork_optimal_iff (by rw [crossN_eq];omega : 0<crossN q)
    (crossDirs E p ∘ crossEnumeration q) (crossAxial q)
    (fun i=>crossDirs_unit hq E o hp' _) ((crossDirs_injective hq E o hp').comp (crossEnumeration q).injective)
    (crossAxial_unit q) (fun i=>crossDirs_sep hq E hp' _) (by linarith) hp' bal
  change (crossNetwork hq E o hp').IsOptimal p ↔ _
  rw [show -2*(1-p)=2*(p-1) by ring]
  change (crossNetwork hq E o hp').IsOptimal p ↔ crossEndpoint q p
  apply eq.trans
  rw [←crossCuts_iff_endpoint hq E o hp hp']
  constructor
  · intro H I
    have K:=H (I.map (crossEnumeration q).symm.toEmbedding)
    rw [Finset.sum_map,Finset.card_map] at K
    simpa [Function.comp_apply] using K
  · intro H I
    have K:=H (I.map (crossEnumeration q).toEmbedding)
    simpa [Finset.sum_map,Function.comp_apply] using K

theorem crossNetwork_degree {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):
    (crossNetwork hq E o hp).degree 0=2*(q+1)-1 := by
  let G:=crossNetwork hq E o hp
  have n:G.n=crossN q+1:=rfl
  have inc (j:Fin G.n):G.tail j=0 ∨ G.head j=0 :=
    Fin.cases (Or.inr rfl) (fun i=>Or.inl rfl) j
  unfold Network.degree
  change (Finset.univ.filter (fun j:Fin G.n => G.tail j=0 ∨ G.head j=0)).card=_
  rw [Finset.filter_true_of_mem (fun i _=>inc i),Finset.card_univ,Fintype.card_fin,n,crossN_eq]
  omega


theorem crossNetwork_is_star {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):
    (crossNetwork hq E o hp).IsSingleSourceStar (-crossAxial q) 0 := by
  let G := crossNetwork hq E o hp
  let e := crossDirs E p ∘ crossEnumeration q
  let u:=crossAxial q
  have unit (i:Fin (crossN q)):‖e i‖=1:=crossDirs_unit hq E o hp _
  have e₀ (i:Fin (crossN q)):e i≠0:=by intro eq;have U:=unit i;rw [eq,norm_zero] at U;norm_num at U
  have sep (i:Fin (crossN q)):e i≠-u:=crossDirs_sep hq E hp _
  have up:-u≠0:=by intro H;have n:=norm_neg u;rw [H,norm_zero,crossAxial_unit] at n;norm_num at n
  have n:G.n=crossN q+1:=rfl
  have k:0<crossN q:=by rw [crossN_eq];omega
  have bound:G.boundary=Network.sinkBoundary (-u) e (fun _=>1):=by
    dsimp only [G,crossNetwork,equalCentralNetwork]
    rw [Network.append_boundary,sourceStar_boundary]
    simpa using sink_move_boundary e (fun _=>1) (-u)
  have source:G.IsOnlySource (-u):=by
    constructor
    · rw [bound,sinkBoundary_eval]
      have mass:(0:ℝ)<crossN q:=Nat.cast_pos.mpr k
      simpa [sep] using mass
    · intro x hx;rw [bound,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _=>by split_ifs <;> norm_num
  have branch:G.IsBranch 0:=by
    refine ⟨?_,by rw [show G.degree 0=2*(q+1)-1 from crossNetwork_degree hq E o hp];omega⟩
    rw [bound,sinkBoundary_eval]
    simp [e₀,up]
  refine ⟨source,branch,up,⟨(0:Fin (crossN q+1)),rfl,rfl⟩,?_⟩
  intro j
  exact Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun i=>Or.inr ⟨rfl,sep i⟩) j

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end GS.JointLower

end
end
