module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! ## Directional.BorsukChain -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2100000
abbrev F₂:=ZMod 2
abbrev Chain (A:Type*):=Finset A→₀F₂
variable {A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]

def simplex (s:Finset A):Chain A:=Finsupp.single s 1
def extendChain (F:Finset A→Chain B):Chain A→ₗ[F₂]Chain B:=Finsupp.linearCombination F₂ F
@[simp] lemma extendChain_simplex (F:Finset A→Chain B)(s:Finset A):
    extendChain F (simplex s)=F s:=by simp [extendChain,simplex]
lemma chainMap_ext {F G:Chain A→ₗ[F₂]Chain B}(h:∀ s,F (simplex s)=G (simplex s)):F=G:=by
  apply Finsupp.lhom_ext
  intro s a
  rw [←Finsupp.smul_single_one s a,show Finsupp.single s (1:F₂)=simplex s from rfl, map_smul,map_smul,h]

def boundary : Chain A→ₗ[F₂]Chain A:=
  extendChain (fun s=>∑ a∈s,simplex (s.erase a))
@[simp] lemma boundary_simplex (s:Finset A):boundary (simplex s)=∑ a∈s,simplex (s.erase a):=extendChain_simplex _ _
@[simp] lemma boundary_empty:boundary (simplex (∅:Finset A))=0:=by simp

def cone (a:A):Chain A→ₗ[F₂]Chain A:=extendChain (fun s=>if a∈s then 0 else simplex (insert a s))
@[simp] lemma cone_simplex (a:A)(s:Finset A):
    cone a (simplex s)=if a∈s then 0 else simplex (insert a s):=extendChain_simplex _ _

/-- Augmented simplicial cone homotopy over characteristic two. -/
theorem boundary_cone_simplex (a:A)(s:Finset A):
    boundary (cone a (simplex s))+cone a (boundary (simplex s))=simplex s:=by
  classical
  by_cases ha:a∈s
  · rw [cone_simplex,if_pos ha,map_zero,zero_add,boundary_simplex,map_sum]
    rw [Finset.sum_eq_single a]
    · rw [cone_simplex,if_neg (notMem_erase _ _),insert_erase ha]
    · intro b hb hba
      rw [cone_simplex,if_pos (mem_erase.mpr ⟨Ne.symm hba,ha⟩)]
    · intro h;exact False.elim (h ha)
  · rw [cone_simplex,if_neg ha,boundary_simplex,Finset.sum_insert ha,Finset.erase_insert ha,
      boundary_simplex,map_sum]
    have he:∀ b∈s,simplex ((insert a s).erase b)=cone a (simplex (s.erase b)):=by
      intro b hb
      have hab:a≠b:=fun he=>ha (he.symm ▸ hb)
      rw [cone_simplex,if_neg (fun h=>ha (Finset.mem_of_mem_erase h)),Finset.erase_insert_of_ne hab]
    rw [Finset.sum_congr rfl he]
    rw [add_assoc,ZModModule.add_self,add_zero]

theorem boundary_cone (a:A)(c:Chain A):
    boundary (cone a c)+cone a (boundary c)=c:=by
  have h:(boundary.comp (cone a)+(cone a).comp boundary:Chain A→ₗ[F₂]Chain A)=LinearMap.id:=
    chainMap_ext (fun s=>boundary_cone_simplex a s)
  exact LinearMap.congr_fun h c

theorem boundary_sq_simplex (s:Finset A):boundary (boundary (simplex s))=0:=by
  classical
  induction s using Finset.induction_on with
  |empty=>simp
  |insert a s ha ih=>
    have hS:cone a (simplex s)=simplex (insert a s):=by rw [cone_simplex,if_neg ha]
    have H:=boundary_cone a (simplex s)
    have H2:=boundary_cone a (boundary (simplex s))
    rw [ih,map_zero,add_zero] at H2
    have H3:=congrArg (fun x:Chain A=>boundary x) H
    simp only [map_add,H2] at H3
    have H4:boundary (boundary (cone a (simplex s)))=0:=by
      exact add_right_cancel (H3.trans (zero_add _).symm)
    rwa [hS] at H4
theorem boundary_sq (c:Chain A):boundary (boundary c)=0:=by
  have h:(boundary.comp boundary:Chain A→ₗ[F₂]Chain A)=0:=chainMap_ext (fun s=>boundary_sq_simplex s)
  exact LinearMap.congr_fun h c

/-- Equivalences relabel all vertices of an augmented simplex. -/
def relabel (e:A≃B):Chain A→ₗ[F₂]Chain B:=extendChain (fun s=>simplex (s.map e.toEmbedding))
@[simp] lemma relabel_simplex (e:A≃B)(s:Finset A):
    relabel e (simplex s)=simplex (s.map e.toEmbedding):=extendChain_simplex _ _
lemma relabel_boundary (e:A≃B)(c:Chain A):relabel e (boundary c)=boundary (relabel e c):=by
  have h:(relabel e).comp boundary=boundary.comp (relabel e):=by
    apply chainMap_ext
    intro s
    simp only [LinearMap.comp_apply,boundary_simplex,map_sum,relabel_simplex]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    simp
  exact LinearMap.congr_fun h c

lemma relabel_cone (e:A≃B)(a:A)(c:Chain A):
    relabel e (cone a c)=cone (e a) (relabel e c):=by
  have h:(relabel e).comp (cone a)=(cone (e a)).comp (relabel e):=by
    apply chainMap_ext
    intro s
    simp only [LinearMap.comp_apply,cone_simplex,relabel_simplex]
    by_cases ha:a∈s
    · simp [ha]
    · simp [ha]
  exact LinearMap.congr_fun h c

lemma relabel_id (c:Chain A):relabel (Equiv.refl A) c=c:=by
  have he:relabel (Equiv.refl A)=LinearMap.id:=
    chainMap_ext (fun s=>by rw [relabel_simplex];congr 1;simp)
  exact LinearMap.congr_fun he c

lemma relabel_comp (e:A≃B)(f:B≃C)(c:Chain A):relabel f (relabel e c)=relabel (e.trans f) c:=by
  have he:(relabel f).comp (relabel e)=relabel (e.trans f):=
    chainMap_ext (fun s=>by simp [Finset.map_map])
  exact LinearMap.congr_fun he c

lemma relabel_involution (e:A≃A)(he:∀ a,e (e a)=a)(c:Chain A):relabel e (relabel e c)=c:=by
  rw [relabel_comp,show e.trans e=Equiv.refl A from Equiv.ext he,relabel_id]

end
end Directional.Borsuk

end

/-! ## Directional.BorsukSupport -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

def Supported (P:Finset A→Prop)(c:Chain A):Prop:=∀ s∈c.support,P s
lemma supported_zero (P:Finset A→Prop):Supported P 0:=by simp [Supported]
lemma supported_simplex {P:Finset A→Prop}{s:Finset A}(hs:P s):Supported P (simplex s):=by
  intro t ht
  have hne:=Finsupp.mem_support_iff.mp ht
  by_cases he:t=s
  · exact he.symm ▸ hs
  · simp [simplex,Finsupp.single_eq_of_ne he] at hne
lemma supported_mono {P Q:Finset A→Prop}{c:Chain A}(h:Supported P c)(hPQ:∀ s,P s→Q s):Supported Q c:=
  fun s hs=>hPQ s (h s hs)
lemma supported_add {P:Finset A→Prop}{c e:Chain A}(hc:Supported P c)(he:Supported P e):Supported P (c+e):=by
  intro s hs
  have h:=Finsupp.mem_support_iff.mp hs
  rw [Finsupp.add_apply] at h
  by_cases hc0:c s=0
  · rw [hc0,zero_add] at h;exact he s (Finsupp.mem_support_iff.mpr h)
  · exact hc s (Finsupp.mem_support_iff.mpr hc0)
lemma supported_smul {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(a:F₂):Supported P (a•c):=by
  intro s hs
  exact hc s (Finsupp.support_smul hs)
lemma supported_sum {I:Type*}(U:Finset I)(F:I→Chain A){P:Finset A→Prop}
    (hF:∀ i∈U,Supported P (F i)):Supported P (∑ i∈U,F i):=by
  classical
  induction U using Finset.induction_on with
  |empty=>simp [supported_zero]
  |insert a U ha ih=>
    rw [Finset.sum_insert ha]
    exact supported_add (hF a (Finset.mem_insert_self ..)) (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))
lemma supported_extend {P:Finset A→Prop}{Q:Finset B→Prop}(F:Finset A→Chain B)
    {c:Chain A}(hc:Supported P c)(hF:∀ s,P s→Supported Q (F s)):
    Supported Q (extendChain F c):=by
  unfold extendChain
  rw [Finsupp.linearCombination_apply]
  exact supported_sum c.support _ (fun s hs=>supported_smul (hF s (hc s hs)) (c s))

lemma supported_boundary {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset A→Prop)
    (h:∀ s,P s→∀ a∈s,Q (s.erase a)):Supported Q (boundary c):=by
  exact supported_extend _ hc (fun s hs=>supported_sum s _ (fun a ha=>supported_simplex (h s hs a ha)))
lemma supported_cone {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset A→Prop)(a:A)
    (h:∀ s,P s→a∉s→Q (insert a s)):Supported Q (cone a c):=by
  unfold cone
  refine supported_extend (fun s=>if a∈s then 0 else simplex (insert a s)) hc ?_
  intro s hs
  split_ifs with ha
  · exact supported_zero _
  · exact supported_simplex (h s hs ha)
lemma supported_relabel {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset B→Prop)(e:A≃B)
    (h:∀ s,P s→Q (s.map e.toEmbedding)):Supported Q (relabel e c):=
  supported_extend _ hc (fun s hs=>supported_simplex (h s hs))

lemma supported_eq_zero {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(h:∀ s,¬P s):
    c=0:=by
  ext s
  by_contra hs
  exact h s (hc s (Finsupp.mem_support_iff.mpr hs))

lemma relabel_mapDomain (e:A≃B):
    relabel e=Finsupp.lmapDomain F₂ F₂ (fun s:Finset A=>s.map e.toEmbedding):=by
  apply chainMap_ext
  intro s
  rw [relabel_simplex,Finsupp.lmapDomain_apply]
  simp [simplex,Finsupp.mapDomain_single]
lemma relabel_coeff (e:A≃B)(c:Chain A)(s:Finset A):
    relabel e c (s.map e.toEmbedding)=c s:=by
  rw [relabel_mapDomain,Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective (Finset.map_injective e.toEmbedding) c s

lemma map_involution (e:A≃A)(he:∀ a,e (e a)=a)(s:Finset A):
    (s.map e.toEmbedding).map e.toEmbedding=s:=by
  rw [Finset.map_map]
  have he0:e.toEmbedding.trans e.toEmbedding=Function.Embedding.refl A:=Function.Embedding.ext he
  rw [he0,Finset.map_refl]

/-- A nonempty admissible set of signed labels cannot be fixed by
the simultaneous sign flip. -/
def Admissible {A:Type*}[DecidableEq A](e:A≃A)(s:Finset A):Prop:=
  ∀ a∈s,e a∉s
lemma admissible_mono (e:A≃A){s t:Finset A}(ht:Admissible e t)(hst:s⊆t):Admissible e s:=
  fun a ha hn=>ht a (hst ha) (hst hn)
lemma admissible_not_fixed (e:A≃A){s:Finset A}(hs:Admissible e s)(hn:s.Nonempty):
    s.map e.toEmbedding≠s:=by
  intro he
  obtain ⟨a,ha⟩:=hn
  exact hs a ha (he ▸ Finset.mem_map.mpr ⟨a,ha,rfl⟩)
lemma admissible_relabel (e:A≃A)(he:∀ a,e (e a)=a){s:Finset A}(hs:Admissible e s):
    Admissible e (s.map e.toEmbedding):=by
  intro a ha hna
  obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨v,hv,hev⟩:=Finset.mem_map.mp hna
  simp only [Equiv.coe_toEmbedding,he] at hev
  have h0:v=e u:=by rw [←he v,hev]
  exact hs u hu (h0 ▸ hv)

lemma supported_degree_zero {c:Chain A}(h:Supported (fun s=>s.card=0) c):
    c=c (∅:Finset A)•simplex ∅:=by
  ext s
  by_cases he:s=∅
  · subst s;simp [simplex]
  · have h0:c s=0:=by by_contra hn;exact he (Finset.card_eq_zero.mp (h s (Finsupp.mem_support_iff.mpr hn)))
    rw [h0]
    simp [simplex,Finsupp.single_eq_of_ne he]

/-- Every invariant nonempty chain on a free set of simplex orbits is
of the form e+τe, with the same support restriction. -/
theorem invariant_chain_split [Fintype A](e:A≃A)(he:∀ a,e (e a)=a)
    {P:Finset A→Prop}{c:Chain A}
    (hc:Supported P c)(hfree:∀ s,P s→s.map e.toEmbedding≠s)(hinv:relabel e c=c):
    ∃ b:Chain A,Supported P b∧c=b+relabel e b:=by
  classical
  let idx:Finset A≃Fin (Fintype.card (Finset A)):=Fintype.equivFin _
  let K:Finset A→Prop:=fun s=>idx s < idx (s.map e.toEmbedding)
  let b:=c.filter K
  refine ⟨b,?_ ,?_⟩
  · intro s hs
    have h:=Finsupp.mem_support_iff.mp hs
    unfold b at h
    rw [Finsupp.filter_apply] at h
    split_ifs at h
    · exact hc _ (Finsupp.mem_support_iff.mpr h)
    · exact False.elim (h rfl)
  · ext s
    have hsym:c (s.map e.toEmbedding)=c s:=by
      have H:=relabel_coeff e c s
      rwa [hinv] at H
    have hb:relabel e b s=b (s.map e.toEmbedding):=by
      have H:=relabel_coeff e b (s.map e.toEmbedding)
      rwa [map_involution e he s] at H
    rw [Finsupp.add_apply,hb]
    change c s=c.filter K s+c.filter K (s.map e.toEmbedding)
    rw [Finsupp.filter_apply,Finsupp.filter_apply]
    unfold K
    rw [map_involution e he s,hsym]
    by_cases hz:s.map e.toEmbedding=s
    · have h0:c s=0:=by by_contra H;exact hfree s (hc s (Finsupp.mem_support_iff.mpr H)) hz
      simp [hz,h0]
    · rcases lt_or_gt_of_ne (fun h=>hz (idx.injective h.symm)) with H|H
      · rw [if_pos H,if_neg (not_lt_of_ge H.le),add_zero]
      · rw [if_neg (not_lt_of_ge H.le),if_pos H,zero_add]
end
end Directional.Borsuk

end

/-! ## Directional.BorsukTower -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {A:Type*}[DecidableEq A][Fintype A]

/-- The augmented mod-two chain tower for a centrally symmetric sphere. -/
def Tower (e:A≃A)(H:ℕ→Chain A)(n:ℕ):Prop:=
  (∀ j≤n,Supported (fun s=>s.card=j+1 ∧ Admissible e s) (H j)) ∧
  boundary (H 0)=simplex ∅ ∧
  (∀ j<n,boundary (H (j+1))=H j+relabel e (H j))

/-- Parity descends from any invariant top chain; it contradicts the
nonzero augmentation of the initial hemisphere. -/
theorem tower_top_not_invariant (e:A≃A)(he:∀ a,e (e a)=a)
    {n:ℕ}{H:ℕ→Chain A}(hT:Tower e H n):relabel e (H n)≠H n:=by
  classical
  induction n generalizing H with
  |zero=>
    intro hInv
    obtain ⟨b,hb,hbEq⟩:=invariant_chain_split e he (hT.1 0 (by omega))
      (fun s hs=>admissible_not_fixed e hs.2 (Finset.card_pos.mp (by omega))) hInv
    have hD:Supported (fun s=>s.card=0) (boundary b):=supported_boundary hb _
      (fun s hs a ha=>by rw [Finset.card_erase_of_mem ha,hs.1])
    have hInvD:relabel e (boundary b)=boundary b:=by
      nth_rewrite 1 2 [supported_degree_zero hD]
      simp
    have hbot:=hT.2.1
    rw [hbEq,map_add,←relabel_boundary,hInvD,ZModModule.add_self] at hbot
    have H0:=congrArg (fun c:Chain A=>c ∅) hbot
    simp [simplex] at H0
  |succ n ih=>
    intro hInv
    obtain ⟨b,hb,hbEq⟩:=invariant_chain_split e he (hT.1 (n+1) (by omega))
      (fun s hs=>admissible_not_fixed e hs.2 (Finset.card_pos.mp (by omega))) hInv
    have hD:Supported (fun s=>s.card=n+1 ∧ Admissible e s) (boundary b):=
      supported_boundary hb _ (fun s hs a ha=>⟨by rw [Finset.card_erase_of_mem ha,hs.1];omega,
        admissible_mono e hs.2 (Finset.erase_subset _ _)⟩)
    let H':ℕ→Chain A:=fun j=>if j=n then H j+boundary b else H j
    have hAt:H' n=H n+boundary b:=by simp [H']
    have hBefore:∀ j<n,H' j=H j:=fun j hj=>by simp [H',ne_of_lt hj]
    have hT':Tower e H' n:=by
      refine ⟨?_,?_,?_⟩
      · intro j hj
        rcases lt_or_eq_of_le hj with hlt|rfl
        · rw [hBefore j hlt];exact hT.1 _ (by omega)
        · rw [hAt];exact supported_add (hT.1 _ (by omega)) hD
      · by_cases hn:n=0
        · subst n; rw [hAt,map_add,boundary_sq,add_zero];exact hT.2.1
        · rw [hBefore 0 (by omega)];exact hT.2.1
      · intro j hj
        rw [hBefore j hj]
        rcases lt_or_eq_of_le (show j+1≤n by omega) with hh|hh
        · rw [hBefore _ hh];exact hT.2.2 j (by omega)
        · rw [show H' (j+1)=H (j+1)+boundary b by rw [hh,hAt],map_add,boundary_sq,add_zero]
          exact hT.2.2 j (by omega)
    apply ih hT'
    have hc:=congrArg (fun z:Chain A=>boundary z) hbEq
    change boundary (H (n+1))=boundary (b+relabel e b) at hc
    rw [hT.2.2 n (by omega),map_add,←relabel_boundary] at hc
    rw [hAt,map_add]
    have hc':H n+relabel e (H n)+boundary b+relabel e (boundary b)=0:=by
      calc
        _=(H n+relabel e (H n))+(boundary b+relabel e (boundary b)):=by ac_rfl
        _=0:=by rw [hc,ZModModule.add_self]
    apply add_left_cancel (a:=H n+boundary b)
    conv_rhs => rw [ZModModule.add_self]
    rw [←hc']
    ac_rfl
end
end Directional.Borsuk

end

/-! ## Directional.BorsukSubdivision -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

/-- Barycentric subdivision on the augmented chain of one simplex. -/
def subdivSimplex (s:Finset A):Chain (Finset A):=
  if hn:s.Nonempty then cone s (∑ a:s,subdivSimplex (s.erase a.val))
  else simplex ∅
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem a.property

def subdivide : Chain A→ₗ[F₂]Chain (Finset A):=extendChain subdivSimplex
@[simp] lemma subdivide_simplex (s:Finset A):subdivide (simplex s)=subdivSimplex s:=
  extendChain_simplex _ _
lemma subdivSimplex_empty :subdivSimplex (∅:Finset A)=simplex ∅:=by
  rw [subdivSimplex];simp
lemma subdivSimplex_nonempty (s:Finset A)(hs:s.Nonempty):
    subdivSimplex s=cone s (∑ a∈s,subdivSimplex (s.erase a)):=by
  rw [subdivSimplex,dif_pos hs]
  congr 1
  rw [←Finset.sum_attach s];rfl

theorem subdivide_boundary_simplex (s:Finset A):
    boundary (subdivSimplex s)=subdivide (boundary (simplex s)):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · let c:Chain A:=boundary (simplex s)
    have hEq:subdivSimplex s=cone s (subdivide c):=by
      rw [subdivSimplex_nonempty s hs]
      unfold c
      simp only [boundary_simplex,map_sum,subdivide_simplex]
    have hc:boundary (subdivide c)=0:=by
      unfold c
      rw [boundary_simplex,map_sum,map_sum]
      have hF:∀ a∈s,boundary (subdivide (simplex (s.erase a)))=
          subdivide (boundary (simplex (s.erase a))):=
        fun a ha=>by rw [subdivide_simplex];exact ih _ (Finset.erase_ssubset ha)
      rw [Finset.sum_congr rfl hF,←map_sum,←map_sum,←boundary_simplex,boundary_sq,map_zero]
    rw [hEq]
    have H:=boundary_cone s (subdivide c)
    rw [hc,map_zero,add_zero] at H
    exact H
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp [h0,subdivSimplex_empty]
theorem subdivide_boundary (c:Chain A):boundary (subdivide c)=subdivide (boundary c):=by
  have h:(boundary.comp subdivide:Chain A→ₗ[F₂]Chain (Finset A))=subdivide.comp boundary:=
    chainMap_ext (fun s=>by simpa only [LinearMap.comp_apply,subdivide_simplex] using subdivide_boundary_simplex s)
  exact LinearMap.congr_fun h c

/-- Every vertex flag is a nested chain of nonempty subsets of its original
simplex; the chain degree is preserved by subdivision. -/
def FlagIn (s:Finset A)(T:Finset (Finset A)):Prop:=
  T.card=s.card ∧ (∀ t∈T,t.Nonempty ∧ t⊆s) ∧ (∀ a∈T,∀ b∈T,a⊆b ∨ b⊆a)

theorem subdivSimplex_support (s:Finset A):Supported (FlagIn s) (subdivSimplex s):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · rw [subdivSimplex_nonempty s hs]
    have hS:Supported (fun T=>T.card+1=s.card ∧
          (∀ t∈T,t.Nonempty ∧ t⊂s) ∧ (∀ a∈T,∀ b∈T,a⊆b∨b⊆a))
        (∑ a∈s,subdivSimplex (s.erase a)):=by
      refine supported_sum s _ (fun a ha=>supported_mono (ih _ (Finset.erase_ssubset ha)) ?_)
      intro T hT
      have hCard:T.card=(s.erase a).card:=hT.1
      refine ⟨by rw [hCard,Finset.card_erase_of_mem ha];have hh:=Finset.card_pos.mpr hs;omega,?_,hT.2.2⟩
      intro t ht
      exact ⟨(hT.2.1 t ht).1,Finset.ssubset_of_subset_of_ssubset (hT.2.1 t ht).2 (Finset.erase_ssubset ha)⟩
    refine supported_cone hS _ s ?_
    intro T hT hnot
    refine ⟨by rw [Finset.card_insert_of_notMem hnot,hT.1],?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨hs,Subset.rfl⟩
      · exact ⟨(hT.2.1 t ht).1,(hT.2.1 t ht).2.subset⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with hea|haT
      · rcases Finset.mem_insert.mp hb with heb|hbT
        · rw [hea,heb];exact Or.inl Subset.rfl
        · rw [hea];exact Or.inr (hT.2.1 b hbT).2.subset
      · rcases Finset.mem_insert.mp hb with heb|hbT
        · rw [heb];exact Or.inl (hT.2.1 a haT).2.subset
        · exact hT.2.2 a haT b hbT
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    rw [subdivSimplex_empty]
    exact supported_simplex (by simp [FlagIn])

/-- The induced equivalence on the vertices of a barycentric subdivision. -/
def faceEquiv (e:A≃B):Finset A≃Finset B where
  toFun s:=s.map e.toEmbedding
  invFun s:=s.map e.symm.toEmbedding
  left_inv s:=by simp [Finset.map_map]
  right_inv s:=by simp [Finset.map_map]
@[simp] lemma faceEquiv_apply (e:A≃B)(s:Finset A):faceEquiv e s=s.map e.toEmbedding:=rfl
lemma faceEquiv_involution (e:A≃A)(he:∀ a,e (e a)=a):
    ∀ s,faceEquiv e (faceEquiv e s)=s:=map_involution e he

theorem subdiv_relabel_simplex (e:A≃B)(s:Finset A):
    relabel (faceEquiv e) (subdivSimplex s)=subdivSimplex (s.map e.toEmbedding):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · rw [subdivSimplex_nonempty s hs,subdivSimplex_nonempty _ (hs.map),relabel_cone,map_sum]
    congr 1
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ih _ (Finset.erase_ssubset ha)]
    congr 1;simp
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp [h0,subdivSimplex_empty]
theorem subdiv_relabel (e:A≃B)(c:Chain A):
    relabel (faceEquiv e) (subdivide c)=subdivide (relabel e c):=by
  have h:(relabel (faceEquiv e)).comp subdivide=subdivide.comp (relabel e):=
    chainMap_ext (fun s=>by simpa only [LinearMap.comp_apply,subdivide_simplex,relabel_simplex] using subdiv_relabel_simplex e s)
  exact LinearMap.congr_fun h c
end
end Directional.Borsuk

end

/-! ## Directional.AdaptiveRank -/

@[expose] public section

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ

/-- Literal chart band, including physical nonzero denominator. -/
def band (h l : Form V) (η i : ℝ) (S : Set V) : Set V :=
  {u | u ∈ S ∧ h u ≠ 0 ∧ |l u / h u - i| ≤ η}

/-- Recursive full binary tree with a common denominator and a possibly
different real linear form at each internal vertex. -/
def HasTree (h : Form V) (η : ℝ) : ℕ → Set V → Prop
  | 0, S => ∃ u∈S, h u ≠ 0
  | n+1, S => ∃ l : Form V,
      HasTree h η n (band h l η 0 S) ∧
      HasTree h η n (band h l η 1 S)

theorem band_mono {S T : Set V} (h l : Form V) (η i : ℝ)
    (hST : S ⊆ T) : band h l η i S ⊆ band h l η i T :=
  fun _ hu => ⟨hST hu.1,hu.2⟩

theorem band_tol {S : Set V} (h l : Form V) (i : ℝ) {η θ : ℝ}
    (htt : η≤θ) : band h l η i S ⊆ band h l θ i S :=
  fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.trans htt⟩

theorem HasTree.mono {h : Form V} {η : ℝ} {n : ℕ} {S T : Set V}
    (ht : HasTree h η n S) (hST : S ⊆ T) : HasTree h η n T := by
  induction n generalizing S T with
  | zero =>
    obtain ⟨u,hu,hne⟩ := ht
    exact ⟨u,hST hu,hne⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩ := ht
    exact ⟨l,ih ha (band_mono h l η 0 hST),ih hb (band_mono h l η 1 hST)⟩

theorem HasTree.tolerance {h : Form V} {η θ : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η n S) (hη : η≤θ) : HasTree h θ n S := by
  induction n generalizing S with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨l,ha,hb⟩ := ht
    exact ⟨l,(ih ha).mono (band_tol h l 0 hη),(ih hb).mono (band_tol h l 1 hη)⟩

theorem HasTree.pred {h : Form V} {η : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η (n+1) S) : HasTree h η n S := by
  obtain ⟨l,ha,hb⟩ := ht
  exact ha.mono (fun _ hu=>hu.1)

theorem HasTree.truncate {h : Form V} {η : ℝ} {n m : ℕ} {S : Set V}
    (ht : HasTree h η n S) (hm : m≤n) : HasTree h η m S := by
  induction n generalizing m with
  | zero =>
    have hm0 : m=0 := by omega
    simpa [hm0] using ht
  | succ n ih =>
    by_cases he : m=n+1
    · simpa [he] using ht
    · exact ih ht.pred (by omega)

theorem HasTree.finite_witness {h : Form V} {η : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η n S) :
    ∃ T : Finset V, (↑T : Set V)⊆S ∧ T.card≤2^n ∧ HasTree h η n (↑T) := by
  classical
  induction n generalizing S with
  | zero =>
    obtain ⟨u,hu,hn⟩:=ht
    exact ⟨{u},by simpa,by simp,⟨u,by simp,hn⟩⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    obtain ⟨A,hA,hAc,hAt⟩:=ih ha
    obtain ⟨B,hB,hBc,hBt⟩:=ih hb
    refine ⟨A∪B,?_,?_,l,?_,?_⟩
    · intro u hu
      simp only [Finset.coe_union,mem_union] at hu
      exact hu.elim (fun h=> (hA h).1) (fun h=>(hB h).1)
    · rw [pow_succ]
      have hh:=Finset.card_union_le A B
      omega
    · apply hAt.mono
      intro u hu
      exact ⟨Finset.mem_union_left _ hu,(hA hu).2⟩
    · apply hBt.mono
      intro u hu
      exact ⟨Finset.mem_union_right _ hu,(hB hu).2⟩

theorem band_union (h l : Form V) (η i : ℝ) (S T : Set V) :
    band h l η i (S∪T)=band h l η i S ∪ band h l η i T := by
  ext u
  simp only [band,mem_setOf_eq,mem_union]
  tauto

/-- Sets with no eligible point can be removed from any actual tree. -/
theorem HasTree.remove_ineligible {h : Form V} {η : ℝ} {n : ℕ} {S T : Set V}
    (ht : HasTree h η n S) (hST : ∀ u∈S,h u≠0→u∈T) : HasTree h η n T := by
  induction n generalizing S T with
  | zero =>
    obtain ⟨u,hu,hn⟩:=ht
    exact ⟨u,hST u hu hn,hn⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    refine ⟨l,ih ha ?_,ih hb ?_⟩ <;>
    exact fun u hu hn=>⟨hST u hu.1 hn,hu.2⟩

/-- Finite-depth inequality corresponding to w_h(S∪T)≤w_h(S)+w_h(T). -/
theorem tree_union_bound (h : Form V) (η : ℝ) (k l : ℕ) (S T : Set V)
    (hS : ¬HasTree h η k S) (hT : ¬HasTree h η l T) :
    ¬HasTree h η (k+l) (S∪T) := by
  induction q : k+l using Nat.strong_induction_on generalizing k l S T with
  | ind q ih =>
    intro ht
    rw [←q] at ht
    by_cases hk:k=0
    · apply hT
      have heq:k+l=l:=by omega
      rw [heq] at ht
      apply ht.remove_ineligible
      intro u hu hn
      rw [hk] at hS
      exact hu.elim (fun hu=>False.elim (hS ⟨u,hu,hn⟩)) id
    by_cases hl:l=0
    · apply hS
      have heq:k+l=k:=by omega
      rw [heq] at ht
      apply ht.remove_ineligible
      intro u hu hn
      rw [hl] at hT
      exact hu.elim id (fun hu=>False.elim (hT ⟨u,hu,hn⟩))
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl
    rw [show (k+1)+(l+1)=k+(l+1)+1 by omega] at ht
    obtain ⟨g,h0,h1⟩:=ht
    simp only [band_union] at h0 h1
    have hn : ¬(HasTree h η k (band h g η 0 S) ∧ HasTree h η k (band h g η 1 S)) :=
      fun H=>hS ⟨g,H.1,H.2⟩
    have hT0:¬HasTree h η (l+1) (band h g η 0 T) := fun hh=>hT (hh.mono fun _ hu=>hu.1)
    have hT1:¬HasTree h η (l+1) (band h g η 1 T) := fun hh=>hT (hh.mono fun _ hu=>hu.1)
    by_cases hs0:HasTree h η k (band h g η 0 S)
    · exact ih (k+(l+1)) (by omega) k (l+1) (band h g η 1 S) (band h g η 1 T)
        (fun H=>hn ⟨hs0,H⟩) hT1 rfl h1
    · exact ih (k+(l+1)) (by omega) k (l+1) (band h g η 0 S) (band h g η 0 T)
        hs0 hT0 rfl h0

end
end Directional

end

/-! ## Directional.Weight -/

@[expose] public section

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual finite tree as a fully balanced recursive data object:
a leaf representative at each leaf and a real form at each node. -/
inductive FullTree (V : Type*) [AddCommGroup V] [Module ℝ V] : ℕ→Type _
  | leaf (u : V) : FullTree V 0
  | fork {n : ℕ} (l : Form V) (left right : FullTree V n) : FullTree V (n+1)

def FullTree.leaves : {n : ℕ}→FullTree V n→Set V
  | _, .leaf u => {u}
  | _, .fork _ a b => a.leaves ∪ b.leaves

def FullTree.Valid (h : Form V) (η : ℝ) (S : Set V) :
    {n : ℕ} → FullTree V n → Prop
  | _, .leaf u => u∈S ∧ h u≠0
  | _, .fork l a b => a.Valid h η (band h l η 0 S) ∧ b.Valid h η (band h l η 1 S)

theorem actual_tree_iff (h : Form V) (η : ℝ) (n : ℕ) (S : Set V) :
    HasTree h η n S ↔ ∃ t : FullTree V n,t.Valid h η S := by
  induction n generalizing S with
  | zero =>
    constructor
    · rintro ⟨u,hu,hne⟩
      exact ⟨.leaf u,hu,hne⟩
    · rintro ⟨t,ht⟩
      cases t with
      | leaf u => exact ⟨u,ht.1,ht.2⟩
  | succ n ih =>
    constructor
    · rintro ⟨l,ha,hb⟩
      obtain ⟨a,ha⟩ := (ih _).mp ha
      obtain ⟨b,hb⟩ := (ih _).mp hb
      exact ⟨.fork l a b,ha,hb⟩
    · rintro ⟨t,ht⟩
      cases t with
      | fork l a b =>
        exact ⟨l,(ih _).mpr ⟨a,ht.1⟩,(ih _).mpr ⟨b,ht.2⟩⟩

theorem FullTree.Valid.leaf_mem {h : Form V} {η : ℝ} {S : Set V} {n : ℕ}
    {t : FullTree V n} (ht : t.Valid h η S) :
    t.leaves ⊆ {u∈S | h u≠0} := by
  induction t generalizing S with
  | leaf u =>
    intro x hx
    have he:x=u:=hx
    subst x
    exact ht
  | fork l a b ihA ihB =>
    intro x hx
    exact hx.elim (fun hx=>⟨((ihA ht.1) hx).1.1,((ihA ht.1) hx).2⟩)
      (fun hx=>⟨((ihB ht.2) hx).1.1,((ihB ht.2) hx).2⟩)

/-- Supremum of depth plus one, including zero for no eligible leaf and
infinity when all finite depths exist. This is 1+r_h in the manuscript. -/
def treeWeight (h : Form V) (η : ℝ) (S : Set V) : ℕ∞ := by
  classical
  exact ⨆ n:ℕ, if HasTree h η n S then (↑(n+1):ℕ∞) else 0

theorem depth_le_weight {h : Form V} {η : ℝ} {S : Set V} {n : ℕ}
    (ht : HasTree h η n S) : ((n+1:ℕ):ℕ∞)≤treeWeight h η S := by
  classical
  unfold treeWeight
  exact (le_iSup (fun m:ℕ=>if HasTree h η m S then (↑(m+1):ℕ∞) else 0) n).trans' (by simp [ht])

theorem treeWeight_le_iff {h : Form V} {η : ℝ} {S : Set V} {k : ℕ} :
    treeWeight h η S≤(k:ℕ∞) ↔ ¬HasTree h η k S := by
  classical
  constructor
  · intro hw ht
    have hp:=ENat.coe_le_coe.mp ((depth_le_weight ht).trans hw)
    omega
  · intro hnot
    unfold treeWeight
    apply iSup_le
    intro n
    by_cases ht:HasTree h η n S
    · rw [if_pos ht,ENat.coe_le_coe]
      by_contra! h
      exact hnot (ht.truncate (by omega))
    · simp [ht]

theorem treeWeight_mono {h : Form V} {η : ℝ} {S T : Set V} (hST : S⊆T) :
    treeWeight h η S≤treeWeight h η T := by
  classical
  unfold treeWeight
  apply iSup_le
  intro n
  by_cases ht:HasTree h η n S
  · rw [if_pos ht]
    exact (le_iSup (fun m:ℕ=>if HasTree h η m T then (↑(m+1):ℕ∞) else 0) n).trans'
      (by simp [ht.mono hST])
  · simp [ht]

/-- Lemma 5.1 (coloring) on the actual extended-rank weights. -/
theorem actual_weight_union (h : Form V) (η : ℝ) (S T : Set V) :
    treeWeight h η (S∪T)≤treeWeight h η S+treeWeight h η T := by
  classical
  by_cases hs : treeWeight h η S=⊤
  · simp [hs]
  by_cases ht : treeWeight h η T=⊤
  · simp [ht]
  obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp hs
  obtain ⟨l,hl⟩:=ENat.ne_top_iff_exists.mp ht
  have hS:¬HasTree h η k S:=treeWeight_le_iff.mp (by simp [←hk])
  have hT:¬HasTree h η l T:=treeWeight_le_iff.mp (by simp [←hl])
  rw [←hk,←hl,←ENat.coe_add]
  exact treeWeight_le_iff.mpr (tree_union_bound h η k l S T hS hT)

def adaptiveWeight (η : ℝ) (S : Set V) : ℕ∞ := ⨆ h : Form V, treeWeight h η S

def HasFiniteRank (η : ℝ) (S : Set V) : Prop := adaptiveWeight η S≠⊤

theorem adaptiveWeight_le_iff {η : ℝ} {S : Set V} {k : ℕ} :
    adaptiveWeight η S≤(k:ℕ∞) ↔ ∀ h:Form V,¬HasTree h η k S := by
  rw [adaptiveWeight,iSup_le_iff]
  exact forall_congr' (fun _=>treeWeight_le_iff)

end
end Directional

end

/-! ## Directional.Precision -/

@[expose] public section

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type* } [AddCommGroup V] [Module ℝ V]

theorem tree_union_finset_bound {ι:Type* } (h:Form V) (η:ℝ) (k:ℕ)
    (I:Finset ι) (A:ι → Set V) (ha:∀ i ∈ I,¬HasTree h η k (A i)) :
    ¬HasTree h η (I.card * k) (⋃ i ∈ I,A i)  :=  by
  classical
  induction I using Finset.induction_on with
  | empty  =>  simp [HasTree]
  | @insert a I hni ih  => 
    have ha0 := ha a (Finset.mem_insert_self _ _)
    have haI:∀ i ∈ I,¬HasTree h η k (A i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have he:(⋃ i ∈ insert a I,A i)=A a∪(⋃ i ∈ I,A i) := by
      ext u
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      aesop
    rw [Finset.card_insert_of_notMem hni,he,show (I.card + 1) * k=k + I.card * k by ring]
    exact tree_union_bound h η k (I.card * k) (A a) _ ha0 (ih haI)

theorem actual_partition_retain {B k m : ℕ} (h : Form V) (η : ℝ)
    (S : Set V) (A : Fin B → Set V)
    (hcover : S ⊆ (⋃ j, A j)) (ht : HasTree h η m S) (hm : B * k ≤ m) :
    ∃ j,HasTree h η k (A j)  :=  by
  classical
  by_contra! hn
  have H := tree_union_finset_bound h η k (Finset.univ:Finset (Fin B)) A (fun i _ => hn i)
  have he:(⋃ i ∈ (Finset.univ:Finset (Fin B)),A i)=⋃ i,A i := by simp
  rw [he,Finset.card_univ,Fintype.card_fin] at H
  exact H ((ht.truncate hm).mono hcover)

lemma unit_cell_cover {B:ℕ} (hB:0<B) {t:ℝ} (ht0:0 ≤ t) (htB:t ≤ (B:ℝ)):
    ∃ j:Fin B,(j.val:ℝ) ≤ t ∧ t ≤ (j.val:ℝ) + 1  :=  by
  have hf := Nat.floor_le ht0
  have hft := Nat.lt_floor_add_one t
  by_cases hb:⌊t⌋₊<B
  · exact ⟨⟨⌊t⌋₊,hb⟩,hf,hft.le⟩
  · have hBf:B ≤ ⌊t⌋₊ := by omega
    have h1:(B:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hBf
    have hte:t=(B:ℝ) := le_antisymm htB (h1.trans hf)
    refine ⟨⟨B - 1,by omega⟩,?_,?_⟩
    · rw [hte]
      exact_mod_cast Nat.sub_le B 1
    · rw [hte,show ((B - 1:ℕ):ℝ)=(B:ℝ) - 1 by rw [Nat.cast_sub (show 1 ≤ B by omega)]; norm_num]
      linarith

def refinedMid (η i : ℝ) (B : ℕ) (j : Fin B) : ℝ  := 
    i - η + ((j.val:ℝ) + 1 / 2) * (2 * η / B)

lemma refinedMid_bounds {η i:ℝ} {B:ℕ} (hη:0<η) (j:Fin B):
    i - η ≤ refinedMid η i B j ∧ refinedMid η i B j ≤ i + η  :=  by
  have hB:0<(B:ℝ) := by exact_mod_cast (show 0<B from j.pos)
  have hj0:0 ≤ (j.val:ℝ) := by positivity
  have hj1:(j.val:ℝ) + 1 ≤ B := by exact_mod_cast j.isLt
  unfold refinedMid
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hc:(j.val:ℝ) + 1 / 2 ≤ B := by linarith
    have H := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * η / B by positivity)
    have he:(B:ℝ) * (2 * η / B)=2 * η := by field_simp
    rw [he] at H
    linarith

lemma refinedMid_cover {η i x:ℝ} {B:ℕ} (hη:0<η) (hB:0<B)
    (hx:|x - i| ≤ η):∃ j:Fin B,|x - refinedMid η i B j| ≤ η / B  :=  by
  have hB':0<(B:ℝ) := by exact_mod_cast hB
  let d := 2 * η / B
  have hd:0<d := by dsimp [d];positivity
  have hx'  :=  abs_le.mp hx
  have hx0:0 ≤ x - (i - η) := by linarith
  have hx1:x - (i - η) ≤ (B:ℝ) * d := by dsimp [d];field_simp [hB'.ne'];nlinarith
  obtain ⟨j,hj0,hj1⟩ := unit_cell_cover hB (div_nonneg hx0 hd.le)
    ((div_le_iff₀ hd).mpr hx1)
  have H0: (j.val:ℝ) * d ≤ x - (i - η) := (le_div_iff₀ hd).mp hj0
  have H1: x - (i - η) ≤ ((j.val:ℝ) + 1) * d := (div_le_iff₀ hd).mp hj1
  have he:d / 2=η / B := by dsimp [d];ring
  refine ⟨j,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    unfold refinedMid <;> change _ ≤ _ <;>
    nlinarith [he]

def fineBand (h l:Form V) (η i:ℝ) (B:ℕ) (j:Fin B) (S:Set V):Set V  := 
  {u ∈ band h l η i S | |l u / h u - refinedMid η i B j| ≤ η / B}

lemma fineBand_cover (h l:Form V) {η:ℝ} (i:ℝ) {B:ℕ}
    (hη:0<η) (hB:0<B) (S:Set V):
    band h l η i S ⊆ ⋃ j:Fin B,fineBand h l η i B j S  :=  by
  intro u hu
  obtain ⟨j,hj⟩ := refinedMid_cover hη hB hu.2.2
  exact mem_iUnion.mpr ⟨j,hu,hj⟩

def preciseDepth (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => B * (preciseDepth B n + 1)

lemma preciseDepth_step_pos {B n : ℕ} (hB:0<B) : 0<preciseDepth B (n + 1)  :=  by
  simp only [preciseDepth];positivity

def newNumerator (h l : Form V) (mid0 mid1 : ℝ) : Form V  := 
  (mid1 - mid0)⁻¹ • (l - mid0•h)

lemma newNumerator_quot (h l:Form V) (mid0 mid1:ℝ) {u:V}
    (hu:h u≠0) (hm:mid1 - mid0≠0):
    newNumerator h l mid0 mid1 u / h u=(l u / h u - mid0) / (mid1 - mid0)  :=  by
  simp only [newNumerator,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  field_simp [hu,hm] <;> ring

lemma fineBand_new (h l:Form V) {η θ:ℝ} {B:ℕ} (j0 j1:Fin B)
    (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ) (hB:η / B ≤ θ * (1 - 2 * η))
    (S:Set V):
    fineBand h l η 0 B j0 S ⊆ band h (newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1)) θ 0 S ∧
    fineBand h l η 1 B j1 S ⊆ band h (newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1)) θ 1 S  :=  by
  let mid0 := refinedMid η 0 B j0
  let mid1 := refinedMid η 1 B j1
  have hmid0 := refinedMid_bounds hη j0 (i := 0)
  have hmid1 := refinedMid_bounds hη j1 (i := 1)
  have hm:1 - 2 * η ≤ mid1 - mid0 := by dsimp [mid0,mid1];linarith [hmid0.2,hmid1.1]
  have hp : 0 < mid1 - mid0 := lt_of_lt_of_le (show 0 < 1-2*η by linarith) hm
  have hright:η / B ≤ θ * (mid1 - mid0) := hB.trans (mul_le_mul_of_nonneg_left hm hθ.le)
  constructor <;> intro u hu
  · refine ⟨hu.1.1,hu.1.2.1,?_⟩
    change |newNumerator h l mid0 mid1 u / h u - 0| ≤ θ
    rw [newNumerator_quot h l mid0 mid1 hu.1.2.1 hp.ne',sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hu.2.trans hright
  · refine ⟨hu.1.1,hu.1.2.1,?_⟩
    change |newNumerator h l mid0 mid1 u / h u - 1| ≤ θ
    rw [newNumerator_quot h l mid0 mid1 hu.1.2.1 hp.ne',
      show (l u / h u - mid0) / (mid1 - mid0) - 1=(l u / h u - mid1) / (mid1 - mid0) by field_simp [hp.ne'] <;> ring,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hu.2.trans hright

theorem precise_depth_refinement (h : Form V) {η θ:ℝ} {B:ℕ} (hη:0<η) (hη1:η<1 / 2)
    (hθ:0<θ) (hB:0<B) (hBprec:η / B ≤ θ * (1 - 2 * η))
    (n:ℕ) (S:Set V) (ht:HasTree h η (preciseDepth B n) S):
    HasTree h θ n S  :=  by
  induction n generalizing S with
  | zero  =>  exact ht
  | succ n ih  => 
    let q := preciseDepth B n
    let m := B * (q + 1) - 1
    have he:preciseDepth B (n + 1)=m + 1 := by
      simp only [preciseDepth,m,q]
      have hp:0<B * (preciseDepth B n + 1) := by positivity
      omega
    rw [he] at ht
    obtain ⟨l,ha,hb⟩ := ht
    have hm:B * q ≤ m := by
      dsimp [m]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨j0,ha'⟩ := actual_partition_retain h η (band h l η 0 S)
      (fun j => fineBand h l η 0 B j S) (fineBand_cover h l 0 hη hB S) ha hm
    obtain ⟨j1,hb'⟩ := actual_partition_retain h η (band h l η 1 S)
      (fun j => fineBand h l η 1 B j S) (fineBand_cover h l 1 hη hB S) hb hm
    have H := fineBand_new h l j0 j1 hη hη1 hθ hBprec S
    exact ⟨newNumerator h l (refinedMid η 0 B j0) (refinedMid η 1 B j1),
      (ih _ ha').mono H.1,(ih _ hb').mono H.2⟩

def precisionB (η θ:ℝ) : ℕ  :=  max 1 ⌈2 * η / (θ * (1 - 2 * η))⌉₊

lemma precisionB_pos (η θ:ℝ) : 0<precisionB η θ := by
  unfold precisionB; omega

lemma precisionB_bound {η θ:ℝ} (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ):
    η / (precisionB η θ:ℝ) ≤ θ * (1 - 2 * η) := by
  have hd:0<θ * (1 - 2 * η) := mul_pos hθ (by linarith)
  have hB:0<(precisionB η θ:ℝ) := by exact_mod_cast precisionB_pos η θ
  have hb:2 * η / (θ * (1 - 2 * η)) ≤ (precisionB η θ:ℝ) := 
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * η / (θ * (1 - 2 * η))⌉₊)
  have hb':2 * η ≤ (precisionB η θ:ℝ) * (θ * (1 - 2 * η)) := (div_le_iff₀ hd).mp hb
  exact (div_le_iff₀ hB).mpr (by nlinarith)

theorem actual_precision (h:Form V) {η θ:ℝ} (hη:0<η) (hη1:η<1 / 2) (hθ:0<θ)
    (n:ℕ) (S:Set V) (ht:HasTree h η (preciseDepth (precisionB η θ) n) S):
    HasTree h θ n S  := 
  precise_depth_refinement h hη hη1 hθ (precisionB_pos η θ)
    (precisionB_bound hη hη1 hθ) n S ht

end
end Directional

end

/-! ## Directional.ClosurePrecision -/

@[expose] public section
namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1000000

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem adaptiveWeight_mono {η : ℝ} {S T : Set V} (hST:S ⊆ T) :
    adaptiveWeight η S ≤ adaptiveWeight η T := by
  unfold adaptiveWeight
  exact iSup_mono (fun _ => treeWeight_mono hST)

theorem finiteRank_iff_bounded_depth {η : ℝ} {S : Set V} :
    HasFiniteRank η S ↔ ∃ k : ℕ, ∀ h : Form V, ¬HasTree h η k S := by
  constructor
  · intro hf
    obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp hf
    exact ⟨k,adaptiveWeight_le_iff.mp hk.ge⟩
  · rintro ⟨k,hk⟩
    exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (adaptiveWeight_le_iff.mpr hk)

theorem finiteRank_precision {η θ : ℝ} (hη : 0 < η) (hη1 : η < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1/2) (S : Set V) :
    HasFiniteRank η S ↔ HasFiniteRank θ S := by
  constructor
  · intro hfin
    obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
    refine finiteRank_iff_bounded_depth.mpr ⟨preciseDepth (precisionB θ η) k,fun h ht=>?_⟩
    exact hk h (actual_precision h hθ hθ1 hη k S ht)
  · intro hfin
    obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
    refine finiteRank_iff_bounded_depth.mpr ⟨preciseDepth (precisionB η θ) k,fun h ht=>?_⟩
    exact hk h (actual_precision h hη hη1 hθ k S ht)

/-- Actual tolerance required by the geometric theorem, retaining at
most 2^n physical representatives and the same denominator. -/
theorem actual_precision_geometric (h : Form V) {η : ℝ} (hη:0 < η) (hη1:η < 1/2)
    {n : ℕ} (hn:2 ≤ n) (S:Set V)
    (ht:HasTree h η (preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n) S):
    ∃ T : Finset V,(↑T:Set V)⊆S ∧ T.card≤2^n ∧ HasTree h (1/(400*(n:ℝ))) n ↑T := by
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hθ:0<(1/(400*(n:ℝ))):=by positivity
  have he:precisionB η (1/(400*(n:ℝ)))=max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊:=by
    unfold precisionB
    congr 2
    field_simp [hnp.ne',show 1-2*η≠0 by linarith] <;> ring
  rw [←he] at ht
  exact (actual_precision h hη hη1 hθ n S ht).finite_witness
end Algebra

section Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A strict chart band is open, checked by multiplying through by the
absolute value of its genuine denominator. -/
def strictBand (h l:Form V) (θ i:ℝ):Set V :=
  {u| h u≠0 ∧ |l u-i*h u|<θ*|h u|}

theorem strictBand_open (h l:Form V) (θ i:ℝ) : IsOpen (strictBand h l θ i) := by
  have hh:Continuous h:=h.continuous_of_finiteDimensional
  have hl:Continuous l:=l.continuous_of_finiteDimensional
  have h0:IsOpen {u:V|h u≠0}:=isOpen_ne_fun hh continuous_const
  have h1:IsOpen {u : V | |l u - i*h u| < θ*|h u|}:=
    isOpen_lt (hl.sub (continuous_const.mul hh)).abs (continuous_const.mul hh.abs)
  exact h0.inter h1

theorem band_closure_subset (h l:Form V) {η θ:ℝ} (hηθ:η < θ) (i:ℝ) (S:Set V):
    band h l η i (closure S)⊆closure (band h l θ i S) := by
  intro u hu
  have hu' : u∈strictBand h l θ i := by
    refine ⟨hu.2.1,?_⟩
    have he:l u-i*h u=(l u/h u-i)*h u:=by field_simp [hu.2.1] <;> ring
    rw [he,abs_mul]
    exact mul_lt_mul_of_pos_right (hu.2.2.trans_lt hηθ) (abs_pos.mpr hu.2.1)
  have hc:= (strictBand_open h l θ i).closure_inter (show u∈closure S∩strictBand h l θ i from ⟨hu.1,hu'⟩)
  apply closure_mono ?_ hc
  intro x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  have he:l x-i*h x=(l x/h x-i)*h x:=by field_simp [hx.2.1] <;> ring
  have ht:=hx.2.2
  change |l x-i*h x|<θ*|h x| at ht
  rw [he,abs_mul] at ht
  exact ((mul_lt_mul_iff_of_pos_right (abs_pos.mpr hx.2.1)).mp ht).le

theorem tree_of_closure (h:Form V) {η θ:ℝ} (hηθ:η < θ) {n:ℕ} {S:Set V}
    (ht:HasTree h η n (closure S)):HasTree h θ n S := by
  induction n generalizing S with
  | zero =>
    obtain ⟨u,hu,hne⟩:=ht
    have hopen:IsOpen {v:V|h v≠0}:=isOpen_ne_fun h.continuous_of_finiteDimensional continuous_const
    obtain ⟨x,hx⟩:=mem_closure_iff.mp hu _ hopen hne
    exact ⟨x,hx.2,hx.1⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    exact ⟨l,ih (ha.mono (band_closure_subset h l hηθ 0 S)),
      ih (hb.mono (band_closure_subset h l hηθ 1 S))⟩

theorem actual_rank_closure {η θ:ℝ} (hηθ:η < θ) (S:Set V):
    adaptiveWeight η S ≤ adaptiveWeight η (closure S) ∧
      adaptiveWeight η (closure S) ≤ adaptiveWeight θ S := by
  refine ⟨adaptiveWeight_mono subset_closure,?_⟩
  classical
  unfold adaptiveWeight treeWeight
  apply iSup_le
  intro h
  apply iSup_le
  intro n
  by_cases ht:HasTree h η n (closure S)
  · rw [if_pos ht]
    apply (le_iSup (fun g:Form V=>⨆ m:ℕ,if HasTree g θ m S then (↑(m+1):ℕ∞) else 0) h).trans'
    exact (le_iSup (fun m:ℕ=>if HasTree h θ m S then (↑(m+1):ℕ∞) else 0) n).trans'
      (by simp [tree_of_closure h hηθ ht])
  · simp [ht]
end Topology
end
end Directional

end

/-! ## Directional.Chart -/

@[expose] public section
namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def normalizeChart (h : Form V) (u : V):V := (h u)⁻¹ • u

def actualChart (h : Form V) (S : Set V):Set V :=
  normalizeChart h '' {u∈S | h u≠0}

lemma normalizeChart_h (h : Form V) {u : V} (hu:h u≠0):
    h (normalizeChart h u)=1:=by
  simp [normalizeChart,hu]

lemma normalizeChart_quot (h l : Form V) {u : V} (hu:h u≠0):
    l (normalizeChart h u)/h (normalizeChart h u)=l u/h u:=by
  rw [normalizeChart_h h hu]
  simp [normalizeChart,div_eq_mul_inv,mul_comm]

lemma actualChart_subset (h : Form V) (S : Set V):actualChart h S⊆{u|h u=1}:=by
  rintro _ ⟨u,hu,rfl⟩
  exact normalizeChart_h h hu.2

lemma chart_band (h l : Form V) (η i : ℝ) (S : Set V):
    actualChart h (band h l η i S)=band h l η i (actualChart h S):=by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,⟨hu.1.1,hu.2⟩,rfl⟩,?_,?_⟩
    · rw [normalizeChart_h h hu.2];norm_num
    · rw [normalizeChart_quot h l hu.2]; exact hu.1.2.2
  · rintro ⟨⟨u,hu,rfl⟩,hv,hineq⟩
    rw [normalizeChart_quot h l hu.2] at hineq
    exact ⟨u,⟨⟨hu.1,hu.2,hineq⟩,hu.2⟩,rfl⟩

theorem actualChart_tree_iff (h : Form V) (η : ℝ) (n:ℕ) (S:Set V):
    HasTree h η n (actualChart h S)↔HasTree h η n S:=by
  induction n generalizing S with
  | zero =>
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩
      exact ⟨u,hu.1,hu.2⟩
    · rintro ⟨u,hu,hne⟩
      exact ⟨normalizeChart h u,⟨u,⟨hu,hne⟩,rfl⟩,by rw [normalizeChart_h h hne];norm_num⟩
  | succ n ih =>
    simp only [HasTree,←chart_band h _ η 0 S,←chart_band h _ η 1 S]
    simp_rw [ih]

theorem actual_chart_ratio (ν e : Form V) {u x0:V}
    (hu:ν u≠0) : e (normalizeChart ν u - x0)=e u/ν u-e x0:=by
  simp [normalizeChart,div_eq_mul_inv,mul_comm]

/-- The chart construction is invariant under arbitrary nonzero rescaling
of individual representatives. -/
lemma normalizeChart_smul (h : Form V) {u:V} {a:ℝ} (ha:a≠0):
    normalizeChart h (a•u)=normalizeChart h u:=by
  by_cases hn:h u=0
  · simp [normalizeChart,hn]
  have hh : a*h u≠0:=mul_ne_zero ha hn
  simp only [normalizeChart,LinearMap.map_smul,smul_eq_mul,smul_smul]
  congr 1
  field_simp [ha,hn]

theorem hasTree_rescale (h:Form V) (η:ℝ) (n:ℕ) (S:Set V) (a:V→ℝ)
    (ha:∀ u∈S,a u≠0):
    HasTree h η n ((fun u=>a u•u) '' S)↔HasTree h η n S:=by
  rw [←actualChart_tree_iff h η n,←actualChart_tree_iff h η n S]
  have he:actualChart h ((fun u=>a u•u) '' S)=actualChart h S:=by
    ext x
    constructor
    · rintro ⟨v,⟨⟨u,hu,rfl⟩,hv⟩,rfl⟩
      have hn:h u≠0:=by intro hh;apply hv;simp [hh]
      exact ⟨u,⟨hu,hn⟩,(normalizeChart_smul h (ha u hu)).symm⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨a u•u,⟨⟨u,hu.1,rfl⟩,?_⟩,normalizeChart_smul h (ha u hu.1)⟩
      simp only [LinearMap.map_smul,smul_eq_mul]
      exact mul_ne_zero (ha u hu.1) hu.2
  rw [he]
end
end Directional

end

/-! ## Directional.Countability -/

@[expose] public section
namespace Directional
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1500000

section Topology
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

/-- Points of S all of whose neighborhoods meet S in an uncountable set. -/
def condensationSubset (S : Set X) : Set X :=
  {x∈S | ∀ U∈𝓝 x, ¬(U∩S).Countable}

theorem noncondensation_countable (S : Set X) : (S\condensationSubset S).Countable := by
  classical
  obtain ⟨b,hbc,_,hb⟩:=TopologicalSpace.exists_countable_basis X
  let v := {U∈b | (U∩S).Countable}
  have hc : (⋃ U∈v,U∩S).Countable :=
    Countable.biUnion (hbc.mono (fun _ hu=>hu.1)) (fun _ hu=>hu.2)
  apply hc.mono
  intro x hx
  have hh : ¬ (∀ U∈𝓝 x, ¬(U∩S).Countable) := fun H=>hx.2 ⟨hx.1,H⟩
  push_neg at hh
  obtain ⟨U,hU,hUc⟩:=hh
  obtain ⟨B,hBb,hxB,hBU⟩ := (IsTopologicalBasis.mem_nhds_iff hb).mp hU
  have hBc:(B∩S).Countable:=hUc.mono (show B∩S ⊆ U∩S from fun _ h=>⟨hBU h.1,h.2⟩)
  exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨⟨hBb,hBc⟩,hxB,hx.1⟩⟩

theorem condensation_uncountable {S : Set X} (hS:¬S.Countable):
    ¬(condensationSubset S).Countable := by
  intro h
  have hc := h.union (noncondensation_countable S)
  apply hS
  exact hc.mono (fun x hx=>by by_cases H:x∈condensationSubset S
                              · exact Or.inl H
                              · exact Or.inr ⟨hx,H⟩)
end Topology

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For two distinct points in h=1, a genuine real linear form takes
values zero and one at those points. -/
lemma chart_two_point_form (h : Form V) {x y : V} (hx:h x=1) (hy:h y=1) (hxy:x≠y):
    ∃ l:Form V,l x=0∧l y=1:=by
  let k:Form V:=(innerSL ℝ (y-x)).toLinearMap
  have hk:k y-k x=⟪y-x,y-x⟫_ℝ:=by
    change ⟪y-x,y⟫_ℝ-⟪y-x,x⟫_ℝ=⟪y-x,y-x⟫_ℝ
    rw [inner_sub_right]
  have hp:0<k y-k x:=by rw [hk];exact real_inner_self_pos.mpr (sub_ne_zero.mpr hxy.symm)
  refine ⟨(k y-k x)⁻¹•(k-k x•h),?_,?_⟩
  · simp [hx]
  · simp only [LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,hy,mul_one]
    exact inv_mul_cancel₀ hp.ne'

/-- An uncountable subset of an actual affine chart has arbitrary full
binary tree depth at every positive tolerance. The same denominator h
works at all vertices and at every depth. -/
theorem uncountable_chart_hasTree (h:Form V) {η:ℝ} (hη:0<η)
    (n:ℕ) (S:Set V) (hS:¬S.Countable) (hh:∀ u∈S,h u=1):
    HasTree h η n S := by
  induction n generalizing S with
  | zero =>
    have hn:S.Nonempty:=Set.nonempty_iff_ne_empty.mpr (fun he=>hS (he.symm ▸ Set.countable_empty))
    obtain ⟨u,hu⟩:=hn
    exact ⟨u,hu,by rw [hh u hu];norm_num⟩
  | succ n ih =>
    have hc:=condensation_uncountable hS
    obtain ⟨u,hu,v,hv,huv⟩:=Set.not_subsingleton_iff.mp (fun hs=>hc hs.countable)
    obtain ⟨l,hlu,hlv⟩:=chart_two_point_form h (hh u hu.1) (hh v hv.1) huv
    have hopen (i:ℝ):IsOpen {x:V | |l x-i|<η}:=isOpen_lt
      (l.continuous_of_finiteDimensional.sub continuous_const).abs continuous_const
    let U0: Set V := {x | |l x-0|<η}
    let U1: Set V := {x | |l x-1|<η}
    have hu0:u∈U0:=by change |l u-0|<η;rw [hlu];simpa using hη
    have hv1:v∈U1:=by change |l v-1|<η;rw [hlv];simpa using hη
    have h0:¬(U0∩S).Countable:=hu.2 U0 ((hopen 0).mem_nhds hu0)
    have h1:¬(U1∩S).Countable:=hv.2 U1 ((hopen 1).mem_nhds hv1)
    have hs0:U0∩S⊆band h l η 0 S:=by
      intro x hx
      refine ⟨hx.2,by rw [hh x hx.2];norm_num,?_⟩
      change |l x/h x-0|≤η
      rw [hh x hx.2,div_one]
      exact hx.1.le
    have hs1:U1∩S⊆band h l η 1 S:=by
      intro x hx
      refine ⟨hx.2,by rw [hh x hx.2];norm_num,?_⟩
      change |l x/h x-1|≤η
      rw [hh x hx.2,div_one]
      exact hx.1.le
    exact ⟨l,(ih _ h0 (fun x hx=>hh x hx.2)).mono hs0,
      (ih _ h1 (fun x hx=>hh x hx.2)).mono hs1⟩

theorem finiteRank_chart_countable {η:ℝ} (hη:0<η) {S:Set V}
    (hfin:HasFiniteRank η S) (h:Form V): (actualChart h S).Countable:=by
  by_contra! hunc
  obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
  exact hk h ((actualChart_tree_iff h η k S).mp
    (uncountable_chart_hasTree h hη k _ hunc (fun _ hx=>actualChart_subset h S hx)))

end Euclidean

section ActualSphere
abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
def coordForm {d:ℕ} (i:Fin d):Form (EVec d):= EuclideanSpace.projₗ i

lemma normalizeChart_norm {d:ℕ} (h:Form (EVec d)) {u:EVec d} (hu:‖u‖=1) :
    ‖normalizeChart h u‖=|h u|⁻¹:=by simp [normalizeChart,norm_smul,hu,Real.norm_eq_abs,abs_inv]

lemma normalizeChart_inj_pos {d:ℕ} (h:Form (EVec d)) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1):
    Set.InjOn (normalizeChart h) {u∈S|0<h u}:=by
  intro x hx y hy he
  have hx' := normalizeChart_norm h (hS x hx.1)
  have hy' := normalizeChart_norm h (hS y hy.1)
  have heq : |h x|⁻¹=|h y|⁻¹:=by rw [←hx',←hy',he]
  rw [abs_of_pos hx.2,abs_of_pos hy.2] at heq
  have hxy:h x=h y:=inv_injective heq
  have hrecover (u:EVec d) (hu:h u≠0):h u•normalizeChart h u=u:=by
    simp [normalizeChart,smul_smul,hu]
  rw [←hrecover x hx.2.ne',he,hxy,hrecover y hy.2.ne']

lemma normalizeChart_inj_neg {d:ℕ} (h:Form (EVec d)) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1):
    Set.InjOn (normalizeChart h) {u∈S|h u<0}:=by
  intro x hx y hy he
  have hx' := normalizeChart_norm h (hS x hx.1)
  have hy' := normalizeChart_norm h (hS y hy.1)
  have heq : |h x|⁻¹=|h y|⁻¹:=by rw [←hx',←hy',he]
  rw [abs_of_neg hx.2,abs_of_neg hy.2] at heq
  have hxy:h x=h y:=neg_injective (inv_injective heq)
  have hrecover (u:EVec d) (hu:h u≠0):h u•normalizeChart h u=u:=by
    simp [normalizeChart,smul_smul,hu]
  rw [←hrecover x hx.2.ne,he,hxy,hrecover y hy.2.ne]

theorem finiteRank_sphere_countable {d:ℕ} {η:ℝ} (hη:0<η) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1) (hfin:HasFiniteRank η S): S.Countable := by
  classical
  have hpos (i:Fin d):({u∈S|0<coordForm i u}).Countable := by
    apply countable_of_injective_of_countable_image (normalizeChart_inj_pos _ _ hS)
    exact (finiteRank_chart_countable hη hfin (coordForm i)).mono
      (image_mono (show {u∈S|0<coordForm i u}⊆{u∈S|coordForm i u≠0} from fun _ hu=>⟨hu.1,hu.2.ne'⟩))
  have hneg (i:Fin d):({u∈S|coordForm i u<0}).Countable := by
    apply countable_of_injective_of_countable_image (normalizeChart_inj_neg _ _ hS)
    exact (finiteRank_chart_countable hη hfin (coordForm i)).mono
      (image_mono (show {u∈S|coordForm i u<0}⊆{u∈S|coordForm i u≠0} from fun _ hu=>⟨hu.1,hu.2.ne⟩))
  have hc:(⋃ i:Fin d,({u∈S|0<coordForm i u}∪{u∈S|coordForm i u<0})).Countable :=
    countable_iUnion (fun i=>(hpos i).union (hneg i))
  apply hc.mono
  intro u hu
  have hun:u≠0:=by intro he;simpa [he] using hS u hu
  have hex:∃ i:Fin d,coordForm i u≠0:=by
    apply Classical.byContradiction
    intro H
    push_neg at H
    apply hun
    ext i
    exact H i
  obtain ⟨i,hi⟩:=hex
  exact mem_iUnion.mpr ⟨i,(lt_or_gt_of_ne hi).elim (fun H=>Or.inr ⟨hu,H⟩)
    (fun H=>Or.inl ⟨hu,H⟩)⟩
end ActualSphere
end
end Directional

end

/-! ## Directional.BorsukBarycenter -/

@[expose] public section
namespace Directional.Borsuk
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {A:Type*}[DecidableEq A] {d:ℕ}

def barycenter (x:A→EVec d)(s:Finset A):EVec d:=(s.card:ℝ)⁻¹ • ∑ a∈s,x a
lemma barycenter_norm (x:A→EVec d)(s:Finset A){C:ℝ}(hC:0≤C)(h:∀ a∈s,‖x a‖≤C):
    ‖barycenter x s‖≤C:=by
  by_cases hs:s=∅
  · simp [hs,barycenter,hC]
  · have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rw [barycenter,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      _≤(s.card:ℝ)⁻¹*∑ a∈s,‖x a‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _≤(s.card:ℝ)⁻¹*∑ a∈s,C:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
      _=C:=by simp [Finset.sum_const,nsmul_eq_mul,←mul_assoc,hc.ne']
lemma barycenter_inner (x:A→EVec d)(s:Finset A)(hs:s.Nonempty)(v:EVec d)
    (h:∀ a∈s,⟪v,x a⟫_ℝ=1):⟪v,barycenter x s⟫_ℝ=1:=by
  have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hs
  rw [barycenter,inner_smul_right,inner_sum,Finset.sum_congr rfl h]
  simp [Finset.sum_const,nsmul_eq_mul,hc.ne']
lemma barycenter_sub (x:A→EVec d)(s:Finset A)(hs:s.Nonempty)(y:EVec d):
    barycenter x s-y=barycenter (fun a=>x a-y) s:=by
  have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hs
  rw [barycenter,barycenter,Finset.sum_sub_distrib,Finset.sum_const,smul_sub,←Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
lemma barycenter_anti (x:A→EVec d)(e:A≃A)(hx:∀a,x (e a)= -x a)(s:Finset A):
    barycenter x (faceEquiv e s)= -barycenter x s:=by
  rw [faceEquiv_apply,barycenter,barycenter,Finset.card_map,Finset.sum_map]
  simp only [Equiv.coe_toEmbedding,hx,Finset.sum_neg_distrib,smul_neg]

/-- Nested barycentres in a parent of at most d vertices contract the mesh
by exactly the usual factor 1−1/d. -/
theorem barycenter_nested_dist (x:A→EVec d) {s p q:Finset A}{δ:ℝ}
    (hd:0<d)(hδ:0≤δ)(hs:s.card≤d)(hp:p.Nonempty)(hpq:p⊆q)(hqs:q⊆s)
    (hDist:∀ a∈s,∀ b∈s,‖x a-x b‖≤δ):
    ‖barycenter x q-barycenter x p‖≤(1-(d:ℝ)⁻¹)*δ:=by
  have hq:q.Nonempty:=hp.mono hpq
  have hpc:0<(p.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hp
  have hqc:0<(q.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hq
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hPoint:∀ a∈q,‖x a-barycenter x p‖≤δ:=by
    intro a ha
    rw [←norm_neg,neg_sub,barycenter_sub x p hp (x a)]
    exact barycenter_norm _ _ hδ (fun b hb=>hDist b (hqs (hpq hb)) a (hqs ha))
  have hSum:∑ a∈p,(x a-barycenter x p)=0:=by
    rw [←show (p.card:ℝ)•barycenter (fun a=>x a-barycenter x p) p=∑ a∈p,(x a-barycenter x p) from
      by rw [barycenter,smul_smul,mul_inv_cancel₀ hpc.ne',one_smul]]
    rw [←barycenter_sub x p hp,sub_self,smul_zero]
  rw [barycenter_sub x q hq,barycenter,←Finset.sum_sdiff hpq,hSum,add_zero,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(q.card:ℝ)⁻¹)]
  have hRatio:(q.card:ℝ)⁻¹*((q\p).card:ℝ)≤1-(d:ℝ)⁻¹:=by
    have hc:((q\p).card:ℝ)≤(q.card:ℝ)-1:=by
      rw [Finset.card_sdiff_of_subset hpq,Nat.cast_sub (Finset.card_le_card hpq)]
      exact sub_le_sub_left (by exact_mod_cast Finset.card_pos.mpr hp) _
    have hqd:(q.card:ℝ)≤(d:ℝ):=by exact_mod_cast (Finset.card_le_card hqs).trans hs
    calc
      _≤(q.card:ℝ)⁻¹*((q.card:ℝ)-1):=mul_le_mul_of_nonneg_left hc (by positivity)
      _=1-(q.card:ℝ)⁻¹:=by rw [mul_sub,inv_mul_cancel₀ hqc.ne',mul_one]
      _≤1-(d:ℝ)⁻¹:=sub_le_sub_left ((inv_le_inv₀ hdR hqc).mpr hqd) _
  calc
    _≤(q.card:ℝ)⁻¹*(∑ a∈q\p,‖x a-barycenter x p‖):=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(q.card:ℝ)⁻¹*(∑ a∈q\p,δ):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha=>hPoint a (Finset.mem_sdiff.mp ha).1)) (by positivity)
    _=((q.card:ℝ)⁻¹*((q\p).card:ℝ))*δ:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_right hRatio hδ

/-- A flat simplex on the cross-polytope boundary: a common supporting
normal certifies the uniform positive distance from the origin. -/
def FaceGeom (x:A→EVec d)(δ:ℝ)(s:Finset A):Prop:=
  s.card≤d ∧ (∃ v:EVec d,‖v‖≤d ∧ (∀ a∈s,‖x a‖≤1 ∧ ⟪v,x a⟫_ℝ=1)) ∧
    (∀ a∈s,∀ b∈s,‖x a-x b‖≤δ)

theorem faceGeom_subdiv (x:A→EVec d){δ:ℝ}{s:Finset A}{T:Finset (Finset A)}
    (hd:0<d)(hδ:0≤δ)(hS:FaceGeom x δ s)(hT:FlagIn s T):
    FaceGeom (barycenter x) ((1-(d:ℝ)⁻¹)*δ) T:=by
  obtain ⟨hc,⟨v,hv,hx⟩,hDist⟩:=hS
  refine ⟨hT.1.trans_le hc,⟨v,hv,?_⟩,?_⟩
  · intro p hp
    have h:=hT.2.1 p hp
    exact ⟨barycenter_norm x p zero_le_one (fun a ha=>(hx a (h.2 ha)).1),
      barycenter_inner x p h.1 v (fun a ha=>(hx a (h.2 ha)).2)⟩
  · intro p hp q hq
    rcases hT.2.2 p hp q hq with h|h
    · rw [←norm_neg,neg_sub]
      exact barycenter_nested_dist x hd hδ hc (hT.2.1 p hp).1 h (hT.2.1 q hq).2 hDist
    · exact barycenter_nested_dist x hd hδ hc (hT.2.1 q hq).1 h (hT.2.1 p hp).2 hDist
end
end Directional.Borsuk

end

/-! ## Directional.BorsukCrossPolytope -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2300000
abbrev Label (d:ℕ):=Fin d×Bool

def flip (d:ℕ):Label d≃Label d where
  toFun a:=(a.1,!a.2)
  invFun a:=(a.1,!a.2)
  left_inv a:=by cases a; simp
  right_inv a:=by cases a; simp
@[simp] lemma flip_fst (d:ℕ)(a:Label d):(flip d a).1=a.1:=rfl
@[simp] lemma flip_snd (d:ℕ)(a:Label d):(flip d a).2=(!a.2):=rfl
@[simp] lemma flip_twice (d:ℕ)(a:Label d):flip d (flip d a)=a:=by cases a;simp [flip]
lemma flip_ne (d:ℕ)(a:Label d):flip d a≠a:=by
  intro h
  rcases a with ⟨i,b⟩
  cases b <;> simp [flip] at h

lemma admissible_label_card {d:ℕ}{s:Finset (Label d)}(hs:Admissible (flip d) s):
    s.card≤d:=by
  have hI:Set.InjOn Prod.fst (↑s:Set (Label d)):=by
    intro a ha b hb he
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    change i=j at he
    subst j
    by_cases h:a=b
    · subst b;rfl
    · have hb':(flip d (i,a))=(i,b):=by cases a <;> cases b <;> simp_all [flip]
      exact False.elim (hs (i,a) ha (hb'.symm ▸ hb))
  have hCard:=Finset.card_image_of_injOn hI
  have H:=Finset.card_le_univ (s.image Prod.fst)
  simpa [hCard] using H

def initialChain (d:ℕ):ℕ→Chain (Label d)
  | 0 =>if h:0<d then simplex {((⟨0,h⟩:Fin d),true)} else 0
  | n+1 =>if h:n+1<d then
    cone ((⟨n+1,h⟩:Fin d),true) (initialChain d n+relabel (flip d) (initialChain d n))
    else 0

lemma initial_support {d j:ℕ}(hj:j<d):
    Supported (fun s:Finset (Label d)=>s.card=j+1 ∧ Admissible (flip d) s ∧
      ∀ a∈s,a.1.val≤j) (initialChain d j):=by
  induction j with
  |zero=>
    rw [initialChain,dif_pos hj]
    apply supported_simplex
    simp only [Finset.card_singleton,zero_add,true_and]
    refine ⟨?_,?_⟩
    · intro a ha
      have he:a=((⟨0,hj⟩:Fin d),true):=Finset.mem_singleton.mp ha
      rw [he,Finset.mem_singleton]
      exact flip_ne d _
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
  |succ j ih=>
    rw [initialChain,dif_pos hj]
    have hI:=ih (by omega)
    have hBoth:Supported (fun s:Finset (Label d)=>s.card=j+1 ∧ Admissible (flip d) s ∧
        ∀ a∈s,a.1.val≤j) (initialChain d j+relabel (flip d) (initialChain d j)):=by
      refine supported_add hI (supported_relabel hI _ _ ?_)
      intro s hs
      refine ⟨by simpa using hs.1,admissible_relabel _ (flip_twice d) hs.2.1,?_⟩
      intro a ha
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
      exact hs.2.2 u hu
    refine supported_cone hBoth _ _ ?_
    intro s hs hnot
    let a:Label d:=((⟨j+1,hj⟩:Fin d),true)
    have hNew:∀ b:Label d,b.1.val=j+1→b∉s:=by
      intro b hb hn
      have H:=hs.2.2 b hn
      omega
    change (insert a s).card=j+1+1 ∧ Admissible (flip d) (insert a s) ∧
      (∀ b∈insert a s,b.1.val≤j+1)
    refine ⟨by rw [Finset.card_insert_of_notMem hnot,hs.1],?_,?_⟩
    · intro b hb hflip
      rcases Finset.mem_insert.mp hb with hb|hb
      · subst b
        rcases Finset.mem_insert.mp hflip with hEq|hmem
        · exact flip_ne d a hEq
        · exact hNew _ rfl hmem
      · rcases Finset.mem_insert.mp hflip with hEq|hmem
        · have H:=congrArg (fun b:Label d=>b.1.val) hEq
          change b.1.val=j+1 at H
          exact hNew b H hb
        · exact hs.2.1 b hb hmem
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact le_rfl
      · exact Nat.le_succ_of_le (hs.2.2 b hb)

lemma initial_boundary_zero {d:ℕ}(hd:0<d):boundary (initialChain d 0)=simplex ∅:=by
  rw [initialChain,dif_pos hd,boundary_simplex]
  simp
lemma initial_boundary_succ {d j:ℕ}(hj:j+1<d):
    boundary (initialChain d (j+1))=initialChain d j+relabel (flip d) (initialChain d j):=by
  induction j with
  |zero=>
    change boundary (initialChain d 1)=_
    rw [show initialChain d 1=cone ((⟨1,hj⟩:Fin d),true) (initialChain d 0+relabel (flip d) (initialChain d 0)) by simp only [initialChain.eq_2,dif_pos hj]]
    have h0:boundary (initialChain d 0+relabel (flip d) (initialChain d 0))=0:=by
      rw [map_add,←relabel_boundary,initial_boundary_zero (by omega),relabel_simplex]
      simp [ZModModule.add_self]
    simpa [h0] using boundary_cone ((⟨1,hj⟩:Fin d),true)
      (initialChain d 0+relabel (flip d) (initialChain d 0))
  |succ j ih=>
    rw [show initialChain d (j+1+1)=cone ((⟨j+1+1,hj⟩:Fin d),true) (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1))) by simp only [initialChain.eq_2,dif_pos hj]]
    have h0:boundary (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1)))=0:=by
      rw [map_add,←relabel_boundary,ih (by omega),map_add,relabel_involution _ (flip_twice d)]
      calc
        _=(initialChain d j+initialChain d j)+(relabel (flip d) (initialChain d j)+relabel (flip d) (initialChain d j)):=by ac_rfl
        _=0:=by rw [ZModModule.add_self,ZModModule.add_self,add_zero]
    simpa [h0] using boundary_cone ((⟨j+1+1,hj⟩:Fin d),true)
      (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1)))
theorem initial_tower {d k:ℕ}(hk:k<d):Tower (flip d) (initialChain d) k:=
  ⟨fun j hj=>supported_mono (initial_support (lt_of_le_of_lt hj hk)) (fun _ H=>⟨H.1,H.2.1⟩),
    initial_boundary_zero (by omega),fun j hj=>initial_boundary_succ (by omega)⟩
end
end Directional.Borsuk

end

/-! ## Directional.BorsukRealization -/

@[expose] public section
namespace Directional.Borsuk
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {A:Type*}[DecidableEq A] {d:ℕ}

def labelVector (a:Label d):EVec d:=EuclideanSpace.single a.1 (if a.2 then 1 else -1)
lemma labelVector_norm (a:Label d):‖labelVector a‖=1:=by
  rcases a with ⟨i,b⟩
  cases b <;> simp [labelVector,EuclideanSpace.single, PiLp.norm_single]
lemma labelVector_anti (a:Label d):labelVector (flip d a)= -labelVector a:=by
  rcases a with ⟨i,b⟩
  apply PiLp.ext
  intro j
  cases b <;> by_cases hj:j=i <;> simp [labelVector,flip,PiLp.ofLp_single,Pi.single_apply,hj]
lemma labelVector_inner_of_diff {a b:Label d}(h:a.1≠b.1):⟪labelVector a,labelVector b⟫_ℝ=0:=by
  rw [labelVector,labelVector,EuclideanSpace.inner_single_left,PiLp.ofLp_single,Pi.single_apply,if_neg h]
  simp

lemma initial_faceGeom {s:Finset (Label d)}(hs:Admissible (flip d) s):
    FaceGeom labelVector 2 s:=by
  refine ⟨admissible_label_card hs,⟨∑ a∈s,labelVector a,?_,?_⟩,?_⟩
  · calc
      _≤∑ a∈s,‖labelVector a‖:=norm_sum_le _ _
      _=(s.card:ℝ):=by simp [labelVector_norm]
      _≤d:=by exact_mod_cast admissible_label_card hs
  · intro a ha
    refine ⟨(labelVector_norm a).le,?_⟩
    rw [sum_inner,Finset.sum_eq_single a]
    · rw [real_inner_self_eq_norm_sq,labelVector_norm];norm_num
    · intro b hb hba
      apply labelVector_inner_of_diff
      intro he
      rcases a with ⟨i,ab⟩
      rcases b with ⟨j,bb⟩
      change j=i at he
      subst j
      have hflip:flip d (i,ab)=(i,bb):=by cases ab <;> cases bb <;> simp_all [flip]
      exact hs (i,ab) ha (hflip.symm ▸ hb)
    · exact fun hn=>False.elim (hn ha)
  · intro a ha b hb
    exact (norm_sub_le _ _).trans_eq (by rw [labelVector_norm,labelVector_norm];norm_num)

/-- A genuine finite centrally symmetric triangulation chain tower with
a Euclidean realization and explicit mesh. -/
structure RealizedTower (d k:ℕ)(δ:ℝ) where
  A:Type
  [decEq:DecidableEq A]
  [finite:Fintype A]
  e:A≃A
  invol:∀ a,e (e a)=a
  x:A→EVec d
  anti:∀ a,x (e a)= -x a
  H:ℕ→Chain A
  tower:Tower e H k
  geom:∀ j≤k,Supported (FaceGeom x δ) (H j)
attribute [instance] RealizedTower.decEq RealizedTower.finite

def initialRealized {d k:ℕ}(hk:k<d):RealizedTower d k 2 where
  A:=Label d
  e:=flip d
  invol:=flip_twice d
  x:=labelVector
  anti:=labelVector_anti
  H:=initialChain d
  tower:=initial_tower hk
  geom:=fun j hj=>supported_mono ((initial_tower hk).1 j hj) (fun _ H=>initial_faceGeom H.2)

/-- An admissible simplex gives admissible nonempty nested faces: a
face and its antipodal copy have equal cardinalities, and hence nested
copies would be equal, contradicting the original admissibility. -/
lemma flag_admissible (e:A≃A){s:Finset A}{T:Finset (Finset A)}
    (hs:Admissible e s)(hT:FlagIn s T):
    Admissible (faceEquiv e) T:=by
  intro a ha hna
  have h0:Admissible e a:=admissible_mono _ hs (hT.2.1 a ha).2
  have hCard:(a.map e.toEmbedding).card=a.card:=Finset.card_map _
  have he:a.map e.toEmbedding=a:=by
    rcases hT.2.2 a ha (faceEquiv e a) hna with H|H
    · exact (Finset.eq_of_subset_of_card_le H (by simpa using hCard.le)).symm
    · exact Finset.eq_of_subset_of_card_le H (by simpa using hCard.ge)
  exact admissible_not_fixed e h0 (hT.2.1 a ha).1 he

def subdivRealized {d k:ℕ}{δ:ℝ}(hd:0<d)(hδ:0≤δ)(M:RealizedTower d k δ):
    RealizedTower d k ((1-(d:ℝ)⁻¹)*δ) where
  A:=Finset M.A
  e:=faceEquiv M.e
  invol:=faceEquiv_involution M.e M.invol
  x:=barycenter M.x
  anti:=barycenter_anti M.x M.e M.anti
  H:=fun j=>subdivide (M.H j)
  tower:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      refine supported_extend subdivSimplex (M.tower.1 j hj) ?_
      intro s hs
      exact supported_mono (subdivSimplex_support s) (fun T hT=>⟨hT.1.trans hs.1,flag_admissible M.e hs.2 hT⟩)
    · rw [subdivide_boundary,M.tower.2.1,subdivide_simplex,subdivSimplex_empty]
    · intro j hj
      rw [subdivide_boundary,M.tower.2.2 j hj,map_add,←subdiv_relabel]
  geom:=fun j hj=>supported_extend subdivSimplex (M.geom j hj) (fun s hs=>
    supported_mono (subdivSimplex_support s) (fun _ hT=>faceGeom_subdiv M.x hd hδ hs hT))

theorem arbitrarily_fine_realized {d k:ℕ}(hk:k<d){ε:ℝ}(hε:0<ε):
    ∃ δ:ℝ,δ<ε ∧ Nonempty (RealizedTower d k δ):=by
  let q:ℝ:=1-(d:ℝ)⁻¹
  have hd:0<d:=by omega
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hd1:1≤(d:ℝ):=by exact_mod_cast hd
  have hq:0≤q:=sub_nonneg.mpr (inv_le_one_of_one_le₀ hd1)
  have hq1:q<1:=sub_lt_self _ (inv_pos.mpr hdR)
  have H:∀ n:ℕ,Nonempty (RealizedTower d k (q^n*2)):=by
    intro n
    induction n with
    |zero=>simpa using (show Nonempty (RealizedTower d k 2) from ⟨initialRealized hk⟩)
    |succ n ih=>
      obtain ⟨M⟩:=ih
      have hD:0≤q^n*2:=by positivity
      have M':RealizedTower d k (q*(q^n*2)):=subdivRealized hd hD M
      rw [show q^(n+1)*2=q*(q^n*2) by rw [pow_succ];ring]
      exact ⟨M'⟩
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (by linarith:0<ε/2) hq1
  exact ⟨q^n*2,by linarith,H n⟩
end
end Directional.Borsuk

end

/-! ## Directional.BorsukSimplicialMap -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

/-- The induced simplicial chain map kills a collapsed simplex. -/
def simplexImage (f:A→B)(s:Finset A):Chain B:=
  if Set.InjOn f (↑s:Set A) then simplex (s.image f) else 0
def labelChain (f:A→B):Chain A→ₗ[F₂]Chain B:=extendChain (simplexImage f)
@[simp] lemma labelChain_simplex (f:A→B)(s:Finset A):
    labelChain f (simplex s)=simplexImage f s:=extendChain_simplex _ _

lemma erase_image_of_injOn (f:A→B)(s:Finset A)(h:Set.InjOn f (↑s:Set A)) (a:A)(ha:a∈s):
    (s.erase a).image f=(s.image f).erase (f a):=by
  ext b
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨v,⟨hne,hv⟩,rfl⟩
    exact ⟨fun he=>hne (h hv ha he),⟨v,hv,rfl⟩⟩
  · rintro ⟨hne,⟨v,hv,rfl⟩⟩
    exact ⟨v,⟨fun he=>hne (congrArg f he),hv⟩,rfl⟩

lemma erase_same_image (f:A→B)(s:Finset A){a b:A}(ha:a∈s)(hb:b∈s)(hab:a≠b)(he:f a=f b):
    (s.erase a).image f=(s.erase b).image f:=by
  ext z
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨v,⟨hvne,hv⟩,rfl⟩
    by_cases h:v=b
    · subst v;exact ⟨a,⟨hab,ha⟩,he⟩
    · exact ⟨v,⟨h,hv⟩,rfl⟩
  · rintro ⟨v,⟨hvne,hv⟩,rfl⟩
    by_cases h:v=a
    · subst v;exact ⟨b,⟨Ne.symm hab,hb⟩,he.symm⟩
    · exact ⟨v,⟨h,hv⟩,rfl⟩
lemma erase_same_injective (f:A→B)(s:Finset A){a b:A}(ha:a∈s)(hb:b∈s)(hab:a≠b)(he:f a=f b):
    Set.InjOn f (↑(s.erase a):Set A) ↔ Set.InjOn f (↑(s.erase b):Set A):=by
  rw [←Finset.card_image_iff,←Finset.card_image_iff,erase_same_image f s ha hb hab he,
    Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hb]

theorem label_boundary_simplex (f:A→B)(s:Finset A):
    boundary (labelChain f (simplex s))=labelChain f (boundary (simplex s)):=by
  classical
  simp only [labelChain_simplex,boundary_simplex,map_sum]
  unfold simplexImage
  by_cases h:Set.InjOn f (↑s:Set A)
  · rw [if_pos h,boundary_simplex]
    have hG:∀ a∈s,Set.InjOn f (↑(s.erase a):Set A):=
      fun a _=>h.mono (Finset.erase_subset _ _)
    have hEq:∀ a∈s,(if Set.InjOn f (↑(s.erase a):Set A) then simplex ((s.erase a).image f) else 0)=
        simplex ((s.image f).erase (f a)):=by
      intro a ha
      rw [if_pos (hG a ha),erase_image_of_injOn f s h a ha]
    rw [Finset.sum_congr rfl hEq,Finset.sum_image h]
  · rw [if_neg h,map_zero]
    unfold Set.InjOn at h
    push_neg at h
    obtain ⟨a,ha,b,hb,he,hab⟩:=h
    have ha':a∈s:=ha
    have hb':b∈s.erase a:=Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
    let G: A→Chain B :=fun c=>if Set.InjOn f (↑(s.erase c):Set A)
      then simplex ((s.erase c).image f) else 0
    change 0=∑ c∈s,G c
    rw [←Finset.sum_erase_add _ _ ha',←Finset.sum_erase_add _ _ hb']
    have hzero:∑ c∈(s.erase a).erase b,G c=0:=by
      apply Finset.sum_eq_zero
      intro c hc
      have hc0:=Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)
      have hc1:=Finset.mem_erase.mp hc
      have hn:¬Set.InjOn f (↑(s.erase c):Set A):=by
        intro H
        exact hab (H (Finset.mem_erase.mpr ⟨Ne.symm hc0.1,ha⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hc1.1,hb⟩) he)
      change (if Set.InjOn f (↑(s.erase c):Set A) then simplex ((s.erase c).image f) else 0)=0
      rw [if_neg hn]
    have hEq:G a=G b:=by
      unfold G
      by_cases hh:Set.InjOn f (↑(s.erase a):Set A)
      · rw [if_pos hh,if_pos ((erase_same_injective f s ha hb hab he).mp hh),erase_same_image f s ha hb hab he]
      · rw [if_neg hh,if_neg (fun H=>hh ((erase_same_injective f s ha hb hab he).mpr H))]
    rw [hzero,zero_add,hEq,ZModModule.add_self]

theorem label_boundary (f:A→B)(c:Chain A):boundary (labelChain f c)=labelChain f (boundary c):=by
  have h:boundary.comp (labelChain f)=(labelChain f).comp boundary:=
    chainMap_ext (fun s=>label_boundary_simplex f s)
  exact LinearMap.congr_fun h c

lemma label_relabel_simplex (f:A→B)(e:A≃A)(g:B≃B)(s:Finset A)
    (hf:∀ a∈s,f (e a)=g (f a)):
    labelChain f (relabel e (simplex s))=relabel g (labelChain f (simplex s)):=by
  classical
  simp only [relabel_simplex,labelChain_simplex,simplexImage]
  have hInj:Set.InjOn f (↑(s.map e.toEmbedding):Set A)↔Set.InjOn f (↑s:Set A):=by
    constructor
    · intro h a ha b hb hab
      apply e.injective
      apply h (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
      change f (e a)=f (e b)
      rw [hf a ha,hf b hb,hab]
    · intro h a ha b hb hab
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
      apply congrArg e
      apply h hu hv
      apply g.injective
      rw [←hf u hu,←hf v hv]
      exact hab
  by_cases h:Set.InjOn f (↑s:Set A)
  · rw [if_pos (hInj.mpr h),if_pos h,relabel_simplex]
    congr 1
    ext z
    simp only [Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨a,⟨u,hu,rfl⟩,he⟩
      exact ⟨f u,⟨u,hu,rfl⟩,(hf u hu).symm.trans he⟩
    · rintro ⟨v,⟨u,hu,rfl⟩,he⟩
      exact ⟨e u,⟨u,hu,rfl⟩,(hf u hu).trans he⟩
  · rw [if_neg (fun H=>h (hInj.mp H)),if_neg h,map_zero]
lemma label_relabel (f:A→B)(e:A≃A)(g:B≃B){c:Chain A}
    (hf:∀ s∈c.support,∀a∈s,f (e a)=g (f a)):
    labelChain f (relabel e c)=relabel g (labelChain f c):=by
  have h0:(∑ s∈c.support,c s•simplex s)=c:=by
    calc
      _=c.sum (fun s a=>Finsupp.single s a):=by
        unfold Finsupp.sum
        apply Finset.sum_congr rfl
        intro s hs
        rw [simplex,Finsupp.smul_single_one]
      _=c:=Finsupp.sum_single c
  nth_rewrite 1 2 [←h0]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [label_relabel_simplex f e g s (hf s hs)]
end
end Directional.Borsuk

end

/-! ## Directional.BorsukLabelObstruction -/

@[expose] public section
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {A:Type*}[DecidableEq A][Fintype A] {k:ℕ}

/-- Push the hemisphere tower into a k-colour noncomplementary signed
label complex. The top degree cannot occur there. -/
theorem no_small_odd_labels (e:A≃A)(he:∀ a,e (e a)=a)
    (H:ℕ→Chain A)(hT:Tower e H k)(f:A→Label k)
    (hAnti:∀ j≤k,∀s∈(H j).support,∀a∈s,f (e a)=flip k (f a))
    (hAdm:∀j≤k,∀s∈(H j).support,Admissible (flip k) (s.image f)):False:=by
  classical
  let G:ℕ→Chain (Label k):=fun j=>labelChain f (H j)
  have hG:Tower (flip k) G k:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      change Supported _ (extendChain (simplexImage f) (H j))
      refine supported_extend _
        (show Supported (fun s=>s.card=j+1 ∧ Admissible (flip k) (s.image f)) (H j) from
          fun s hs=>⟨(hT.1 j hj s hs).1,hAdm j hj s hs⟩) ?_
      intro s hs
      unfold simplexImage
      split_ifs with hh
      · exact supported_simplex ⟨(Finset.card_image_of_injOn hh).trans hs.1,hs.2⟩
      · exact supported_zero _
    · dsimp [G]
      rw [label_boundary,hT.2.1,labelChain_simplex]
      simp [simplexImage,Set.InjOn]
    · intro j hj
      dsimp [G]
      rw [label_boundary,hT.2.2 j hj,map_add,label_relabel f e (flip k) (hAnti j (by omega))]
  have hTop:G k=0:=supported_eq_zero (hG.1 k le_rfl) (fun s hs=>by
    have Hc:=admissible_label_card hs.2
    omega)
  apply tower_top_not_invariant (flip k) (flip_twice k) hG
  rw [hTop,map_zero]

/-- Select the least coordinate for which the absolute score is at least c.
The choice is invariant under negating all scores. -/
def eligible (c:ℝ)(v:Fin k→ℝ):Finset (Fin k):=Finset.univ.filter (fun i=>c≤|v i|)
def scoreIndex (hk:0<k)(c:ℝ)(v:Fin k→ℝ):Fin k:=
  if h:(eligible c v).Nonempty then (eligible c v).min' h else ⟨0,hk⟩
def scoreLabel (hk:0<k)(c:ℝ)(v:Fin k→ℝ):Label k:=
  (scoreIndex hk c v,decide (0<v (scoreIndex hk c v)))
lemma eligible_neg (c:ℝ)(v:Fin k→ℝ):eligible c (-v)=eligible c v:=by
  ext i
  simp [eligible]
lemma scoreIndex_neg (hk:0<k)(c:ℝ)(v:Fin k→ℝ):
    scoreIndex hk c (-v)=scoreIndex hk c v:=by
  unfold scoreIndex
  by_cases h:(eligible c v).Nonempty
  · have H:(eligible c (-v)).Nonempty:=by rwa [eligible_neg]
    rw [dif_pos H,dif_pos h]
    apply le_antisymm
    · apply Finset.min'_le
      rw [eligible_neg]
      exact Finset.min'_mem _ _
    · apply Finset.min'_le
      rw [←eligible_neg c v]
      exact Finset.min'_mem _ _
  · have H:¬(eligible c (-v)).Nonempty:=by rwa [eligible_neg]
    rw [dif_neg H,dif_neg h]
lemma scoreIndex_good (hk:0<k){c:ℝ}(v:Fin k→ℝ)(h:(eligible c v).Nonempty):
    c≤|v (scoreIndex hk c v)|:=by
  rw [scoreIndex,dif_pos h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
lemma eligible_nonempty (hk:0<k){c:ℝ}(hc:0<c)(v:Fin k→ℝ)(h: c<‖v‖):
    (eligible c v).Nonempty:=by
  by_contra hn
  have he:‖v‖≤c:=(pi_norm_le_iff_of_nonneg hc.le).mpr (fun i=>by
    rw [Real.norm_eq_abs]
    by_contra HH
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lt_of_not_ge HH).le⟩⟩)
  exact (not_lt_of_ge he) h
lemma scoreLabel_anti (hk:0<k){c:ℝ}(hc:0<c)(v:Fin k→ℝ)(h:(eligible c v).Nonempty):
    scoreLabel hk c (-v)=flip k (scoreLabel hk c v):=by
  have hgood:=scoreIndex_good hk v h
  have h0:v (scoreIndex hk c v)≠0:=by intro hz;rw [hz,abs_zero] at hgood;linarith
  unfold scoreLabel
  rw [scoreIndex_neg]
  congr 1
  change decide (0< -v (scoreIndex hk c v))= !(decide (0<v (scoreIndex hk c v)))
  rcases lt_or_gt_of_ne h0 with hneg|hpos
  · simp [hneg,not_lt_of_ge hneg.le]
  · simp [hpos,not_lt_of_ge hpos.le]
lemma scoreLabel_no_opposite (hk:0<k){c:ℝ}(hc:0<c)(v w:Fin k→ℝ)
    (hv:(eligible c v).Nonempty)(hw:(eligible c w).Nonempty)(hD:‖v-w‖<c):
    flip k (scoreLabel hk c v)≠scoreLabel hk c w:=by
  intro h
  have hI:scoreIndex hk c v=scoreIndex hk c w:=congrArg Prod.fst h
  have hV:=scoreIndex_good hk v hv
  have hW:=scoreIndex_good hk w hw
  rw [←hI] at hW
  have hDist:|v (scoreIndex hk c v)-w (scoreIndex hk c v)|<c:=by
    have H:=((pi_norm_le_iff_of_nonneg (norm_nonneg (v-w))).mp le_rfl) (scoreIndex hk c v)
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs,Pi.sub_apply] using H) hD
  have hSign:=congrArg Prod.snd h
  change (!(decide (0<v (scoreIndex hk c v)))) = decide (0<w (scoreIndex hk c w)) at hSign
  rw [←hI] at hSign
  by_cases hVp:0<v (scoreIndex hk c v)
  · have hWn:¬0<w (scoreIndex hk c v):=by simpa [hVp] using hSign.symm
    rw [abs_of_nonneg hVp.le] at hV
    rw [abs_of_nonpos (le_of_not_gt hWn)] at hW
    exact (not_lt_of_ge (by rw [abs_of_nonneg (by linarith)];linarith : c≤|v (scoreIndex hk c v)-w (scoreIndex hk c v)|)) hDist
  · have hWp:0<w (scoreIndex hk c v):=by simpa [hVp] using hSign.symm
    rw [abs_of_nonpos (le_of_not_gt hVp)] at hV
    rw [abs_of_nonneg hWp.le] at hW
    exact (not_lt_of_ge (by rw [abs_of_nonpos (by linarith)];linarith : c≤|v (scoreIndex hk c v)-w (scoreIndex hk c v)|)) hDist
end
end Directional.Borsuk

end

/-! ## Directional.BoxFourier -/

@[expose] public section

namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000
local instance : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp⟩

def cube1D (R:ℝ):Set ℝ := Ioo (-R) R

lemma cube1D_mass {R:ℝ} (hR:0<R):volume (cube1D R)=ENNReal.ofReal (2*R):=by
  unfold cube1D
  rw [Real.volume_Ioo]
  congr 1
  ring

/-- True normalized Lebesgue probability on the real interval (-R,R).
For nonpositive R the arbitrary probability extension is irrelevant at
atTop. -/
def boxCoordinate (R:ℝ):Measure ℝ :=
  if 0<R then (volume (cube1D R))⁻¹ • volume.restrict (cube1D R) else Measure.dirac 0

instance boxCoordinate_probability (R:ℝ):IsProbabilityMeasure (boxCoordinate R):=by
  classical
  unfold boxCoordinate
  split_ifs with hR
  · refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel]
    · rw [cube1D_mass hR];exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · rw [cube1D_mass hR];exact ENNReal.ofReal_ne_top
  · infer_instance

def actualBox (d:ℕ) (R:ℝ) : Set (Fin d→ℝ) :=
  Set.pi univ (fun _=>cube1D R)

def boxLaw (d:ℕ) (R:ℝ):Measure (Fin d→ℝ):=
  Measure.pi (fun _=>boxCoordinate R)

instance boxLaw_probability (d:ℕ)(R:ℝ):IsProbabilityMeasure (boxLaw d R):=by
  unfold boxLaw
  infer_instance

lemma actualBox_volume {d:ℕ} {R:ℝ} (hR:0<R):
    volume (actualBox d R)=ENNReal.ofReal (2*R)^d:=by
  unfold actualBox
  rw [volume_pi,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,cube1D_mass hR]

theorem actualBoxLaw_eq {d:ℕ} {R:ℝ} (hR:0<R):
    boxLaw d R=(volume (actualBox d R))⁻¹ • volume.restrict (actualBox d R):=by
  unfold boxLaw boxCoordinate
  rw [if_pos hR,actualBox_volume hR,volume_pi,actualBox,Measure.restrict_pi_pi]
  letI : IsProbabilityMeasure ((volume (cube1D R))⁻¹ • volume.restrict (cube1D R)) := by
    simpa [boxCoordinate,hR] using boxCoordinate_probability R
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,cube1D_mass hR,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.inv_pow]

def osc (a t:ℝ):ℂ := Complex.exp ((a*t:ℝ)*Complex.I)

lemma osc_norm (a t:ℝ):‖osc a t‖=1:=by
  simp [osc,Complex.norm_exp,Complex.mul_re]

def boxAvgOsc (a R:ℝ):ℂ := ∫ t,osc a t ∂boxCoordinate R

lemma boxAvgOsc_norm (a R:ℝ):‖boxAvgOsc a R‖≤1:=by
  unfold boxAvgOsc
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _=>le_of_eq (osc_norm _ _))).trans_eq
    (by simp [measureReal_def])

lemma boxAvgOsc_zero (R:ℝ):boxAvgOsc 0 R=1:=by
  simp [boxAvgOsc,osc]

/-- Exact one-dimensional Fourier integral, actual normalized Lebesgue
not an assumed oscillatory estimate. -/
lemma boxAvgOsc_formula {a R:ℝ} (ha:a≠0) (hR:0<R):
    boxAvgOsc a R=(Real.sin (R*a)/(R*a):ℝ):=by
  unfold boxAvgOsc boxCoordinate
  rw [if_pos hR,integral_smul_measure,cube1D_mass hR]
  unfold cube1D
  rw [←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by linarith : -R≤R)]
  simp only [osc,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (show 0≤2*R by positivity),Complex.real_smul]
  change _=_
  have H:(∫ t in -R..R,Complex.exp ((a*t:ℝ)*Complex.I))=
    (a:ℂ)⁻¹*(∫ t in -(R*a)..R*a,Complex.exp ((t:ℝ)*Complex.I)):=by
    rw [intervalIntegral.integral_comp_mul_left (f:=fun t:ℝ=>Complex.exp ((t:ℝ)*Complex.I)) ha]
    simp only [Complex.real_smul,Complex.ofReal_inv]
    congr 2 <;> ring
  rw [H,integral_exp_mul_I_eq_sin]
  push_cast
  field_simp [ha,hR.ne'] <;> ring

theorem actual_boxAvgOsc_tendsto {a:ℝ} (ha:a≠0):
    Tendsto (boxAvgOsc a) atTop (𝓝 0):=by
  apply (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have h0:Tendsto (fun R:ℝ=>(1/|a|)/R) atTop (𝓝 0):=by
    have H:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using H.const_mul (1/|a|)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun R=>norm_nonneg _)) ?_ h0
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [boxAvgOsc_formula ha hR,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hR]
  have hden:0<R*|a|:=mul_pos hR (abs_pos.mpr ha)
  calc _≤1/(R*|a|):=div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden.le
       _=_:=by field_simp [hR.ne',abs_ne_zero.mpr ha] <;> ring

def phaseLinearMap {I:Type*} [Fintype I] {d:ℕ} (a:I→ℝ) (ξ:I→Fin d→ℝ)
    (x:ℝ) (y:Fin d→ℝ) : UnitAddTorus I :=
    fun v=>((a v*x+∑ j,ξ v j*y j:ℝ):UnitAddCircle)

lemma phaseLinearMap_continuous {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x:ℝ):Continuous (phaseLinearMap a ξ x):=by
  apply continuous_pi
  intro v
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    (continuous_const.add (continuous_finsetSum _ fun j _=>continuous_const.mul (continuous_apply j)))

def phasePush {I:Type*} [Fintype I] {d:ℕ} (a:I→ℝ) (ξ:I→Fin d→ℝ) (x R:ℝ):
    ProbabilityMeasure (UnitAddTorus I):=
  ⟨(boxLaw d R).map (phaseLinearMap a ξ x), by infer_instance⟩

def torusHaar {I:Type*} [Fintype I] : ProbabilityMeasure (UnitAddTorus I):=
  ⟨Measure.pi (fun _=>(volume:Measure UnitAddCircle)),by infer_instance⟩

lemma phaseFourier_point {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x:ℝ) (k:I→ℤ) (y:Fin d→ℝ):
    UnitAddTorus.mFourier k (phaseLinearMap a ξ x y)=
      osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x *
      ∏ j,osc (2*Real.pi*∑ v,(k v:ℝ)*ξ v j) (y j):=by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,phaseLinearMap,UnitAddCircle,
    fourier_coe_apply,Complex.ofReal_one,div_one,osc]
  rw [←Complex.exp_sum,←Complex.exp_sum,←Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro v hv
    ring

/-- Actual product Fourier integral of the true pushed-forward
Lebesgue cube law. The oscillatory factors are exact. -/
theorem actual_phaseFourier_average {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (x R:ℝ) (k:I→ℤ):
    (∫ U,UnitAddTorus.mFourier k U ∂(phasePush a ξ x R).toMeasure)=
      osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x *
      ∏ j,boxAvgOsc (2*Real.pi*∑ v,(k v:ℝ)*ξ v j) R:=by
  change (∫ U,UnitAddTorus.mFourier k U ∂(boxLaw d R).map (phaseLinearMap a ξ x))=_
  rw [integral_map (phaseLinearMap_continuous a ξ x).aemeasurable
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable]
  simp_rw [phaseFourier_point]
  rw [integral_const_mul]
  unfold boxLaw boxAvgOsc
  rw [integral_fintype_prod_eq_prod]

end
end Directional

end
