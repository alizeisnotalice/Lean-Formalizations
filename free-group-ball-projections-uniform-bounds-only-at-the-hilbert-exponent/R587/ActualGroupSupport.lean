module
public import R587.ActualGroupComplexTrace
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder InnerProductSpace Pointwise

variable {Γ:Type*}[Group Γ][DecidableEq Γ]

def groupColumnSupported (A:GroupVNType Γ)(S:Set Γ):Prop:=
  ∀g∉S,((A:GroupOp Γ) deltaIdentity) g=0

theorem groupVN_product_coeff (A B:GroupVNType Γ)(t:Γ):
    ((A*B:GroupVNType Γ):GroupOp Γ) deltaIdentity t =
      ∑' g:Γ,((A:GroupOp Γ) deltaIdentity) (t*g⁻¹)*((B:GroupOp Γ) deltaIdentity) g:=by
  calc
    _=⟪deltaAt t,(A:GroupOp Γ) ((B:GroupOp Γ) deltaIdentity)⟫_ℂ:=by
      simp [deltaAt,lp.inner_single_left,RCLike.inner_apply]
    _=⟪star (A:GroupOp Γ) (deltaAt t),(B:GroupOp Γ) deltaIdentity⟫_ℂ:=
      (ContinuousLinearMap.adjoint_inner_left (A:GroupOp Γ) ((B:GroupOp Γ) deltaIdentity) (deltaAt t)).symm
    _=_:=by
      rw [lp.inner_eq_tsum]
      apply tsum_congr
      intro g
      rw [groupVN_column (star (A:GroupOp Γ)) ((groupVN Γ).toStarSubalgebra.star_mem' A.property),
        groupVN_adjoint_coeff _ A.property]
      simp [RCLike.inner_apply,mul_inv_rev,mul_comm]

theorem groupColumnSupported_mono {A:GroupVNType Γ}{S T:Set Γ}(hA:groupColumnSupported A S)(hST:S⊆T):
    groupColumnSupported A T:=fun g hg=>hA g (fun h=>hg (hST h))

theorem groupColumnSupported_mul {A B:GroupVNType Γ}{S T:Set Γ}
    (ha:groupColumnSupported A S)(hb:groupColumnSupported B T):
    groupColumnSupported (A*B) (S*T):=by
  intro g hg
  rw [groupVN_product_coeff]
  suffices he:∀x:Γ,((A:GroupOp Γ) deltaIdentity) (g*x⁻¹)*((B:GroupOp Γ) deltaIdentity) x=0 by
    simp only [he,tsum_zero]
  intro x
  by_cases hx:x∈T
  · have hS:g*x⁻¹∉S:=by
      intro h
      apply hg
      exact ⟨g*x⁻¹,h,x,hx,by group⟩
    rw [ha _ hS,zero_mul]
  · rw [hb x hx,mul_zero]

theorem groupColumnSupported_star {A:GroupVNType Γ}{H:Subgroup Γ}
    (hA:groupColumnSupported A (H:Set Γ)):groupColumnSupported (star A) (H:Set Γ):=by
  intro g hg
  change (star (A:GroupOp Γ) deltaIdentity) g=0
  rw [groupVN_adjoint_coeff _ A.property]
  have hh:g⁻¹∉H:=by simpa using hg
  rw [hA _ hh,star_zero]

theorem groupColumnSupported_one :groupColumnSupported (1:GroupVNType Γ) {1}:=by
  intro g hg
  change (deltaIdentity:GroupHilbert Γ) g=0
  exact lp.single_apply_ne _ _ _ (by simpa using hg)

def groupSupportedAlgebra (H:Subgroup Γ):StarSubalgebra ℂ (GroupVNType Γ) where
  carrier:={A|groupColumnSupported A (H:Set Γ)}
  mul_mem':=by
    intro A B ha hb
    exact groupColumnSupported_mono (groupColumnSupported_mul ha hb) (by rintro _ ⟨a,ha,b,hb,rfl⟩;exact H.mul_mem ha hb)
  one_mem':=groupColumnSupported_mono groupColumnSupported_one (by simpa)
  add_mem':=by
    intro A B ha hb g hg
    change ((A:GroupOp Γ) deltaIdentity) g+((B:GroupOp Γ) deltaIdentity) g=0
    rw [ha g hg,hb g hg,add_zero]
  zero_mem':=fun g hg=>rfl
  algebraMap_mem':=by
    intro z g hg
    rw [Algebra.algebraMap_eq_smul_one]
    change z*(deltaIdentity:GroupHilbert Γ) g=0
    have hne:g≠1:=fun h=>hg (h.symm ▸ H.one_mem)
    rw [show (deltaIdentity:GroupHilbert Γ) g=0 from lp.single_apply_ne _ _ _ hne,mul_zero]
  star_mem':=fun ha=>groupColumnSupported_star ha

theorem groupSupported_centered (H:Subgroup Γ)(A:GroupVNType Γ)(hA:A∈groupSupportedAlgebra H)
    (hz:groupVNTraceCLM A=0):groupColumnSupported A ((H:Set Γ)\{1}):=by
  change groupColumnSupported A (H:Set Γ) at hA
  intro g hg
  by_cases he:g=1
  · subst g
    rwa [groupVNTraceCLM_apply,groupVectorTrace_eq_coeff] at hz
  · exact hA g (fun hh=>hg ⟨hh,by simpa using he⟩)

/-- Products of arbitrary countably supported group-VN factors have
support in the actual product of their coefficient supports. -/
def supportTuples (S:List (Set Γ)):Set Γ:=
  (S.foldr (fun H T=>H*T) {1})

theorem groupSupport_list_prod (L:List ((GroupVNType Γ)×Set Γ))
    (h:∀a∈L,groupColumnSupported a.1 a.2):
    groupColumnSupported ((L.map Prod.fst).prod) (supportTuples (L.map Prod.snd)):=by
  induction L with
  | nil=>exact groupColumnSupported_one
  | cons a L ih=>
    exact groupColumnSupported_mul (h a (by simp)) (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

/-- Literal subgroup freeness: a nonempty product of nonidentity elements
from consecutively distinct factors never equals the identity. -/
def GroupFreeSubgroups (H:ℕ→Subgroup Γ):Prop:=
  ∀w:List (ℕ×Γ),w≠[]→(∀a∈w,a.2∈H a.1 ∧ a.2≠1)→
    w.IsChain (fun a b=>a.1≠b.1)→(w.map Prod.snd).prod≠1

theorem groupSupportTuples_decode (H:ℕ→Subgroup Γ)(L:List ℕ){g:Γ}
    (hg:g∈supportTuples (L.map (fun i=>(H i:Set Γ)\{1}))):
    ∃w:List (ℕ×Γ),w.map Prod.fst=L∧(∀a∈w,a.2∈H a.1∧a.2≠1)∧(w.map Prod.snd).prod=g:=by
  induction L generalizing g with
  | nil=>
    have he:g=1:=by simpa [supportTuples] using hg
    exact ⟨[],rfl,by simp,he.symm⟩
  | cons i L ih=>
    obtain ⟨a,ha,b,hb,rfl⟩:=hg
    obtain ⟨w,hw,hmem,hprod⟩:=ih hb
    refine ⟨(i,a)::w,by simp [hw],?_,by simp [hprod]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨ha.1,by simpa using ha.2⟩
    · exact hmem x hx

theorem groupSupportedAlgebra_free (H:ℕ→Subgroup Γ)(hH:GroupFreeSubgroups H):
    FreeFamily (groupVNComplexTrace (Γ:=Γ)) (fun i=>groupSupportedAlgebra (H i)):=by
  intro w hne hw
  let L:List ((GroupVNType Γ)×Set Γ):=w.map (fun a=>(a.2,(H a.1:Set Γ)\{1}))
  have hL:∀ a∈L,groupColumnSupported a.1 a.2:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact groupSupported_centered _ _ (hw.1 b hb).1 (hw.1 b hb).2
  have hs:=groupSupport_list_prod L hL
  dsimp [L] at hs
  simp only [List.map_map,Function.comp_def] at hs
  have hs' :groupColumnSupported (freeWordValue w) (supportTuples ((w.map Prod.fst).map (fun i=>(H i:Set Γ)\{1}))) := by
    simpa only [List.map_map,Function.comp_def,freeWordValue] using hs
  have hn:(1:Γ)∉supportTuples ((w.map Prod.fst).map (fun i=>(H i:Set Γ)\{1})):=by
    intro ht
    obtain ⟨v,hv,hmem,hprod⟩:=groupSupportTuples_decode H _ ht
    have hne':v≠[]:=by
      intro he
      rw [he,List.map_nil] at hv
      exact hne (List.map_eq_nil_iff.mp hv.symm)
    have hc:(v.map Prod.fst).IsChain (·≠·):=by
      rw [hv]
      exact (List.isChain_map Prod.fst).mpr hw.2
    exact hH v hne' hmem ((List.isChain_map Prod.fst).mp hc) hprod
  change groupVNTraceCLM (freeWordValue w)=0
  rw [groupVNTraceCLM_apply,groupVectorTrace_eq_coeff]
  exact hs' 1 hn

end R587
