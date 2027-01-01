module
public import R587.ActualFreeFamilyWords
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeEarlierWord_append_current_chain (n:ℕ){w:List (ℕ×A)}{h:A}
    (hw:w.IsChain (fun a b=>a.1≠b.1))(hi:∀x∈w,x.1<n):
    (w++[(n,h)]).IsChain (fun a b=>a.1≠b.1):=by
  induction w with
  | nil=>simp
  | cons a w ih=>
    cases w with
    | nil=>exact List.isChain_pair.mpr (ne_of_lt (hi a (by simp)))
    | cons b w=>
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hw).1,
        ih (List.isChain_cons_cons.mp hw).2 (fun x hx=>hi x (List.mem_cons_of_mem _ hx))⟩

theorem freeEarlierWord_current_cons_chain (n:ℕ){w:List (ℕ×A)}{h:A}
    (hw:w.IsChain (fun a b=>a.1≠b.1))(hi:∀x∈w,x.1<n):
    ((n,h)::w).IsChain (fun a b=>a.1≠b.1):=by
  cases w with
  | nil=>simp
  | cons b w=>exact List.isChain_cons_cons.mpr ⟨ne_of_gt (hi b (by simp)),hw⟩

theorem freeEarlierWord_trace_mul_current (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {w:List (ℕ×A)}(hw:freeEarlierWord τ F n w):
    τ.complexTrace (freeWordValue w*h)=0:=by
  have H:freeReducedWord τ F (w++[(n,h)]):=by
    refine ⟨?_,freeEarlierWord_append_current_chain n hw.1.2 hw.2⟩
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hw.1.1 x hx
    · have he:x=(n,h):=List.mem_singleton.mp hx
      rw [he];exact ⟨hh,hz⟩
  have ht:=hf (w++[(n,h)]) (by simp) H
  rw [freeWordValue_append] at ht
  simpa [freeWordValue] using ht

theorem freeEarlierSpan_trace_mul_current (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {a:A}(ha:a∈freeEarlierSpan τ F n):
    τ.complexTrace (a*h)=0:=by
  change a∈Submodule.span ℂ (freeEarlierWordValues τ F n) at ha
  induction ha using Submodule.span_induction with
  | mem x hx=>obtain ⟨w,hw,rfl⟩:=hx;exact freeEarlierWord_trace_mul_current τ F hf hh hz hw
  | zero=>simp
  | add x y hx hy ihx ihy=>simp [add_mul,ihx,ihy]
  | smul c x hx ih=>simp [smul_mul_assoc,ih]

theorem freeEarlierAlgebra_trace_mul_current (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {a:A}(ha:a∈freeEarlierAlgebra F n):
    τ.complexTrace (a*h)=0:=by
  have hc:IsClosed {a:A|τ.complexTrace (a*h)=0}:=
    isClosed_eq (τ.complexTrace.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  exact closure_minimal (fun _ hx=>freeEarlierSpan_trace_mul_current τ F hf hh hz hx) hc
    (freeEarlierAlgebra_subset_span_closure τ F n ha)

theorem freeEarlierWord_trace_four (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {v w:List (ℕ×A)}(hv:freeEarlierWord τ F n v)(hw:freeEarlierWord τ F n w):
    τ.complexTrace (freeWordValue v*h*freeWordValue w*h)=
      τ.complexTrace (freeWordValue v)*τ.complexTrace (freeWordValue w)*τ.complexTrace (h*h):=by
  by_cases hW:w=[]
  · subst w
    simp only [freeWordValue,List.map_nil,List.prod_nil,τ.normalized,mul_one]
    let h₀:=complexTraceCenter τ (h*h)
    have ht:=freeEarlierWord_trace_mul_current τ F hf
      (complexTraceCenter_mem τ _ ((F n).mul_mem hh hh)) (complexTraceCenter_zero τ _) hv
    change τ.complexTrace (freeWordValue v*h₀)=0 at ht
    have he:freeWordValue v*h*h=freeWordValue v*h₀+τ.complexTrace (h*h)•freeWordValue v:=by
      dsimp [h₀,complexTraceCenter]
      rw [mul_sub,mul_smul_comm,mul_one,mul_assoc]
      abel
    change τ.complexTrace (freeWordValue v*h*h)=τ.complexTrace (freeWordValue v)*τ.complexTrace (h*h)
    rw [he,map_add,map_smul,ht,zero_add]
    simp [mul_comm]
  · have hchain:(v++(n,h)::(w++[(n,h)])).IsChain (fun a b=>a.1≠b.1):=by
      apply List.isChain_split.mpr
      refine ⟨freeEarlierWord_append_current_chain n hv.1.2 hv.2,?_⟩
      cases w with
      | nil=>contradiction
      | cons b w=>
        apply List.isChain_cons_cons.mpr
        exact ⟨ne_of_gt (hw.2 b (by simp)),freeEarlierWord_append_current_chain n hw.1.2 hw.2⟩
    have hval:freeReducedWord τ F (v++(n,h)::(w++[(n,h)])):=by
      refine ⟨?_,hchain⟩
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hv.1.1 x hx
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨hh,hz⟩
        · rcases List.mem_append.mp hx with hx|hx
          · exact hw.1.1 x hx
          · have he:=List.mem_singleton.mp hx
            rw [he];exact ⟨hh,hz⟩
    have ht:=hf _ (by simp) hval
    have he:freeWordValue (v++(n,h)::(w++[(n,h)]))=freeWordValue v*h*freeWordValue w*h:=by
      rw [freeWordValue_append]
      change freeWordValue v*(h*freeWordValue (w++[(n,h)]))=_
      rw [freeWordValue_append]
      simp only [freeWordValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      noncomm_ring
    rw [←he,ht,hf w hW hw.1,mul_zero,zero_mul]

theorem freeEarlierSpan_trace_four (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {a b:A}(ha:a∈freeEarlierSpan τ F n)(hb:b∈freeEarlierSpan τ F n):
    τ.complexTrace (a*h*b*h)=τ.complexTrace a*τ.complexTrace b*τ.complexTrace (h*h):=by
  change a∈Submodule.span ℂ (freeEarlierWordValues τ F n) at ha
  change b∈Submodule.span ℂ (freeEarlierWordValues τ F n) at hb
  induction ha,hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb=>
    obtain ⟨v,hv,rfl⟩:=ha
    obtain ⟨w,hw,rfl⟩:=hb
    exact freeEarlierWord_trace_four τ F hf hh hz hv hw
  | zero_left=>simp
  | zero_right=>simp
  | add_left a a' b ha ha' hb ih ih'=>simp [add_mul,ih,ih'] <;> ring
  | add_right a b b' ha hb hb' ih ih'=>simp [mul_add,add_mul,ih,ih'] <;> ring
  | smul_left c a b ha hb ih=>simp [smul_mul_assoc,ih] <;> ring
  | smul_right c a b ha hb ih=>simp [mul_smul_comm,smul_mul_assoc,ih] <;> ring

theorem freeEarlierAlgebra_trace_four (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F){n:ℕ}{h:A}(hh:h∈F n)(hz:τ.complexTrace h=0)
    {a b:A}(ha:a∈freeEarlierAlgebra F n)(hb:b∈freeEarlierAlgebra F n):
    τ.complexTrace (a*h*b*h)=τ.complexTrace a*τ.complexTrace b*τ.complexTrace (h*h):=by
  have hp:∀x∈freeEarlierSpan τ F n,τ.complexTrace (x*h*b*h)=
      τ.complexTrace x*τ.complexTrace b*τ.complexTrace (h*h):=by
    intro x hx
    have hc:IsClosed {y:A|τ.complexTrace (x*h*y*h)=τ.complexTrace x*τ.complexTrace y*τ.complexTrace (h*h)}:=by
      apply isClosed_eq <;> fun_prop
    exact closure_minimal (fun _ hy=>freeEarlierSpan_trace_four τ F hf hh hz hx hy) hc
      (freeEarlierAlgebra_subset_span_closure τ F n hb)
  have hc:IsClosed {x:A|τ.complexTrace (x*h*b*h)=τ.complexTrace x*τ.complexTrace b*τ.complexTrace (h*h)}:=by
    apply isClosed_eq <;> fun_prop
  exact closure_minimal (fun _ hx=>hp _ hx) hc (freeEarlierAlgebra_subset_span_closure τ F n ha)

theorem freeFamily_centeredPair (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hf:FreeFamily τ F)(n:ℕ):CenteredPairRelations τ.realTrace (freeEarlierAlgebra F n) (F n):=by
  constructor
  · intro a ha h hh haS hhS hza hzh
    have zh:τ.complexTrace h=0:=by rw [τ.selfadjoint_eq hhS,hzh,Complex.ofReal_zero]
    have H:=freeEarlierAlgebra_trace_mul_current τ F hf hh zh ha
    rw [←τ.re_eq,H,Complex.zero_re]
  · intro a ha h hh haS hhS hza hzh
    have zh:τ.complexTrace h=0:=by rw [τ.selfadjoint_eq hhS,hzh,Complex.ofReal_zero]
    have H:=freeEarlierAlgebra_trace_four τ F hf hh zh (show (1:A)∈freeEarlierAlgebra F n from (freeEarlierAlgebra F n).one_mem) ha
    rw [one_mul,τ.normalized,τ.selfadjoint_eq haS,hza,Complex.ofReal_zero,mul_zero,zero_mul] at H
    rw [←τ.re_eq,H,Complex.zero_re]
  · intro a ha b hb h hh haS hbS hhS hza hzb hzh
    have zh:τ.complexTrace h=0:=by rw [τ.selfadjoint_eq hhS,hzh,Complex.ofReal_zero]
    have H:=freeEarlierAlgebra_trace_four τ F hf hh zh ha hb
    rw [τ.selfadjoint_eq haS,hza,Complex.ofReal_zero,zero_mul,zero_mul] at H
    rw [←τ.re_eq,H,Complex.zero_re]

theorem freeEarlierAlgebra_factor (F:ℕ→StarSubalgebra ℂ A){n j:ℕ}(hj:j<n){a:A}(ha:a∈F j):
    a∈freeEarlierAlgebra F n:=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨j,hj,ha⟩)

theorem freeEarlierAlgebra_mono (F:ℕ→StarSubalgebra ℂ A){n k:ℕ}(h : n ≤ k):
    freeEarlierAlgebra F n ≤ freeEarlierAlgebra F k:=by
  apply StarSubalgebra.topologicalClosure_mono
  apply StarAlgebra.adjoin_mono
  rintro x ⟨j,hj,hx⟩
  exact ⟨j,hj.trans_le h,hx⟩

theorem freePrefixProduct_earlier (F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(hV:∀i,V i∈F i):
    ∀n,freePrefixProduct V n∈freeEarlierAlgebra F n:=by
  intro n
  induction n with
  | zero=>exact (freeEarlierAlgebra F 0).one_mem
  | succ n ih=>
    change freePrefixProduct V n * V n ∈ freeEarlierAlgebra F (n+1)
    exact (freeEarlierAlgebra F (n+1)).mul_mem (freeEarlierAlgebra_mono F (Nat.le_succ n) ih)
      (freeEarlierAlgebra_factor F (Nat.lt_succ_self n) (hV n))

theorem freePrefixSquare_earlier (F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(hV:∀i,V i∈F i)(n:ℕ):
    freePrefixSquare V n∈freeEarlierAlgebra F n:=
  (freeEarlierAlgebra F n).mul_mem ((freeEarlierAlgebra F n).star_mem' (freePrefixProduct_earlier F V hV n))
    (freePrefixProduct_earlier F V hV n)

end R587
