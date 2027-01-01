module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeVarianceIteration
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder Pointwise

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.ComplexTracialState is defined in the literal public mathematical vocabulary.

-- R587.ComplexTracialState.selfadjoint_eq is defined in the literal public mathematical vocabulary.

def complexTraceCenter (τ:ComplexTracialState A)(a:A):A:=a-τ.complexTrace a•1

theorem complexTraceCenter_mem (τ:ComplexTracialState A)(F:StarSubalgebra ℂ A){a:A}(ha:a∈F):
    complexTraceCenter τ a∈F:=F.sub_mem ha (F.smul_mem F.one_mem _)

theorem complexTraceCenter_zero (τ:ComplexTracialState A)(a:A):
    τ.complexTrace (complexTraceCenter τ a)=0:=by
  simp [complexTraceCenter,τ.normalized]

-- R587.freeWordValue is defined in the literal public mathematical vocabulary.

-- R587.freeReducedWord is defined in the literal public mathematical vocabulary.

-- R587.FreeFamily is defined in the literal public mathematical vocabulary.

-- R587.freeEarlierFactors is defined in the literal public mathematical vocabulary.

-- R587.freeEarlierWord is defined in the literal public mathematical vocabulary.

def freeEarlierWordValues (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ):Set A:=
  {x|∃w:List (ℕ×A),freeEarlierWord τ F n w ∧ freeWordValue w=x}

def freeEarlierSpan (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ):Submodule ℂ A:=
  Submodule.span ℂ (freeEarlierWordValues τ F n)

def freeEarlierAlgebra (F:ℕ→StarSubalgebra ℂ A)(n:ℕ):StarSubalgebra ℂ A:=
  (StarAlgebra.adjoin ℂ (freeEarlierFactors F n)).topologicalClosure

theorem freeWordValue_append (a b:List (ℕ×A)):
    freeWordValue (a++b)=freeWordValue a*freeWordValue b:=by simp [freeWordValue]

theorem freeEarlierWord_tail (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    {a:ℕ×A}{w:List (ℕ×A)}(hw:freeEarlierWord τ F n (a::w)):
    freeEarlierWord τ F n w:=by
  refine ⟨⟨fun b hb=>hw.1.1 b (List.mem_cons_of_mem _ hb), (List.isChain_cons.mp hw.1.2).2⟩,
    fun b hb=>hw.2 b (List.mem_cons_of_mem _ hb)⟩

theorem freeEarlierWord_cons (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    {a:ℕ×A}{w:List (ℕ×A)}(ha:a.2∈F a.1)(hz:τ.complexTrace a.2=0)(hi:a.1<n)
    (hw:freeEarlierWord τ F n w)(hchain:(a::w).IsChain (fun a b=>a.1≠b.1)):
    freeEarlierWord τ F n (a::w):=by
  refine ⟨⟨?_,hchain⟩,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨ha,hz⟩
    · exact hw.1.1 b hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hi
    · exact hw.2 b hb

theorem freeEarlierSpan_word (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    (w:List (ℕ×A))(hw:freeEarlierWord τ F n w):
    freeWordValue w∈freeEarlierSpan τ F n:=Submodule.subset_span ⟨w,hw,rfl⟩

theorem freeEarlierSpan_one (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ):
    (1:A)∈freeEarlierSpan τ F n:=by
  apply Submodule.subset_span
  exact ⟨[],by simp [freeEarlierWord,freeReducedWord],rfl⟩

theorem freeEarlierSpan_centered_mul_word (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    {i:ℕ}{a:A}(hi:i<n)(ha:a∈F i)(hz:τ.complexTrace a=0)
    (w:List (ℕ×A))(hw:freeEarlierWord τ F n w):
    a*freeWordValue w∈freeEarlierSpan τ F n:=by
  cases w with
  | nil=>
    have H:=freeEarlierSpan_word τ F n [(i,a)]
      (freeEarlierWord_cons τ F n ha hz hi (by simp [freeEarlierWord,freeReducedWord]) (List.isChain_singleton _))
    simpa [freeWordValue] using H
  | cons b v=>
    have hTail:=freeEarlierWord_tail τ F n hw
    by_cases h:i=b.1
    · let c:=complexTraceCenter τ (a*b.2)
      have hb:= (hw.1.1 b (by simp)).1
      have hc:c∈F i:=complexTraceCenter_mem τ _ ((F i).mul_mem ha (h ▸ hb))
      have hchain:((i,c)::v).IsChain (fun a b:ℕ×A=>a.1≠b.1):=by
        cases v with
        | nil=>exact List.isChain_singleton _
        | cons d ds=>exact List.isChain_cons_cons.mpr ⟨fun he=>(List.isChain_cons_cons.mp hw.1.2).1 (h.symm.trans he),hTail.1.2⟩
      have H:=freeEarlierSpan_word τ F n ((i,c)::v)
        (freeEarlierWord_cons τ F n hc (complexTraceCenter_zero τ _) hi hTail hchain)
      have HV:=freeEarlierSpan_word τ F n v hTail
      have he:a*freeWordValue (b::v)=freeWordValue ((i,c)::v)+τ.complexTrace (a*b.2)•freeWordValue v:=by
        simp only [freeWordValue,List.map_cons,List.prod_cons,c,complexTraceCenter,sub_mul,smul_mul_assoc,one_mul]
        rw [←mul_assoc]
        abel
      rw [he]
      exact (freeEarlierSpan τ F n).add_mem H ((freeEarlierSpan τ F n).smul_mem _ HV)
    · have H:=freeEarlierSpan_word τ F n ((i,a)::b::v)
        (freeEarlierWord_cons τ F n ha hz hi hw (List.isChain_cons_cons.mpr ⟨h,hw.1.2⟩))
      exact H

theorem freeEarlierSpan_factor_mul (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    {i:ℕ}{a:A}(hi:i<n)(ha:a∈F i){x:A}(hx:x∈freeEarlierSpan τ F n):
    a*x∈freeEarlierSpan τ F n:=by
  change x∈Submodule.span ℂ (freeEarlierWordValues τ F n) at hx
  induction hx using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨w,hw,rfl⟩:=hx
    have H:=freeEarlierSpan_centered_mul_word τ F n hi
      (complexTraceCenter_mem τ _ ha) (complexTraceCenter_zero τ a) w hw
    have HX:=freeEarlierSpan_word τ F n w hw
    have he:a*freeWordValue w=complexTraceCenter τ a*freeWordValue w+
         τ.complexTrace a•freeWordValue w:=by
      simp only [complexTraceCenter,sub_mul,smul_mul_assoc,one_mul]
      abel
    rw [he]
    exact (freeEarlierSpan τ F n).add_mem H ((freeEarlierSpan τ F n).smul_mem _ HX)
  | zero=>simp
  | add x y hx hy ihx ihy=>rw [mul_add];exact (freeEarlierSpan τ F n).add_mem ihx ihy
  | smul r x hx ih=>rw [mul_smul_comm];exact (freeEarlierSpan τ F n).smul_mem _ ih

theorem freeEarlierAdjoin_span (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ)
    {a:A}(ha:a∈StarAlgebra.adjoin ℂ (freeEarlierFactors F n)):
    a∈freeEarlierSpan τ F n:=by
  change a∈(StarAlgebra.adjoin ℂ (freeEarlierFactors F n)).toSubalgebra.toSubmodule at ha
  rw [StarAlgebra.adjoin_eq_span] at ha
  refine (Submodule.span_le.mpr ?_) ha
  intro x hx
  induction hx using Submonoid.closure_induction_left with
  | one=>exact freeEarlierSpan_one τ F n
  | mul_left x hx y hy ih=>
    have hfx:x∈freeEarlierFactors F n:=by
      rcases hx with hx|hx
      · exact hx
      · have hStar:star x∈freeEarlierFactors F n:=by simpa using hx
        obtain ⟨i,hi,hx⟩:=hStar
        exact ⟨i,hi,by simpa using (F i).star_mem' hx⟩
    obtain ⟨i,hi,hxi⟩:=hfx
    exact freeEarlierSpan_factor_mul τ F n hi hxi ih

theorem freeEarlierAlgebra_subset_span_closure (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(n:ℕ):
    (freeEarlierAlgebra F n:Set A)⊆closure (freeEarlierSpan τ F n:Set A):=
  closure_mono (fun _ h=>freeEarlierAdjoin_span τ F n h)

end R587
