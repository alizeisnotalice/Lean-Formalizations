module
public import R587.OriginalScopeArbitraryVocabulary
public import R587.ActualArbitraryGapProbability
public import R587.ActualCornerDegreeProducts
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open PaperGenerator
open scoped CStarAlgebra ComplexOrder
universe u
variable {E J:Type u}[Group E][DecidableEq E][DecidableEq J]
variable {n:ℕ}

def baseEmbed : GroupVNType E→⋆ₐ[ℂ]GroupVNType (G E J):=
  actualSubgroupVNStarHom base base_injective

def projected (D:ProjectionData E):TracialProjection (GroupVNType (G E J)) where
  val:=baseEmbed D.Q.val
  selfadjoint:=by
    change star (baseEmbed D.Q.val)=baseEmbed D.Q.val
    rw [←map_star,D.Q.selfadjoint.star_eq]
  idem:=by rw [←map_mul,D.Q.idem]

theorem projected_trace (D:ProjectionData E):
    groupVNComplexTrace.complexTrace (projected (J:=J) D).val=(D.t:ℂ):=by
  change groupVNComplexTrace.complexTrace (actualSubgroupVN (base (J:=J)) base_injective D.Q.val)=_
  rw [actualSubgroupVN_trace,D.trace]

theorem gapElement_false (D:ProjectionData E):
    gapElement (J:=J) D false=(projected D).val:=rfl

theorem gapElement_true (D:ProjectionData E):
    gapElement (J:=J) D true=(projected D).val-D.t•1:=by
  change baseEmbed _ = baseEmbed D.Q.val-D.t•1
  change baseEmbed (D.Q.val-(D.t:ℂ)•1)=baseEmbed D.Q.val-D.t•1
  rw [map_sub,map_smul,map_one]
  rfl

-- Definition is in the shared original-scope vocabulary.

-- Definition is in the shared original-scope vocabulary.

def factor (D:ProjectionData E ) (f:Fin n→J ) (w:List (Fin n×Bool) ) (b:Bool):
    GroupVNType (G E J):=gapFactor D (w.map (labeledToken f)) b

theorem labeledToken_injective {f:Fin n→J}(hf:Function.Injective f):
    Function.Injective (labeledToken f):=by
  intro a b h
  exact Prod.ext (hf (congrArg Prod.fst h)) (congrArg (fun a:J×Bool=>a.2) h)

theorem label_nextFlag {f:Fin n→J}(hf:Function.Injective f ) (a:Fin n×Bool ) (w:List (Fin n×Bool)):
    nextFlag (labeledToken f a) (w.map (labeledToken f))=PaperGenerator.nextGapFlag a w:=by
  cases w with
  | nil=>rfl
  | cons b w=>
    change decide (labeledToken f b=flipLetter (labeledToken f a))=decide (b=flipLetter a)
    congr 1
    apply propext
    change labeledToken f b=labeledToken f (flipLetter a) ↔ _
    exact (labeledToken_injective hf).eq_iff

theorem finiteToken_unitary (D:ProjectionData E ) (f:Fin n→J ) (a:Fin n×Bool):
    ((groupLeftUnitary (token (E:=E) (labeledToken f a)):unitary (GroupVNType (G E J))):GroupVNType (G E J))=
      cornerLetterValue ((projected D).val-D.t•1) (finiteU f) (cornerTokenLetter (paperCornerToken a)):=by
  rcases a with ⟨i,b⟩
  cases b
  · change (groupLeftUnitary (token (E:=E) (f i,false)):unitary (GroupVNType (G E J))).val=
        ((finiteU f i.val)⁻¹:unitary (GroupVNType (G E J))).val
    rw [finiteU,dif_pos i.isLt]
    have he:token (E:=E) (f i,false)=(token (f i,true))⁻¹:=by
      change letters ((FreeGroup.of (f i))⁻¹)=(letters (FreeGroup.of (f i)))⁻¹
      rw [map_inv]
    rw [he]
    exact congrArg Subtype.val ((groupLeftUnitaryHom (Γ:=G E J)).map_inv _)
  · change (groupLeftUnitary (token (E:=E) (f i,true)):unitary (GroupVNType (G E J))).val=(finiteU f i.val).val
    rw [finiteU,dif_pos i.isLt]

theorem cornerToken_gap (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f ) (a b:Fin n×Bool):
    gapElement (J:=J) D (nextFlag (labeledToken f a) ([b].map (labeledToken f)))=
      cornerTokenGap (projected D).val D.t (paperCornerToken a) (paperCornerToken b):=by
  rw [label_nextFlag hf]
  have he:(b=flipLetter a)↔(paperCornerToken a).1=(paperCornerToken b).1∧
    (paperCornerToken a).2≠(paperCornerToken b).2:=by
    rcases a with ⟨i,s⟩
    rcases b with ⟨j,t⟩
    cases s <;> cases t <;> simp [paperCornerToken,flipLetter,Fin.ext_iff,eq_comm]
  unfold PaperGenerator.nextGapFlag cornerTokenGap
  by_cases h:b=flipLetter a
  · simp only [decide_eq_true h,if_pos (he.mp h),gapElement_true]
  · simp only [decide_eq_false h,if_neg (fun H=>h (he.mpr H)),gapElement_false]

theorem cornerTokenTail_crosswalk (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (a:Fin n×Bool ) (w:List (Fin n×Bool)):
    gapFactor D (w.map (labeledToken f)) (nextFlag (labeledToken f a) (w.map (labeledToken f)))=
      cornerTokenTail (projected D).val (finiteU f) D.t (paperCornerToken a) (w.map paperCornerToken)*
        (projected D).val:=by
  induction w generalizing a with
  | nil=>simp [gapFactor,nextFlag,gapElement_false,cornerTokenTail]
  | cons b w ih=>
    rw [List.map_cons,gapFactor,finiteToken_unitary D f b,ih b]
    rw [show nextFlag (labeledToken f a) (labeledToken f b::w.map (labeledToken f))=
      nextFlag (labeledToken f a) ([b].map (labeledToken f)) from rfl,cornerToken_gap D hf]
    simp only [List.map_cons,cornerTokenTail,mul_assoc]

theorem cornerTokenWord_crosswalk (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (w:List (Fin n×Bool)):
    factor D f w false=cornerTokenWord (projected D).val (finiteU f) D.t (w.map paperCornerToken):=by
  cases w with
  | nil=>rfl
  | cons a w=>
    unfold factor
    rw [List.map_cons,gapFactor,gapElement_false,finiteToken_unitary D f a,cornerTokenTail_crosswalk D hf]
    simp only [List.map_cons,cornerTokenWord,mul_assoc]

def polyScale (D:ProjectionData E ) (m:ℕ):ℝ:=
  if m=0 then 1 else (Real.sqrt (1+cornerSigma D.t))⁻¹*((cornerRoot D.t)⁻¹)^m

theorem signBlock_sum (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f ) (i:Fin n ) (m:ℕ):
    ∑w∈paperSignBlock i m,factor D f w false=
      ((allCornerSigns m).map (cornerWord (projected D).val (cornerOrient (finiteU f) i.val) D.t)).sum:=by
  unfold paperSignBlock
  rw [List.sum_toFinset _ (paperSignBlock_nodup i m),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,cornerTokenWord_crosswalk D hf,List.map_map]
  have he:((fun a:Fin n×Bool=>paperCornerToken a) ∘ fun b:Bool=>(i,!b))=(fun b:Bool=>(i.val,b)):=by
    funext b
    simp [Function.comp_def,paperCornerToken]
  rw [he,cornerTokenWord_same]

theorem actual_polynomial_sign_expansion (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (i:Fin n ) (m:ℕ):
    ((Polynomial.aeval (actualCornerRadial (projected D) (finiteU f) D.t i.val)
      (cornerScalarPoly (cornerSigma D.t) m):CornerType (projected D)):GroupVNType (G E J))=
      polyScale D m•(∑w∈paperSignBlock i m,factor D f w false):=by
  rw [actualCorner_aeval_P,actualCornerRadial_coe]
  cases m with
  | zero=>simp [cornerChebP,polyScale,paperSignBlock_zero,factor,gapFactor,gapElement_false]
  | succ m=>
    have hU₁:cornerOrient (finiteU f) i.val false*cornerOrient (finiteU f) i.val true=1:=
      (finiteU (E:=E) f i.val).property.2
    have hU₂:cornerOrient (finiteU f) i.val true*cornerOrient (finiteU f) i.val false=1:=
      (finiteU (E:=E) f i.val).property.1
    rw [cornerChebP_expansion _ _ D.t_pos (by linarith [D.t_lt_one]) (projected (J:=J) D).idem hU₁ hU₂ m,
      signBlock_sum D hf i (m+1),polyScale,if_neg (by omega)]

theorem factor_concat (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f ) (u v:List (Fin n×Bool))
    (hSep:∀a∈u,∀b∈v,a.1≠b.1):
    factor D f u false*factor D f v false=factor D f (u++v) false:=by
  simp only [cornerTokenWord_crosswalk D hf,List.map_append]
  let Q:GroupVNType (G E J):=(projected D).val
  have hQ:Q*Q=Q:=(projected D).idem
  cases u with
  | nil=>simpa only [List.map_nil,List.nil_append,cornerTokenWord] using cornerTokenWord_left Q hQ (finiteU f) D.t (v.map paperCornerToken)
  | cons a u=>
    cases v with
    | nil=>simpa only [List.map_nil,List.append_nil,cornerTokenWord] using cornerTokenWord_right Q hQ (finiteU f) D.t ((a::u).map paperCornerToken)
    | cons b v=>
      simp only [List.map_cons]
      apply cornerTokenWord_concat Q hQ (finiteU f)
      have hLast:((paperCornerToken a::u.map paperCornerToken).getLast (by simp))=paperCornerToken ((a::u).getLast (by simp)):=by
        change ((a::u).map paperCornerToken).getLast _ = paperCornerToken ((a::u).getLast _)
        exact List.getLast_map _
      rw [hLast]
      intro he
      have he':((a::u).getLast (by simp)).1=b.1:=Fin.ext he
      exact hSep _ (List.getLast_mem _) b (by simp) he'

theorem prefixBlocks_product_sum (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){l:ℕ}(hl:l<n):
    ((∑w∈paperPrefixBlocks m l,factor D f w false):GroupVNType (G E J))*
      (∑v∈paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩),factor D f v false)=
      ∑w∈paperPrefixBlocks m (l+1),factor D f w false:=by
  classical
  rw [paperPrefixBlocks_succ m hl,Finset.sum_biUnion]
  · simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_image (fun a ha b hb he=>List.append_cancel_left he)]
    apply Finset.sum_congr rfl
    intro v hv
    apply factor_concat D hf
    intro a ha b hb he
    have hA:=paperPrefixBlocks_label m hu a ha
    have hB: b.1=⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hv |>.2 b hb
    rw [he,hB] at hA
    exact (lt_irrefl l hA)
  · intro u hu v hv hne
    exact paperPrefixBlocks_images_disjoint m hl hu hv hne

def degreePoly (D:ProjectionData E ) (f:Fin n→J ) (m:Fin n→ℕ ) (i:ℕ):CornerType (projected (J:=J) D):=
  if hi:i<n then Polynomial.aeval (actualCornerRadial (projected D) (finiteU f) D.t i)
    (cornerScalarPoly (cornerSigma D.t) (m ⟨i,hi⟩)) else 1

def prefixScale (D:ProjectionData E ) (m:Fin n→ℕ):ℕ→ℝ
  | 0=>1
  | l+1=>prefixScale D m l*(if hl:l<n then polyScale D (m ⟨l,hl⟩) else 1)

theorem degreePoly_prefix_expansion (D:ProjectionData E){f:Fin n→J}(hf:Function.Injective f)
    (m:Fin n→ℕ){l:ℕ}(hl:l≤n):
    ((freePrefixProduct (degreePoly D f m) l:CornerType (projected D)):GroupVNType (G E J))=
      prefixScale D m l•(∑w∈paperPrefixBlocks m l,factor D f w false):=by
  induction l with
  | zero=>simp [freePrefixProduct,prefixScale,paperPrefixBlocks,actualCorner_one,factor,gapFactor,gapElement_false]
  | succ l ih=>
    have hl':l<n:=by omega
    have IH:=ih (by omega)
    have he:((freePrefixProduct (degreePoly D f m) (l+1):CornerType (projected D)):GroupVNType (G E J))=
      ((freePrefixProduct (degreePoly D f m) l:CornerType (projected D)):GroupVNType (G E J))*
        ((degreePoly D f m l:CornerType (projected D)):GroupVNType (G E J)):=rfl
    rw [he,IH,degreePoly,dif_pos hl',actual_polynomial_sign_expansion D hf ⟨l,hl'⟩,
      smul_mul_assoc,mul_smul_comm,smul_smul,prefixBlocks_product_sum D hf m hl',prefixScale,dif_pos hl']

end ArbitraryGap
end R587
