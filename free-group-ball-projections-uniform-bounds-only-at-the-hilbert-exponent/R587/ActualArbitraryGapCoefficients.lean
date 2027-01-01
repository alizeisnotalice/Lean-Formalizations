module
public import R587.ActualArbitraryGapInjectivity
public import R587.ActualArbitraryGapNormalForms
public import R587.ActualGapCoefficientBase
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open scoped CStarAlgebra ComplexOrder Pointwise InnerProductSpace
open Set
universe u
variable {E J:Type u}[Group E][DecidableEq E][DecidableEq J]

/-- No spectral, radial, finite, or countability hypothesis on E or Q. -/
structure ProjectionData (E:Type u)[Group E][DecidableEq E] where
  Q:TracialProjection (GroupVNType E)
  t:ℝ
  t_pos:0<t
  t_lt_one:t<1
  trace:groupVNComplexTrace.complexTrace Q.val=(t:ℂ)

theorem base_injective : Function.Injective (base (E:=E ) (J:=J)) :=
  Monoid.CoprodI.of_injective (M:=factors E J) false

def originalGap (D:ProjectionData E ) (b:Bool):GroupVNType E:=
  if b then D.Q.val-(D.t:ℂ)•1 else D.Q.val

def gapElement (D:ProjectionData E ) (b:Bool):GroupVNType (G E J):=
  actualSubgroupVN (base (E:=E ) (J:=J)) base_injective (originalGap D b)

def gapSet (b:Bool):Set (G E J):={x|∃g:E,allowed b g ∧ base g=x}

theorem gapSet_mem_iff (b:Bool ) (g:E):
    base (J:=J) g∈gapSet b ↔ allowed b g:=by
  constructor
  · rintro ⟨x,hx,he⟩
    exact base_injective he ▸ hx
  · intro h
    exact ⟨g,h,rfl⟩

theorem originalGap_center_identity (D:ProjectionData E):
    groupVNCoeffCLM (1:E) (originalGap D true)=0:=by
  have hQ:groupVNCoeffCLM (1:E) D.Q.val=(D.t:ℂ):=by
    change ((D.Q.val:GroupOp E) deltaIdentity) 1=_
    rw [←groupVectorTrace_eq_coeff]
    exact D.trace
  have hOne:groupVNCoeffCLM (1:E) (1:GroupVNType E)=1:=by
    change ((1:GroupOp E) deltaIdentity) 1=1
    simp [deltaIdentity]
  simp [originalGap,map_sub,map_smul,hQ,hOne]

theorem gapElement_coefficient (D:ProjectionData E ) (b:Bool ) (g:E):
    groupVNCoeffCLM (base (J:=J) g) (gapElement D b)=groupVNCoeffCLM g (originalGap D b):=
  actualSubgroupVN_coeff base base_injective _ g

theorem gapElement_support (D:ProjectionData E ) (b:Bool):
    groupColumnSupported (gapElement (J:=J) D b) (gapSet b):=by
  intro x hx
  change groupVNCoeffCLM x (gapElement D b)=0
  by_cases h:x∈(base (E:=E ) (J:=J)).range
  · obtain ⟨g,rfl⟩:=h
    rw [gapElement_coefficient]
    have H:¬allowed b g:=fun hg=>hx ((gapSet_mem_iff b g).mpr hg)
    cases b
    · exact False.elim (H (by intro h;contradiction))
    · have hg:g=1:=by by_contra h;exact H (fun _=>h)
      subst g
      exact originalGap_center_identity D
  · exact actualSubgroupVN_coeff_off base base_injective (originalGap D b) h

def choiceSet (w:List (J×Bool) ) (b:Bool):Set (G E J):=
  Set.range (Choice.groupWord (E:=E ) (J:=J ) (w:=w ) (b:=b))

def gapFactor (D:ProjectionData E):(w:List (J×Bool))→(b:Bool)→GroupVNType (G E J)
  | [],b=>gapElement D b
  | a::w,b=>gapElement D b*
      (((groupLeftUnitary (token (E:=E) a):unitary (GroupVNType (G E J))):GroupVNType (G E J))*
       gapFactor D w (nextFlag a w))

theorem gapFactor_support (D:ProjectionData E ) (w:List (J×Bool) ) (b:Bool):
    groupColumnSupported (gapFactor D w b) (choiceSet w b):=by
  induction w generalizing b with
  | nil=>
    apply groupColumnSupported_mono (gapElement_support D b)
    rintro x ⟨g,h,rfl⟩
    exact ⟨Choice.last g h,rfl⟩
  | cons a w ih=>
    apply groupColumnSupported_mono (groupColumnSupported_mul (gapElement_support D b)
      (groupVNCoeff_unitary_left_support (token a) _ _ (ih (nextFlag a w))))
    rintro x ⟨g,⟨h,hh,rfl⟩,r,⟨u,hu,y,⟨C,rfl⟩,rfl⟩,rfl⟩
    rw [Set.mem_singleton_iff] at hu
    subst u
    refine ⟨Choice.next h hh C,?_⟩
    simp [Choice.groupWord,mul_assoc]

theorem choice_prefix_unique {w:List (J×Bool)}{b:Bool}{a:J×Bool}
    (g h:E ) (hg:allowed b g ) (hh:allowed b h)
    (C D:Choice E J w (nextFlag a w))
    (he:base g*(token a*C.groupWord)=base h*(token a*D.groupWord)):
    token (E:=E) a*C.groupWord=token a*D.groupWord:=by
  have H:(Choice.next g hg C).groupWord=(Choice.next h hh D).groupWord:=by
    simpa only [Choice.groupWord,mul_assoc] using he
  have hEq: g=h:=((Choice.next g hg C).equalLeading (Choice.next h hh D) H).1
  subst h
  exact mul_left_cancel he

def Choice.coefficient (D:ProjectionData E){w:List (J×Bool)}{b:Bool}(C:Choice E J w b):ℂ:=
  match C with
  | .last g _=>groupVNCoeffCLM g (originalGap D b)
  | .next g _ T=>groupVNCoeffCLM g (originalGap D b)*T.coefficient D

/-- Actual countable convolution on the original free-product group;
no finite support, radial assumption, or abstract substitute law. -/
theorem gapFactor_coeff (D:ProjectionData E){w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    groupVNCoeffCLM C.groupWord (gapFactor D w b)=C.coefficient D:=by
  induction C with
  | @last b g h=>
    exact gapElement_coefficient D b g
  | @next a w b g hg C ih=>
    change groupVNCoeffCLM (base g*token a*C.groupWord)
      (gapElement D b*(((groupLeftUnitary (token (E:=E) a):unitary (GroupVNType (G E J))):GroupVNType (G E J))*
      gapFactor D w (nextFlag a w)))=_
    rw [mul_assoc,groupVNCoeff_mul_unique _ _ (gapSet b) ({token a}*choiceSet w (nextFlag a w))
      (gapElement_support D b)
      (groupVNCoeff_unitary_left_support _ _ _ (gapFactor_support D w (nextFlag a w))),
      gapElement_coefficient,groupVNCoeff_unitary_left,ih]
    · rfl
    · rintro x ⟨y,hy,z,⟨T,rfl⟩,rfl⟩ hx
      rw [Set.mem_singleton_iff] at hy
      subst y
      obtain ⟨h,hh,hE⟩:=hx
      have H:base g*(token a*C.groupWord)=base h*(token a*T.groupWord):=by
        rw [hE]
        simp only
        group
      exact (choice_prefix_unique g h hg hh C T H).symm

end ArbitraryGap
end R587
