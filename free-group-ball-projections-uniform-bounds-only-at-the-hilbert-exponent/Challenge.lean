module
public import Challenge.PhysicalOverlap
@[expose] public section

namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
noncomputable section
universe u v
namespace ArbitraryGap
open Monoid.CoprodI PaperGenerator
section GeneralChoice
variable {E J : Type u} [Group E] [DecidableEq E] [DecidableEq J]

theorem Choice.groupWord_injective_data {w v:List (J×Bool)}{b b':Bool}
    (C:Choice E J w b)(D:Choice E J v b')(h:C.groupWord=D.groupWord):
    w=v ∧ C.gaps=D.gaps := by sorry

end GeneralChoice
section PublicArbitrary
variable {E:Type u}[Group E][DecidableEq E]
variable {E':Type v}[Group E'][DecidableEq E']
variable {n:ℕ}

theorem paperLemma3_1_arbitrary_word_law
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹))(m:Fin n→ℕ):
    ∃ Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      groupVNComplexTrace.complexTrace Q'.val=Complex.ofReal ((k:ℝ)⁻¹) ∧
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      (∀b:Bool,HasSum (publicGapWeight Q ((k:ℝ)⁻¹) b) 1) ∧
      (∀g:G E (ExactJ E n),publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) g≠0 →
        ∃w:List (Fin n×Bool),w∈paperPrefixBlocks m n ∧
          (∀i:Fin n,(w.filter (fun a=>a.1=i)).length=m i) ∧
          ∃C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false,C.groupWord=g) ∧
      (∀w∈paperPrefixBlocks m n,
        ∃A:ℝ,0<A ∧
          HasSum (fun C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false=>
            ‖publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) C.groupWord‖^2) A ∧
          ∀C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false,
            ‖publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) C.groupWord‖^2/A=
            (List.zipWith (publicGapWeight Q ((k:ℝ)⁻¹))
              (flags (w.map (labeledToken (exactLabels E n))) false) C.gaps).prod) := by sorry

theorem paperLemma3_1_arbitrary_free_and_law
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      groupVNComplexTrace.complexTrace Q'.val=Complex.ofReal ((k:ℝ)⁻¹) ∧
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      ∃hPos:0<groupVNComplexTrace.realTrace Q'.val,
        (∀w:List (ℕ×CornerType Q'),w≠[]→
          (∀x∈w,x.1<n ∧ x.2∈paperCornerPolynomialSet Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) x.1 ∧
            (actualCornerTrace groupVNComplexTrace Q' hPos).complexTrace x.2=0)→
          w.IsChain (fun a b=>a.1≠b.1)→
          (actualCornerTrace groupVNComplexTrace Q' hPos).complexTrace (freeWordValue w)=0) ∧
        (∀i:ℕ,i<n→∀f:ℝ→ℝ,Continuous f→
          (actualCornerTrace groupVNComplexTrace Q' hPos).realTrace
            (cfc f (actualCornerRadial Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) i))=
            ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma ((k:ℝ)⁻¹))) := by sorry

theorem paperLemma3_1_arbitrary_joint_moment_transport
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (R:TracialProjection (GroupVNType E'))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹))
    (hR:groupVNComplexTrace.complexTrace R.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
    ∃R':TracialProjection (GroupVNType (G E' (ExactJ E' n))),
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:E',publicCoeff R'.val (base g)=publicCoeff R.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      (∀g:G E' (ExactJ E' n),g∉(base (E:=E') (J:=ExactJ E' n)).range→publicCoeff R'.val g=0) ∧
      (∀w:List CornerLetter,(∀a∈w,cornerLabelValid n a)→
        groupVNComplexTrace.complexTrace (cornerLetterProd Q'.val (finiteU (exactLabels E n)) w)=
        groupVNComplexTrace.complexTrace (cornerLetterProd R'.val (finiteU (exactLabels E' n)) w)) := by sorry

theorem paperLemma3_1_original_expansion
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      ∀i:Fin n,∀m:ℕ,
        ((Polynomial.aeval (actualCornerRadial Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) i.val)
          (cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) (m+1)):CornerType Q'):GroupVNType (G E (ExactJ E n)))=
          ((k:ℝ)^(m+1)/Real.sqrt (2*(k:ℝ)*(2*(k:ℝ)-1)^m))•
            ((allCornerSigns (m+1)).map (cornerWord Q'.val
              (cornerOrient (finiteU (exactLabels E n)) i.val) ((k:ℝ)⁻¹))).sum := by sorry

end PublicArbitrary
end ArbitraryGap





section OrthogonalVocabulary
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}

theorem paperLemma5_2_arbitrary_orthogonal_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r a:ι→ℤ){k M:ℕ}(hk:0<k)(hM:0<M)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη1:η≤1/1000)(hκ:0<κ)(hκ1:κ<1/2)
    (hBad:∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g≤η):
    κ/(25*(2*Real.pi)^2)*h≤(orthogonalToeplitzPair X r a (paperTimeI h) (paperTimeJ M h κ) k).im := by sorry

theorem orthogonalCircleField_original_entry (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r:ι→ℤ)(I:Set ℝ)(hI:volume I<⊤)(b:ℤ):
    orthogonalToeplitzEntry X r I b=
      (2*Real.pi)⁻¹•∫ t in I,toeplitzPhase (-(b:ℝ)*t)•orthogonalCircleField X r (Circle.exp t) := by sorry

end OrthogonalVocabulary


section TracialPhysicalTargets
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo originalScopeFactTwoENNReal originalScopeFactTwoENNRealLiteral

theorem paperLemma5_1_physical_finite_exponents
    (τ:ComplexTracialState A)(hk:0<k)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q):
    ∃Tp:ActualTimeP τ p→L[ℂ]CompleteP (matrixTracialState τ hk) p,
    ∃Tq:ActualTimeP τ q→L[ℂ]CompleteP (matrixTracialState τ hk) q,
    ∃J:CompleteP τ q→L[ℂ]CompleteP τ p,
    ∃K:CompleteP (matrixTracialState τ hk) q→L[ℂ]CompleteP (matrixTracialState τ hk) p,
    ∃L:ActualTimeP τ q→L[ℂ]ActualTimeP τ p,
      (∀f,‖Tp f‖≤‖f‖) ∧ (∀f,‖Tq f‖≤‖f‖) ∧
      (∀s:SimpleFunc Circle A,Tp (rawPhysicalSimple τ p s)=
        ((show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz s):CompleteP (matrixTracialState τ hk) p)) ∧
      (∀s:SimpleFunc Circle A,Tq (rawPhysicalSimple τ q s)=
        ((show TracialDataCore (matrixTracialState τ hk) q from measurableToeplitz s):CompleteP (matrixTracialState τ hk) q)) ∧
      (∀a:A,J ((show TracialDataCore τ q from a):CompleteP τ q)=
        ((show TracialDataCore τ p from a):CompleteP τ p)) ∧
      (∀X:CStarMatrix (Fin k) (Fin k) A,K ((show TracialDataCore (matrixTracialState τ hk) q from X):CompleteP (matrixTracialState τ hk) q)=
        ((show TracialDataCore (matrixTracialState τ hk) p from X):CompleteP (matrixTracialState τ hk) p)) ∧
      (∀f,(L f:Circle → CompleteP τ p)=ᵐ[circleProbability] fun z=>J (f z)) ∧
      (∀f,K (Tq f)=Tp (L f)) ∧
      (∀f (I:Set Circle)(hI:MeasurableSet I),L (physicalLocalize τ q I hI f)=physicalLocalize τ p I hI (L f)) ∧
      (1<q→ Function.Injective J ∧ Function.Injective K ∧ Function.Injective L) := by sorry

theorem paperLemma5_1_original_localized_orthogonal
    (τ:ComplexTracialState A)(hk:0<k){ι:Type*}
    (X:ι → Complete2 τ)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun i=>‖X i‖^2) 1)(r:ι→ℤ)
    (M:ℕ)(hM:0<M){h κ:ℝ}(hh:0<h)(hh1:h≤1/100)(hκ:κ≤1/2):
    ∃f:ActualTime2 τ,∃T:ActualTime2 τ→L[ℂ]Complete2 (matrixTracialState τ hk),
    ∃E:Fin k→Fin k→(Complete2 (matrixTracialState τ hk)→L[ℂ]Complete2 τ),
      (∀ᵐz∂circleProbability,HasSum (fun a=>circleMode (r a) z•X a) (f z)) ∧
      (∀g:ActualTime2 τ,‖T g‖≤‖g‖) ∧
      (∀s:SimpleFunc Circle A,T (rawPhysicalSimple τ 2 s)=
        ((show Core2 (matrixTracialState τ hk) from measurableToeplitz s):Complete2 (matrixTracialState τ hk))) ∧
      (∀i j:Fin k,∀Y:CStarMatrix (Fin k) (Fin k) A,
        E i j ((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk))=
        ((show Core2 τ from Y i j):Complete2 τ)) ∧
      (∀g:ActualTime2 τ,∀i j:Fin k,E i j (T g)=∫z,circleMode ((j:ℤ)-(i:ℤ)) z•g z ∂circleProbability) ∧
      (∀(I:Set ℝ)(hI:IsCompact I)(hs:I⊆Ico 0 (2*Real.pi)),∀i j:Fin k,
        E i j (T (physicalLocalize τ 2 (Circle.exp '' I) (hI.image Circle.exp.continuous).isClosed.measurableSet f))=
          (2*Real.pi)⁻¹•∫t in I,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•
            orthogonalCircleField X r (Circle.exp t)) ∧
      (∃ x y:Complete2 (matrixTracialState τ hk),
        (∀i j:Fin k,E i j x=(2*Real.pi)⁻¹•∫t in paperTimeI h,
          toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•orthogonalCircleField X r (Circle.exp t)) ∧
        (∀i j:Fin k,E i j y=(2*Real.pi)⁻¹•∫t in paperTimeJ M h κ,
          toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•orthogonalCircleField X r (Circle.exp t)) ∧
        (∀hI:MeasurableSet (Circle.exp '' paperTimeI h),
          x=T (physicalLocalize τ 2 (Circle.exp '' paperTimeI h) hI f) ∧
          ‖x‖≤‖physicalLocalize τ 2 (Circle.exp '' paperTimeI h) hI f‖) ∧
        (∀hJ:MeasurableSet (Circle.exp '' paperTimeJ M h κ),
          y=T (physicalLocalize τ 2 (Circle.exp '' paperTimeJ M h κ) hJ f) ∧
          ‖y‖≤‖physicalLocalize τ 2 (Circle.exp '' paperTimeJ M h κ) hJ f‖)) := by sorry

variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

theorem paperLemma5_1_original_localized_normal_infinity
    (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))
    (hN:NormalTracialState M τ)(hk:0<k)(f:ActualTime2 τ)
    (I J:Set Circle)(hI:MeasurableSet I)(hJ:MeasurableSet J){C D:ℝ}(hC:0≤C)(hD:0≤D)
    (hFI:∀ᵐz∂circleProbability,z∈I → f z∈tracialBoundedBall τ C)
    (hFJ:∀ᵐz∂circleProbability,z∈J → f z∈tracialBoundedBall τ D):
    ∃Y Z:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),
      ‖Y‖≤C ∧ ‖Z‖≤D ∧
      (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
        ∫z in I,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
      (∀i j:Fin k,((show Core2 τ from Z i j):Complete2 τ)=
        ∫z in J,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) := by sorry

theorem paperLemma5_1_normal_finite_infinity_overlap
    (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))
    (hN:NormalTracialState M τ)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:ActualTime2 τ)(g:ActualTimeP τ p)
    (hSame:(p≤2 ∧ SamePhysicalTracialField τ p 2 g f)∨
      (2≤p ∧ SamePhysicalTracialField τ 2 p f g))
    {C:ℝ}(hC:0≤C)(hF:∀ᵐz∂circleProbability,f z∈tracialBoundedBall τ C):
    ∃T:ActualTimeP τ p→L[ℂ]CompleteP (matrixTracialState τ hk) p,
      (∀u,‖T u‖≤‖u‖) ∧
      (∀s:SimpleFunc Circle (VNAlgebraType M),T (rawPhysicalSimple τ p s)=
        ((show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz s):CompleteP (matrixTracialState τ hk) p)) ∧
      ∃Y:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),‖Y‖≤C ∧
        (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
          ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
        T g=((show TracialDataCore (matrixTracialState τ hk) p from Y):CompleteP (matrixTracialState τ hk) p) := by sorry

theorem paperLemma5_1_localized_all_exponents_same_matrices
    (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))
    (hN:NormalTracialState M τ)(hk:0<k)(f:ActualTime2 τ)
    (I J:Set Circle)(hI:MeasurableSet I)(hJ:MeasurableSet J){C D:ℝ}(hC:0≤C)(hD:0≤D)
    (hFI:∀ᵐz∂circleProbability,z∈I → f z∈tracialBoundedBall τ C)
    (hFJ:∀ᵐz∂circleProbability,z∈J → f z∈tracialBoundedBall τ D):
    ∃Y Z:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),
      ‖Y‖≤C ∧ ‖Z‖≤D ∧
      (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
        ∫z in I,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
      (∀i j:Fin k,((show Core2 τ from Z i j):Complete2 τ)=
        ∫z in J,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
      (∀(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)],
        ∃T:ActualTimeP τ p→L[ℂ]CompleteP (matrixTracialState τ hk) p,
          (∀u,‖T u‖≤‖u‖) ∧
          (∀s:SimpleFunc Circle (VNAlgebraType M),T (rawPhysicalSimple τ p s)=
            ((show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz s):CompleteP (matrixTracialState τ hk) p)) ∧
          (∀g:ActualTimeP τ p,
            ((p≤2 ∧ SamePhysicalTracialField τ p 2 g (physicalLocalize τ 2 I hI f))∨
             (2≤p ∧ SamePhysicalTracialField τ 2 p (physicalLocalize τ 2 I hI f) g)) →
            T g=((show TracialDataCore (matrixTracialState τ hk) p from Y):CompleteP (matrixTracialState τ hk) p)) ∧
          (∀g:ActualTimeP τ p,
            ((p≤2 ∧ SamePhysicalTracialField τ p 2 g (physicalLocalize τ 2 J hJ f))∨
             (2≤p ∧ SamePhysicalTracialField τ 2 p (physicalLocalize τ 2 J hJ f) g)) →
            T g=((show TracialDataCore (matrixTracialState τ hk) p from Z):CompleteP (matrixTracialState τ hk) p))) := by sorry

end TracialPhysicalTargets
end
end R587
