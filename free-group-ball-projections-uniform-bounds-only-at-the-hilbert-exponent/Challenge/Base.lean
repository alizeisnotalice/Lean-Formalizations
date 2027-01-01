module
public import R587.OriginalScopeArbitraryVocabulary
public import R587.OriginalScopePhysicalPrerequisites
@[expose] public section
namespace R587
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder Pointwise
open Finset Matrix
noncomputable section
open Set Filter
open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
section
variable {Γ:Type*}[Group Γ][DecidableEq Γ] {k:ℕ}
end
/-- Theorem 1.1: simultaneous ordinary and completely bounded exact growth, constants independent of rank. -/
theorem paperTheorem1_1 (p:ℝ)(hp:1<p):
    ∃ c C:ℝ,0<c∧0<C∧∀r≥2,∀N:ℕ,C≤N→
      c*(N:ℝ)^(|1/p-1/2|/8)≤ballOrdinaryNorm r N p ∧
      c*(N:ℝ)^(|1/p-1/2|/3)≤ballAmplifiedNorm r N p:=by sorry
/-- Proposition 6.1. -/
theorem paperProposition6_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,c*(N:ℝ)^((1/2-1/p)/3)≤ballAmplifiedNorm 2 N p:=by sorry
/-- Proposition 9.1. -/
theorem paperProposition9_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,c*(N:ℝ)^((1/2-1/p)/8)≤ballOrdinaryNorm 2 N p:=by sorry
section
open scoped CStarAlgebra ComplexOrder BigOperators
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
end
theorem paperLemma2_1 {q K:ℝ}(hq:0<q)(hq4:q≤4)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let X:=freePrefixProduct V n
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      freeTracialNorm τ.realTrace X 2=1 ∧ freeTracialNorm τ.realTrace X 4^(4:ℕ)=R ∧
      l*R^(1/2-1/q)≤freeTracialNorm τ.realTrace X q ∧ freeTracialNorm τ.realTrace X q≤u*R^(1/2-1/q):=by sorry
/-- Uniform boundedness assertion of Theorem 1.1. -/
theorem paperTheorem1_1_uniform (r:ℕ)(hr:2≤r)(p:ℝ)(hp:1<p):
    ((∃ C:ℝ,∀N:ℕ,ballOrdinaryNorm r N p≤C)↔p=2) ∧
    ((∃ C:ℝ,∀N:ℕ,ballAmplifiedNorm r N p≤C)↔p=2):=by sorry
section
open MeasureTheory Set Filter CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
theorem paperLemma5_1_Lp (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability){p:ℝ}(hp:1<p)
    (hP:MemLp (fun z=>freeTracialNorm τ.realTrace (f z) p) (ENNReal.ofReal p) circleProbability):
    paperMatrixNorm τ (measurableToeplitz (k:=k) f) p≤
      (∫z,(freeTracialNorm τ.realTrace (f z) p)^p ∂circleProbability)^(1/p):=by sorry
theorem paperLemma5_1_L1 (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability)
    (hP:Integrable (fun z=>freeTracialNorm τ.realTrace (f z) 1) circleProbability):
    paperMatrixNorm τ (measurableToeplitz (k:=k) f) 1≤
      ∫z,freeTracialNorm τ.realTrace (f z) 1 ∂circleProbability:=by sorry
theorem paperLemma5_1_infinity (hk:0<k)(f:Circle→A){C:ℝ}(hC:0≤C)
    (hf:AEStronglyMeasurable f circleProbability)(hB:∀ᵐz∂circleProbability,‖f z‖≤C):
    ‖measurableToeplitz (k:=k) f‖≤C:=by sorry
end
section
open MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}[Countable ι]
theorem paperLemma5_2_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r a:ι→ℤ){k M:ℕ}(hk:0<k)(hM:0<M)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη1:η≤1/1000)(hκ:0<κ)(hκ1:κ<1/2)
    (hBad:∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g≤η):
    κ/(25*(2*Real.pi)^2)*h≤(orthogonalToeplitzPair X r a (paperTimeI h) (paperTimeJ M h κ) k).im:=by sorry
theorem paperLemma5_1_integral (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r:ι→ℤ)(Z:ℝ→H)
    (hZ:∀t:ℝ,HasSum (fun g=>toeplitzPhase ((r g:ℝ)*t)•X g) (Z t))
    (I:Set ℝ)(hI:volume I<⊤)(b:ℤ):
    HasSum (fun g=>toeplitzScalarCoeff I (b-r g)•X g)
      (∫ t in I,(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•Z t):=by sorry
end
section Gap
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology
variable {k:ℕ}
theorem paperSmallRadialProjection_nonempty {k:ℕ}(hk:2≤k):Nonempty (PaperRadialProjection k):=by sorry
theorem paperLemma7_2_tail {C₀:ℝ}(hC₀:0≤C₀)(D:PaperRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hell:∀g,ell g≤C₀*g.norm)(T:ℝ)(hT:0 < T):
    (paperGapLaw D false).real {g|T < ell g}+
    (paperGapLaw D true).real {g|T < ell g}≤
      (2+4*C₀+6*gapTailConst*C₀)*min 1 (gapRoot k/T):=by sorry
theorem paperLemma7_2_concentration {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:PaperRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)
    (hell:∀g,ell g ≤ C₀*g.norm)(he:ell 1=0)
    {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (d:ℕ)(hd:(d:ℝ) ≤ C₁*n)(b:Fin d→Bool)(X:Fin d→Ω→FreeRankTwo)
    (hX:∀i,Measurable (X i))(hLaw:∀i,HasLaw (X i) (paperGapLaw D (b i)) P)
    (hind:Pairwise (fun i j=>IndepFun (X i) (X j) P)):
    P.real {ω|gapConcentrationC C₀ C₁ ε*n*gapRoot k*(1+Real.log (2*n)/k)  < 
      |(∑i:Fin d,ell (X i ω))-(d:ℝ)*paperGapCenter C₀ C₁ ε n D ell|} ≤ ε:=by sorry
theorem paperLemma7_2_center {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:PaperRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm):
    0 ≤ paperGapCenter C₀ C₁ ε n D ell ∧
    paperGapCenter C₀ C₁ ε n D ell  ≤  gapMeanConstant C₀ C₁ ε*gapRoot k*Real.log (2*n):=by sorry
end Gap
section Coding
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace PaperGenerator
variable {n k:ℕ}
end PaperGenerator
open PaperGenerator
theorem paperProposition8_1 {A₀ C₁ η:ℝ}(hA:0<A₀)(hC:0≤C₁)(hη:0<η):
    ∃ C:ℝ,0<C ∧ ∃ M₀:ℕ,
      ∀ M≥M₀, let n:=codingN M; let k:=codingK A₀ M;
        Nonempty (PaperRadialProjection k) ∧
        ∀ (D:PaperRadialProjection k)(c N:ℕ), (c:ℝ)≤C₁*n → C*(M:ℝ)^8≤N →
          ∀ (wLaw:PMF (CodingSkeleton n)),
            wLaw.toMeasure.real {s|(k:ℝ)/4 < |(s.d:ℝ)-c|}≤η/2 →
          ∃ (ι:FreeGroup (PaperGenerator n k)→*FreeRankTwo)
            (shift:(d:ℕ)→(Fin d→Fin n×Bool)→(Fin (d+1)→FreeRankTwo)→ℤ),
          Function.Injective ι ∧
          (∀ (d:ℕ)(U:Fin d→Fin n×Bool)(g:Fin (d+1)→FreeRankTwo),
            skeletonValid d U g → ∀i j:Fin k,
            ι (FreeGroup.mk (markedWord i j (patternOfGaps (k:=k) d U g).word))∈freeWordBall 2 N ↔
            (d:ℤ)-(c:ℤ)+shift d U g≤(i.val:ℤ)-(j.val:ℤ)) ∧
          (∀ᵐ z ∂paperCodingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps) ∧
          (paperCodingMixture D wLaw).real {z|
             (k:ℝ)/4 < |(z.skeleton.d:ℝ)-c| ∨
              η < |((shift z.skeleton.d z.skeleton.letters z.gaps:ℤ):ℝ)| / (M:ℝ)}≤η:=by sorry
end Coding
section Labels
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
theorem paperLemma7_1 (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hk:0<k)(hT:τ.realTrace Q.val=(k:ℝ)⁻¹)
    (hMem:Q.val∈F 0)(a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (ha:∀i,τ.complexTrace (a i:A)=0)(hb:∀j,τ.complexTrace (b j:A)=0)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q))(hX:∀i j,(X i j:A)∈F 0):
    freeTracialNorm τ.realTrace (labelMatrix a b Q X) 2=
      paperMatrixNorm (actualCornerTrace τ Q hQ) X 2 ∧
    (∀p:ℝ,1≤p→freeTracialNorm τ.realTrace (labelMatrix a b Q X) p≤
      4*paperMatrixNorm (actualCornerTrace τ Q hQ) X p) ∧
    ‖labelMatrix a b Q X‖≤4*‖X‖:=by sorry
end Labels
section CornerLaw
open MeasureTheory Set Polynomial Polynomial.Chebyshev
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
theorem paperLemma3_1_free (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)(hQ:Q.val∈F 0)
    (hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)(U:ℕ→unitary A)
    (hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i)):
    ∀w:List (ℕ×CornerType Q),w≠[]→
      (∀x∈w,x.2∈paperCornerPolynomialSet Q U t x.1 ∧ (actualCornerTrace τ Q hTr₀).complexTrace x.2=0)→
      w.IsChain (fun a b=>a.1≠b.1)→
      (actualCornerTrace τ Q hTr₀).complexTrace (freeWordValue w)=0:=by sorry
theorem paperLemma3_1_law (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ)
    (f:ℝ→ℝ)(hf:Continuous f):
    (actualCornerTrace τ Q hTr₀).realTrace (cfc f (actualCornerRadial Q U t i))=
      ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma t):=by sorry
theorem paperLemma3_1_orthonormal {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(m n:ℕ):
    cornerScalarInner σ m n=if m=n then 1 else 0:=by sorry
end CornerLaw
section FixedDegree
open Filter MeasureTheory Set ProbabilityTheory Polynomial
open scoped ENNReal CStarAlgebra ComplexOrder
variable {Γ:Type*}[Group Γ][DecidableEq Γ]
variable {n k:ℕ}
namespace PaperGenerator
end PaperGenerator
open PaperGenerator
namespace PaperGenerator
end PaperGenerator
namespace PaperGenerator
end PaperGenerator
theorem paperLemma3_1_word_law (D:PaperRadialProjection k)(m:Fin n→ℕ):
  ∃ Q:TracialProjection (PaperVN n k),
    (∀g:FreeRankTwo,paperPublicCoeff Q.val (paperBaseMap n k g)=(D.Q deltaIdentity) g) ∧
    (∀g:PaperGroup n k,g∉(paperBaseMap n k).range→paperPublicCoeff Q.val g=0) ∧
    ∃ wLaw:PMF (CodingSkeleton n),
      (∀s,wLaw s≠0→∀i:Fin n,((codingSkeletonList s).filter (fun a=>a.1=i)).length=m i) ∧
      (∀ᵐ z ∂paperCodingMixture D wLaw,skeletonValid z.skeleton.d z.skeleton.letters z.gaps) ∧
      (∀(d:ℕ)(U:Fin d→Fin n×Bool), iIndepFun (fun j (g:Fin (d+1)→FreeRankTwo)=>g j) (paperGapProduct D d U)) ∧
      (∀(d:ℕ)(U:Fin d→Fin n×Bool)(j:Fin (d+1)),
        IsProbabilityMeasure (paperGapLaw D (gapChoice d U j)) ∧
        Measure.map (fun g:Fin (d+1)→FreeRankTwo=>g j) (paperGapProduct D d U)=
          paperGapLaw D (gapChoice d U j)) ∧
      Measure.map (codingSampleWord (n:=n) (k:=k)) (paperCodingMixture D wLaw)=
          paperPublicFourierLaw (paperPublicDegreeProduct Q m):=by sorry
end FixedDegree
section CompletedTime
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
theorem actualTracialDataCore (τ:ComplexTracialState A)(p:ℝ)(hp:1≤p):
    NormedSpace.Core ℂ (TracialDataCore τ p):=by sorry
instance instNormedAddCommGroupTracialDataCoreOfFactLeRealOfNat (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:NormedAddCommGroup (TracialDataCore τ p):=
  NormedAddCommGroup.ofCore (actualTracialDataCore τ p Fact.out)
instance instNormedSpaceComplexTracialDataCore (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:NormedSpace ℂ (TracialDataCore τ p):=
  NormedSpace.ofCore (actualTracialDataCore τ p Fact.out)
abbrev TracialSimpleData (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)] :=
  Lp.simpleFunc (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability
def tracialSimpleFunc (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:TracialSimpleData τ p):SimpleFunc Circle A :=
  (Lp.simpleFunc.toSimpleFunc f).map (fun x=>show A from x)
theorem paperLemma5_1_full (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    ∃ L:Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability)→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p),
      (∀ f,‖L f‖≤‖f‖) ∧
      (∀ f:TracialSimpleData τ p,
        L (show Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability) from
          (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability))=
        (show Completion (TracialDataCore (matrixTracialState τ hk) p) from
          (show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz (tracialSimpleFunc τ p f)))):=by sorry
end CompletedTime
end
end R587

