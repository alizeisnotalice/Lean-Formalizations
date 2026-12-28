module
public import Mathlib
@[expose] public section
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def wrappedAngle (x:ℝ):ℝ:=toIocMod Real.two_pi_pos (-π) x
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def angleSign (k:ℤ):ℝ:=if k = 0 then 0 else if 0 < k then 1 else -1
def relationLength {m:ℕ}(k:Fin m → ℤ):ℕ:=∑i,(k i).natAbs
def relationDot {m:ℕ}(k:Fin m → ℤ)(x:Fin m → ℝ):ℝ:=∑i,(k i:ℝ)*x i
def relationWeight {m:ℕ}(k:Fin m → ℤ)(i:Fin m):ℝ:=((k i).natAbs:ℝ)/relationLength k
def cosineWeight {m:ℕ}(w x:Fin m → ℝ):ℝ:=∑i,w i*cos (x i)
theorem phaseCongruent._proof_1 : Nat.AtLeastTwo ((1:ℕ)+1) := @Nat.instAtLeastTwoHAddOfNat (1:ℕ) (@Nat.instNeZeroSucc (0:ℕ))
def phaseCongruent (x t:ℝ):Prop:=∃r:ℤ,x = t+(r:ℝ)*((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast phaseCongruent._proof_1))*π)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def probabilityWeights {m:ℕ}(w:Fin m → ℝ):Prop:=(∀i,0 ≤ w i) ∧ ∑i,w i = 1
end
end R533.Actual
end
section
namespace R533.Actual
open Finset Set
open scoped BigOperators
noncomputable section
def integerRelation {m r:ℕ}(A:Fin r → Fin m → ℤ)(u:Fin m → ℤ):Prop:=
  ∀j,∑i,u i*A j i = 0
def rankOneLattice {m r:ℕ}(A:Fin r → Fin m → ℤ)(k:Fin m → ℤ):Prop:=
  ∀u,integerRelation A u ↔ ∃c:ℤ,∀i,u i = c*k i
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def multiPhaseOrbit {m r:ℕ}(A:Fin r → Fin m → ℤ)(φ x:Fin m → ℝ):Prop:=
  ∃v:Fin r → ℝ,∀i,phaseCongruent (x i) (φ i+∑j,v j*(A j i:ℝ))
def truePhaseGuarantee {m r:ℕ}(A:Fin r → Fin m → ℤ):Set ℝ:=
  {c|∀w:Fin m → ℝ,probabilityWeights w → ∀φ:Fin m → ℝ,
    ∃x:Fin m → ℝ,multiPhaseOrbit A φ x ∧ c ≤ cosineWeight w x}
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def characterRows {m d:ℕ}(n:Fin m → Fin d → ℤ):Fin (d+1) → Fin m → ℤ:=
  Fin.cons (fun _=>1) (fun j i=>n i j)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def phaseValueSet {m r:ℕ}(A:Fin r → Fin m → ℤ)(w φ:Fin m → ℝ):Set ℝ:=
  {v|∃x:Fin m → ℝ,multiPhaseOrbit A φ x ∧ cosineWeight w x = v}
def actualPhaseF {m r:ℕ}(A:Fin r → Fin m → ℤ)(w φ:Fin m → ℝ):ℝ:=
  sSup (phaseValueSet A w φ)
def actualCL {m r:ℕ}(A:Fin r → Fin m → ℤ):ℝ:=
  sInf {v|∃w φ:Fin m → ℝ,probabilityWeights w ∧ actualPhaseF A w φ = v}
end
end R533.Actual
end
section
namespace R533.Actual
open Real MeasureTheory Set Metric Finset
open scoped BigOperators ENNReal ComplexConjugate
noncomputable section
def evalLaurent {m:ℕ}(n:Fin m → ℤ)(a:Fin m → ℂ)(z:ℂ):ℂ:=∑i,a i * z^(n i)
def coefficientMass {m:ℕ}(a:Fin m → ℂ):ℝ:=∑i,‖a i‖
def unitCircle:Set ℂ:= {z|‖z‖ = 1}
def laurentBound {m:ℕ}(n:Fin m → ℤ)(a:Fin m → ℂ)(M:ℝ):Prop:=
  ∀z:ℂ,‖z‖ = 1 → ‖evalLaurent n a z‖ ≤ M
def sidonBound {m:ℕ}(n:Fin m → ℤ)(C:ℝ):Prop:=
  ∀a:Fin m → ℂ,∀M:ℝ,laurentBound n a M → coefficientMass a ≤ C*M
def circleNorm {m:ℕ}(n:Fin m → ℤ)(a:Fin m → ℂ):ℝ:=
  sSup ((fun z:ℂ=>‖evalLaurent n a z‖) '' unitCircle)
def sidonConstant {m:ℕ}(n:Fin m → ℤ):ℝ:=sInf {C|sidonBound n C}
instance instFactLtRealOfNat_r533 : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
def haarLaurent {m:ℕ}(n:Fin m → ℤ)(a:Fin m → ℂ)(t:AddCircle (1:ℝ)):ℂ:=
  ∑i,a i * AddCircle.fourier (n i) t
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section
def realSign (s:ℂ):Prop:=s = 1 ∨ s = -1
def complexSign (s:ℂ):Prop:=‖s‖ = 1
def signOperatorBound {m:ℕ}(n:Fin m → ℤ)(S:ℂ → Prop)(C:ℝ):Prop:=
  ∀a:Fin m → ℂ,∀M:ℝ,laurentBound n a M  → 
    ∀s:Fin m → ℂ,(∀i,S (s i)) → laurentBound n (fun i=>s i*a i) (C*M)
def signOperatorConstant {m:ℕ}(n:Fin m → ℤ)(S:ℂ → Prop):ℝ:=
  sInf {C|signOperatorBound n S C}
end
end R533.Actual
end
section
namespace R533.Actual
open Real Complex Finset Set
open scoped BigOperators
noncomputable section
def cis (x:ℝ):ℂ:=Circle.exp x
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def fourTuple (A B H:ℕ):Fin 4 → ℤ:=![0,(A:ℤ),(B:ℤ),(H:ℤ)]
def normalizedTuple (A B H:ℕ):Prop:=0 < A ∧ A < B ∧ B < H ∧ Nat.gcd A (Nat.gcd B H) = 1 ∧ A+B ≤ H
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def affineRelation {m:ℕ}(n k:Fin m → ℤ):Prop:=
  (∑i,k i) = 0 ∧ (∑i,k i*n i) = 0
def rankTwoAffineLattice {m:ℕ}(n k b:Fin m → ℤ):Prop:=
  ∀u,affineRelation n u ↔ ∃p q:ℤ,∀i,u i = p*k i+q*b i
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def oneDimensionalRows {m:ℕ}(n:Fin m → ℤ):Fin 2 → Fin m → ℤ:=
  characterRows (fun i (_:Fin 1)=>n i)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section
def rowDistance {m:ℕ}(k b:Fin m → ℤ)(lam:ℝ):ℝ:=∑i,|(b i:ℝ)-lam*(k i:ℝ)|
def transverseDistance {m:ℕ}(k b:Fin m → ℤ):ℝ:=sInf (range (rowDistance k b))
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def affineBasis {m:ℕ}(n k b:Fin m → ℤ):Prop:=
  rankTwoAffineLattice n k b ∧ ∀p q:ℤ,(∀i,p*k i+q*b i = 0) → p = 0 ∧ q = 0
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def shortestAffineRelation {m:ℕ}(n k:Fin m  →  ℤ):Prop:=
  affineRelation n k ∧ (∃i,k i ≠ 0) ∧ 
    ∀u:Fin m  →  ℤ,affineRelation n u  →  (∃i,u i ≠ 0)  →  relationLength k ≤ relationLength u
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def circularDistance (t:ℝ):ℝ:=|wrappedAngle t|
theorem halfCircularDistance._proof_1 : Nat.AtLeastTwo ((1:ℕ)+1) := @Nat.instAtLeastTwoHAddOfNat (1:ℕ) (@Nat.instNeZeroSucc (0:ℕ))
def halfCircularDistance (α:ℝ):ℝ:=circularDistance ((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast halfCircularDistance._proof_1))*α)/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast halfCircularDistance._proof_1))
def missingAverage (g α s:ℝ):ℝ:=(cos (circularDistance (s-α)/g)+cos (circularDistance (s+α)/g))/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast halfCircularDistance._proof_1))
def missingAStar (g α:ℝ):ℝ:=sInf (range (missingAverage g α))
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def repeatedDifference {m:ℕ}(n:Fin m  →  ℤ):Prop:=
  ∃i j p q:Fin m,n i < n j ∧ n p < n q ∧ n j-n i = n q-n p ∧ (i ≠ p ∨ j ≠ q)
end
end R533.Actual
end
section
namespace R533.Actual
open Complex Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section
def circleDen(t:ℝ):ℂ:=1-(t:ℂ)*Complex.I
def circleRational(t:ℝ):ℂ:=(1+(t:ℂ)*Complex.I)/circleDen t
end
end R533.Actual
end
section
namespace R533.Actual
open Complex Finset
open scoped BigOperators
abbrev RationalComplex := ℚ × ℚ
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section
def secondSextic (s:ℝ):ℝ:=27*s^6-243*s^4+568*s^2-288
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
def branchCenter {m:ℕ}(k:Fin m → ℤ)(e:ℝ):Fin m → ℝ:=
  fun i=>e*(angleSign (k i)*(π/relationLength k))
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Filter Finset
open scoped BigOperators Topology
noncomputable section
def normalizedSidonValues:Set ℝ:={s|∃A B H:ℕ,normalizedTuple A B H ∧ sidonConstant (fourTuple A B H) = s}
def sidonAccumulation (x:ℝ):Prop:=∀ε:ℝ,0 < ε → ∃s ∈ normalizedSidonValues,s ≠ x ∧ |s-x| < ε
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
def fullSign {m:ℕ}(k:Fin m → ℤ):Fin m → ℝ:=fun i=>angleSign (k i)
def fullB0 {m:ℕ}(k b:Fin m → ℤ):Fin m → ℝ:=
  fun i=>(b i:ℝ)-(relationDot b (fullSign k)/(relationLength k:ℝ))*(k i:ℝ)
def fullM {m:ℕ}(k b:Fin m → ℤ):ℝ:=∑i,(fullB0 k b i)^2/relationWeight k i
def fullAlpha {m:ℕ}(k b:Fin m → ℤ):ℝ:=(π/(relationLength k:ℝ))*relationDot b (fullSign k)
def fullA {m:ℕ}(k b:Fin m → ℤ):ℝ:=halfCircularDistance (fullAlpha k b)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
theorem fullSidonLeading._proof_1 : Nat.AtLeastTwo ((1:ℕ)+1) := @Nat.instAtLeastTwoHAddOfNat (1:ℕ) (@Nat.instNeZeroSucc (0:ℕ))
def fullSidonLeading {m:ℕ}(k b:Fin m → ℤ):ℝ:=
  (cos (π/(relationLength k:ℝ)))⁻¹*(1+(π^2-fullA k b^2)/((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast fullSidonLeading._proof_1))*fullM k b))
end
end R533.Actual
end
section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section
inductive ContactExpr (F R U:Type*)
  | const : F → ContactExpr F R U
  | realVar : R → ContactExpr F R U
  | unitVar : U → ContactExpr F R U
  | invVar : U → ContactExpr F R U
  | add : ContactExpr F R U → ContactExpr F R U → ContactExpr F R U
  | mul : ContactExpr F R U → ContactExpr F R U → ContactExpr F R U
namespace ContactExpr
variable {F R U:Type*}
def eval {K:Type*}[Field F][Field K](ι:F→+*K)(x:R → K)(u:U → K):ContactExpr F R U → K
  | .const a=>ι a
  | .realVar i=>x i
  | .unitVar i=>u i
  | .invVar i=>(u i)⁻¹
  | .add p q=>eval ι x u p+eval ι x u q
  | .mul p q=>eval ι x u p*eval ι x u q
def partialR [Field F][DecidableEq R](j:R):ContactExpr F R U → ContactExpr F R U
  | .const _=>.const 0
  | .realVar i=>.const (if j = i then 1 else 0)
  | .unitVar _=>.const 0
  | .invVar _=>.const 0
  | .add p q=>.add (partialR j p) (partialR j q)
  | .mul p q=>.add (.mul (partialR j p) q) (.mul p (partialR j q))
def eulerU [Field F][DecidableEq U](j:U):ContactExpr F R U → ContactExpr F R U
  | .const _=>.const 0
  | .realVar _=>.const 0
  | .unitVar i=>if j = i then .unitVar i else .const 0
  | .invVar i=>if j = i then .mul (.const (-1)) (.invVar i) else .const 0
  | .add p q=>.add (eulerU j p) (eulerU j q)
  | .mul p q=>.add (.mul (eulerU j p) q) (.mul p (eulerU j q))
end ContactExpr
end
end R533.Actual
end
section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section
variable {F R U I K:Type*}[Field F][Field K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U]
def contactUnitValues (u:U → K)(z:K):Option U → K:=fun o=>o.elim z u
def contactEval (ι:F→+*K)(E:ContactExpr F R (Option U))(x:R → K)(u:U → K)(z:K):K:=
  E.eval ι x (contactUnitValues u z)
structure ActualContactCritical (ι:F→+*K)(E:ContactExpr F R (Option U))(x:R → K)(u:U → K)
    (z w:I → K)(T:K):Prop where
  unit_ne_zero:∀j,u j ≠ 0
  contact_ne_zero:∀i,z i ≠ 0
  contact_value:∀i,contactEval ι E x u (z i) = T
  contact_stationary:∀i,contactEval ι (E.eulerU none) x u (z i) = 0
  real_stationary:∀j,∑i,w i*contactEval ι (E.partialR j) x u (z i) = 0
  unit_stationary:∀j,∑i,w i*contactEval ι (E.eulerU (some j)) x u (z i) = 0
  weight_sum:∑i,w i = 1
end
end R533.Actual
end
section
namespace R533.Actual
open Polynomial MvPolynomial Finset
open scoped BigOperators
noncomputable section
abbrev ContactVariable (R U I:Type*):Type _:=R ⊕ ((U ⊕ I) ⊕ (I ⊕ Unit))
def contactRealVar {R U I:Type*}(r:R):ContactVariable R U I:=Sum.inl r
def contactInvertibleVar {R U I:Type*}(u:U ⊕ I):ContactVariable R U I:=Sum.inr (Sum.inl u)
def contactWeightVar {R U I:Type*}(i:I):ContactVariable R U I:=Sum.inr (Sum.inr (Sum.inl i))
def contactInverseVar {R U I:Type*}:ContactVariable R U I:=Sum.inr (Sum.inr (Sum.inr ()))
variable {F R U I K:Type*}[Field F][Field K][Fintype U][Fintype I][DecidableEq U][DecidableEq I]
abbrev ContactPolyType (F R U I:Type*)[Field F]:Type _:=MvPolynomial (ContactVariable R U I) F[X]
def contactUnitIndex (i:I)(j:Option U):U ⊕ I:=j.elim (Sum.inr i) Sum.inl
def contactInversePoly (u:U ⊕ I):ContactPolyType F R U I:=
  MvPolynomial.X contactInverseVar * ∏v ∈ (Finset.univ.erase u),MvPolynomial.X (contactInvertibleVar v)
def contactInvEquation : ContactPolyType F R U I:=
  MvPolynomial.X contactInverseVar * ∏v:U ⊕ I,MvPolynomial.X (contactInvertibleVar v) -1
def contactExprPolynomial (i:I):ContactExpr F R (Option U) → ContactPolyType F R U I
  | .const a=>MvPolynomial.C (Polynomial.C a)
  | .realVar r=>MvPolynomial.X (contactRealVar r)
  | .unitVar j=>MvPolynomial.X (contactInvertibleVar (contactUnitIndex i j))
  | .invVar j=>contactInversePoly (contactUnitIndex i j)
  | .add p q=>contactExprPolynomial i p+contactExprPolynomial i q
  | .mul p q=>contactExprPolynomial i p*contactExprPolynomial i q
end
end R533.Actual
end
section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section
variable {F R U I K:Type*}[Field F][Field K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]
def contactValueEquation (E:ContactExpr F R (Option U))(i:I):ContactPolyType F R U I:=
  contactExprPolynomial i E-MvPolynomial.C Polynomial.X
def contactStationaryEquation (E:ContactExpr F R (Option U))(i:I):ContactPolyType F R U I:=
  contactExprPolynomial i (E.eulerU none)
def contactRealGradientEquation (E:ContactExpr F R (Option U))(j:R):ContactPolyType F R U I:=
  ∑i,MvPolynomial.X (contactWeightVar i)*contactExprPolynomial i (E.partialR j)
def contactUnitGradientEquation (E:ContactExpr F R (Option U))(j:U):ContactPolyType F R U I:=
  ∑i,MvPolynomial.X (contactWeightVar i)*contactExprPolynomial i (E.eulerU (some j))
def contactWeightEquation : ContactPolyType F R U I:=
  (∑i:I,MvPolynomial.X (contactWeightVar i))-1
def contactPolynomialSystem (E:ContactExpr F R (Option U)):Set (ContactPolyType F R U I):=
  {contactInvEquation,contactWeightEquation} ∪
    Set.range (contactValueEquation (I:=I) E) ∪
    Set.range (contactStationaryEquation (I:=I) E) ∪
    Set.range (contactRealGradientEquation (I:=I) E) ∪
    Set.range (contactUnitGradientEquation (I:=I) E)
end
end R533.Actual
end
section
namespace R533.Actual
open Complex Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section
namespace ContactExpr
variable {F R U:Type*}[Field F]
def natPower (p:ContactExpr F R U):ℕ → ContactExpr F R U
  | 0=>.const 1
  | n+1=>.mul (natPower p n) p
def intUnitPower (i:U):ℤ → ContactExpr F R U
  | .ofNat n=>natPower (.unitVar i) n
  | .negSucc n=>natPower (.invVar i) (n+1)
def listExprSum {J:Type*}(p:J → ContactExpr F R U):List J → ContactExpr F R U
  | []=>.const 0
  | j::l=>.add (p j) (listExprSum p l)
def finiteExprSum {J:Type*}[Fintype J](p:J → ContactExpr F R U):ContactExpr F R U:=
  listExprSum p Finset.univ.toList
end ContactExpr
abbrev FourContactExpr:=ContactExpr ℚ (Fin 3) (Option (Fin 2))
def fourContactWeight (i:Fin 4):FourContactExpr:=
  Fin.cases (.add (.const 1) (.mul (.const (-1)) (ContactExpr.finiteExprSum ContactExpr.realVar)))
    ContactExpr.realVar i
def fourContactPhase (i:Fin 4)(inv:Bool):FourContactExpr:=
  ![.const 1,.const 1,
    if inv then .invVar (some 0) else .unitVar (some 0),
    if inv then .invVar (some 1) else .unitVar (some 1)] i
def fourContactE (n:Fin 4 → ℤ):FourContactExpr:=
  ContactExpr.finiteExprSum (fun i:Fin 4=>ContactExpr.finiteExprSum (fun j:Fin 4=>
    .mul (.mul (.mul (.mul (fourContactWeight i) (fourContactWeight j)) (fourContactPhase i false))
       (fourContactPhase j true)) (ContactExpr.intUnitPower none (n i-n j))))
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
def rationalLPGrid (N:ℕ):Set ℂ:=
  {z|∃j:ℤ,-(N:ℤ) ≤ j ∧ j < (N:ℤ) ∧ 
    ∃e:ℂ,(e = 1 ∨ e =  -1) ∧ z = e*circleRational ((j:ℝ)/(N:ℝ))}
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1200000
def rationalLPFeasible (n:Fin 4 → ℤ)(N:ℕ)(a:Fin 4 → ℂ):Prop:=
  ∀z ∈ rationalLPGrid N,∀ω ∈ rationalLPGrid N,(ω*evalLaurent n a z).re ≤ 1
end
end R533.Actual
end
section
noncomputable section
namespace R533.Actual
namespace ContactExpr
variable {F R U : Type*} [Field F]
end ContactExpr
end R533.Actual
end
section
namespace R533.Actual
open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate
noncomputable section
abbrev Torus := AddCircle (1:ℝ)
def haarLp (p:ℝ≥0∞)(f:Torus → ℂ):ℝ:=lpNorm f p AddCircle.haarAddCircle
end
end R533.Actual
end
section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section
def contactFace (n:Fin 4 → ℤ)(j:Fin 4):Fin 3 → ℤ:=n∘j.succAbove
def contactFaceHeight (n:Fin 3 → ℤ):ℕ:=
  (n 2-n 0).natAbs / Int.gcd (n 1-n 0) (n 2-n 0)
theorem contactFaceFactor._proof_1 : Nat.AtLeastTwo ((1:ℕ)+1) := @Nat.instAtLeastTwoHAddOfNat (1:ℕ) (@Nat.instNeZeroSucc (0:ℕ))
set_option raw.check true in
def contactFaceFactor : raw⟦ ∀ (h : @Nat), (@Polynomial.{0} @Rat @Rat.semiring) ⟧ := raw⟦ raw_let $Polynomial_1 := (@Polynomial.{0} @Rat);
raw_let $toSemiring := (@CommSemiring.toSemiring.{0} @Rat (@CommRing.toCommSemiring.{0} @Rat @Rat.commRing));
raw_let $Polynomial := ($Polynomial_1 $toSemiring);
raw_let $Polynomial_2 := ($Polynomial_1 @Rat.semiring);
raw_let $toAddGroupWithOne := (@Ring.toAddGroupWithOne.{0} $Polynomial (@AddMonoidAlgebra.ring.{0, 0} @Rat @Nat (@DivisionRing.toRing.{0} @Rat @Rat.instDivisionRing) @Nat.instAddMonoid));
raw_let $ofNat := (@OfNat.ofNat.{0} $Polynomial);
raw_let $zero := (@AddMonoidAlgebra.zero.{0, 0} @Rat @Nat);
raw_let $toZero := (@MulZeroClass.toZero.{0} @Nat @Nat.instMulZeroClass);
fun (h : @Nat) => (@HAdd.hAdd.{0, 0, 0} $Polynomial $Polynomial_2 $Polynomial (@instHAdd.{0} $Polynomial (@Distrib.toAdd.{0} $Polynomial (@instDistribOfSemiring.{0} $Polynomial (@AddMonoidAlgebra.semiring.{0, 0} @Rat @Nat $toSemiring @Nat.instAddMonoid)))) (@Polynomial.comp.{0} @Rat $toSemiring (@Polynomial.Chebyshev.T.{0} @Rat @Rat.commRing (@Nat.cast.{0} @Int @instNatCastInt h)) <| @HSub.hSub.{0, 0, 0} $Polynomial $Polynomial $Polynomial (@instHSub.{0} $Polynomial (@SubNegMonoid.toSub.{0} $Polynomial (@AddGroup.toSubNegMonoid.{0} $Polynomial (@AddGroupWithOne.toAddGroup.{0} $Polynomial $toAddGroupWithOne)))) (@HMul.hMul.{0, 0, 0} $Polynomial $Polynomial $Polynomial (@instHMul.{0} $Polynomial (@AddMonoidAlgebra.instMul.{0, 0} @Rat @Nat $toSemiring @instAddNat)) ($ofNat 2 (@instOfNatAtLeastTwo.{0} $Polynomial 2 (@AddMonoidWithOne.toNatCast.{0} $Polynomial (@AddGroupWithOne.toAddMonoidWithOne.{0} $Polynomial $toAddGroupWithOne)) @R533.Actual.contactFaceFactor._proof_1)) (@Polynomial.X.{0} @Rat $toSemiring)) <| $ofNat 1 <| @One.toOfNat1.{0} $Polynomial <| $zero $toSemiring $toZero) (@OfNat.ofNat.{0} $Polynomial_2 1 (@One.toOfNat1.{0} $Polynomial_2 ($zero @Rat.semiring $toZero)))) ⟧
end
end R533.Actual
end
section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section
variable {F K R U I:Type*}[Field F][DecidableEq F][Field K][CharZero F][CharZero K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]
def contactEliminationIdeal (E:ContactExpr F R (Option U)):Ideal F[X]:=
  (Ideal.span (contactPolynomialSystem (I:=I) E)).comap (MvPolynomial.C (σ:=ContactVariable R U I))
def contactEliminationGenerator (E:ContactExpr F R (Option U)):F[X]:=
  Submodule.IsPrincipal.generator (contactEliminationIdeal (I:=I) E)
attribute [-instance] IsDomain.of_isSimpleRing IsPrincipalIdealRing.of_isSimpleRing in
def contactExactEliminant (E:ContactExpr F R (Option U)):F[X]:=
  UniqueFactorizationMonoid.radical (contactEliminationGenerator (I:=I) E)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter Metric
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000
def rationalLPPolytope (n:Fin 4 → ℤ)(N:ℕ):Set (Fin 4 → ℂ):={a|rationalLPFeasible n N a}
def rationalLPObjective (ξ η:ℂ)(a:Fin 4 → ℂ):ℝ:=(a 0+a 1+ξ*a 2+η*a 3).re
def rationalLPDomain (n:Fin 4 → ℤ)(N:ℕ):Set ((ℂ × ℂ) × (Fin 4 → ℂ)):=
  (rationalLPGrid N ×ˢ rationalLPGrid N) ×ˢ rationalLPPolytope n N
def rationalLPV (n:Fin 4 → ℤ)(N:ℕ):ℝ:=
  sSup ((fun p:((ℂ × ℂ) × (Fin 4 → ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2) '' rationalLPDomain n N)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators
noncomputable section
def realLPCoord (a:Fin 4 → ℂ):Fin 4 × Bool → ℝ:=
  fun p=>if p.2 then (a p.1).im else (a p.1).re
def realLPRow (q:Fin 4 → RationalComplex)(x:Fin 4 × Bool → ℝ):ℝ:=
  ∑i,(((q i).1:ℝ)*x (i,false)-((q i).2:ℝ)*x (i,true))
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
def rationalLPLower (A B H N:ℕ):ℝ:=
  max 1 ((1-((H:ℝ)+1)^2/(N:ℝ)^2)*rationalLPV (fourTuple A B H) N)
theorem rationalLPUpper._proof_1 : Nat.AtLeastTwo ((1:ℕ)+1) := @Nat.instAtLeastTwoHAddOfNat (1:ℕ) (@Nat.instNeZeroSucc (0:ℕ))
def rationalLPUpper (A B H N:ℕ):ℝ:=
  min (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast rationalLPUpper._proof_1)) (rationalLPV (fourTuple A B H) N/(1-1/((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast rationalLPUpper._proof_1))*(N:ℝ)^2)))
end
end R533.Actual
end
section
namespace R533.Actual
open Polynomial Finset Set Real
open scoped BigOperators
noncomputable section
def actualFourEliminantFactor (n:Fin 4 → ℤ)(m:ℕ):ℚ[X]:=
  contactExactEliminant (I:=Fin m) (fourContactE n)
def actualFourRawCandidate (A B H:ℕ):ℚ[X]:=
  (X-1)*
  (∏j:Fin 4,contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j)))*
  (∏m ∈ Finset.Icc 2 (min 6 H),actualFourEliminantFactor (fourTuple A B H) m)
attribute [-instance] IsDomain.of_isSimpleRing IsPrincipalIdealRing.of_isSimpleRing in
def actualFourCandidate (A B H:ℕ):ℚ[X]:=
  UniqueFactorizationMonoid.radical (actualFourRawCandidate A B H)
end
end R533.Actual
end
section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
def supportingTripleGcd (A B H:ℕ)(j:Fin 4):ℕ:=
  ![Nat.gcd (H-B) (Nat.gcd (H-A) (B-A)),Nat.gcd (H-B) (Nat.gcd H B),
    Nat.gcd (H-A) (Nat.gcd H A),Nat.gcd (B-A) (Nat.gcd B A)] j
end
end R533.Actual
end
section
namespace R533.Actual
open Finset
def hasLargeAP (n:Fin 4 → ℤ):Prop:=∃p q r:Fin 4,n p < n q ∧ n q < n r ∧ n q-n p = n r-n q ∧ 4 ≤ n q-n p
end R533.Actual
end
section
namespace R533.Actual
open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate
noncomputable section
def signLpBound {m:ℕ}(n:Fin m → ℤ)(S:ℂ → Prop)(p:ℝ≥0∞)(C:ℝ):Prop:=
  ∀a:Fin m → ℂ,∀s:Fin m → ℂ,(∀i,S (s i)) → 
    haarLp p (haarLaurent n (fun i=>s i*a i)) ≤ C*haarLp p (haarLaurent n a)
def signLpConstant {m:ℕ}(n:Fin m → ℤ)(S:ℂ → Prop)(p:ℝ≥0∞):ℝ:=
  sInf {C:ℝ|signLpBound n S p C}
end
end R533.Actual
end


namespace PalomarR533
open R533.Actual R533.Actual.ContactExpr Real Finset Set Polynomial
open scoped BigOperators ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 4000000


/-- The manuscript Laurent monomial degree. The inductive recursor makes the
independent statement declaration insensitive to the elaborator's matcher
sharing; Solution proves exact equality with the original syntax degree. -/
def literalSyntaxDegree {F R U:Type*} (r:R → ℕ) (u v:U → ℕ) :
    ContactExpr F R U  →  ℕ :=
  ContactExpr.rec (motive := fun _ => ℕ)
    (fun _ => 0) r u v (fun _ _ a b => max a b) (fun _ _ a b => a+b)

def literalClearNeg {F R U:Type*} (E:ContactExpr F R (Option U)) : ℕ :=
  literalSyntaxDegree (fun _ => 0) (fun _ => 0) (fun i => i.elim 1 (fun _ => 0)) E

def literalClearPos {F R U:Type*} (E:ContactExpr F R (Option U)) : ℕ :=
  literalSyntaxDegree (fun _ => 0) (fun i => i.elim 1 (fun _ => 0)) (fun _ => 0) E

def literalClearBase {F R U:Type*} (E:ContactExpr F R (Option U)) : ℕ :=
  literalSyntaxDegree (fun _ => 1) (fun i => i.elim 0 (fun _ => 1))
    (fun i => i.elim 0 (fun _ => 1)) E

theorem theorem_1_1:
    ∃C0:ℝ,
    sidonConstant (fourTuple 1 2 3) = 5/3 ∧ 
    sidonConstant (fourTuple 1 2 4) = C0 ∧ 
    sidonConstant (fourTuple 1 3 4) = (1+Real.sqrt 5)/2 ∧ 
    (1+Real.sqrt 5)/2 < C0 ∧ C0 < 5/3 ∧ 
    (165409/100000:ℝ) < C0 ∧ C0 < 1655/1000 ∧ 
    secondSextic C0 = 0 ∧ 
    (∀s:ℝ,(165409/100000:ℝ) < s →  s < 1655/1000 →  secondSextic s = 0 → s = C0) ∧ 
    (∀ A B H:ℕ,normalizedTuple A B H → 
      ¬(A = 1 ∧ B = 2 ∧ H = 3) → ¬(A = 1 ∧ B = 2 ∧ H = 4) → ¬(A = 1 ∧ B = 3 ∧ H = 4) → 
      sidonConstant (fourTuple A B H) < (1+Real.sqrt 5)/2) ∧ 
    (∀ A B H:ℕ,normalizedTuple A B H → 
      (¬repeatedDifference (fourTuple A B H) →  sidonConstant (fourTuple A B H) < Real.sqrt 2) ∧ 
      (repeatedDifference (fourTuple A B H) →  Real.sqrt 2 ≤ sidonConstant (fourTuple A B H)) ∧ 
      (sidonConstant (fourTuple A B H) = Real.sqrt 2 ↔ hasLargeAP (fourTuple A B H))) := by
  sorry

theorem theorem_1_1_normalization (n:Fin 4 → ℤ)(hn:Function.Injective n):
    ∃A B H:ℕ,normalizedTuple A B H ∧ 
      sidonConstant n = sidonConstant (fourTuple A B H) ∧ 
      (repeatedDifference n ↔ repeatedDifference (fourTuple A B H)) := by
  sorry

theorem theorem_1_1_all_sets (n:Fin 4 → ℤ)(hn:Function.Injective n):
    (¬repeatedDifference n → sidonConstant n < Real.sqrt 2) ∧ 
    (repeatedDifference n → Real.sqrt 2 ≤ sidonConstant n) := by
  sorry

theorem sidon_definition_maximum {m:ℕ}(hm:0 < m)(n:Fin m → ℤ)(hn:Function.Injective n):
    ∃a:Fin m → ℂ,coefficientMass a = 1 ∧ 0 < circleNorm n a ∧ 
      sidonConstant n = coefficientMass a/circleNorm n a ∧ 
      ∀b:Fin m → ℂ,b ≠ 0 → coefficientMass b/circleNorm n b ≤ sidonConstant n := by
  sorry

theorem theorem_1_2:
    ∃C:ℕ,0 < C ∧ ∀A B H:ℕ,normalizedTuple A B H → 
      (actualFourCandidate A B H).natDegree ≤ C*H^6 ∧ 
      actualFourCandidate A B H ≠ 0 ∧ Squarefree (actualFourCandidate A B H) ∧ 
      (actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) ((sidonConstant (fourTuple A B H))⁻¹^2) = 0 ∧ 
      ∃m:ℕ,∀k:ℕ,m ≤ k → 
        let N:ℕ:=(H+2)*2^k
        {x:ℝ|(actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) x = 0}∩
          Icc ((rationalLPUpper A B H N)⁻¹^2) ((rationalLPLower A B H N)⁻¹^2) = 
          {(sidonConstant (fourTuple A B H))⁻¹^2} := by
  sorry

theorem theorem_1_2_interval {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    1 ≤ rationalLPLower A B H N ∧ rationalLPLower A B H N ≤ sidonConstant (fourTuple A B H) ∧ 
    sidonConstant (fourTuple A B H) ≤ rationalLPUpper A B H N ∧ rationalLPUpper A B H N ≤ 2 := by
  sorry

theorem theorem_1_2_constraint_row {A B H N:ℕ}{z ω:ℂ}(hz:z ∈ rationalLPGrid N)(hω:ω ∈ rationalLPGrid N):
    ∃q:Fin 4 → RationalComplex,∀a:Fin 4 → ℂ,
      (ω*evalLaurent (fourTuple A B H) a z).re = realLPRow q (realLPCoord a) := by
  sorry

theorem theorem_1_2_objective_row {N:ℕ}{ξ η:ℂ}(hξ:ξ ∈ rationalLPGrid N)(hη:η ∈ rationalLPGrid N):
    ∃q:Fin 4 → RationalComplex,∀a:Fin 4 → ℂ,
      rationalLPObjective ξ η a = realLPRow q (realLPCoord a) := by
  sorry

theorem theorem_1_2_optimum {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    IsGreatest ((fun p:((ℂ × ℂ) × (Fin 4 → ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2) ''
      rationalLPDomain (fourTuple A B H) N) (rationalLPV (fourTuple A B H) N) := by
  sorry

theorem theorem_1_2_rational_optimum {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    ∃r:ℚ,(r:ℝ) = rationalLPV (fourTuple A B H) N := by
  sorry

theorem theorem_1_3_accumulation (x:ℝ):sidonAccumulation x ↔ 
    x = 1 ∨ ∃j:ℕ,2 ≤ j ∧ x = (cos (π/(2*j)))⁻¹ := by
  sorry

theorem theorem_1_3_all_sets:
    normalizedSidonValues = {s:ℝ|∃n:Fin 4 → ℤ,Function.Injective n ∧ sidonConstant n = s} := by
  sorry

theorem theorem_1_3_fixed_rate {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4 → ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hH:4*relationLength k ≤ H):
    0 ≤ sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹ ∧ 
    sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹ ≤ 
      π^2*(relationLength k:ℝ)^2/(2*(H:ℝ)^2) := by
  sorry

theorem theorem_1_3_growing_rate {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4 → ℤ}(h:shortestAffineRelation (fourTuple A B H) k)
    (hl:10 ≤ relationLength k):
    2/(relationLength k:ℝ)^2 ≤ sidonConstant (fourTuple A B H)-1 ∧ 
    sidonConstant (fourTuple A B H)-1 ≤ 5*π^2/(relationLength k:ℝ)^2 := by
  sorry

theorem theorem_1_3_sharp (j:ℕ)(hj:2 ≤ j):
    ∃C > 0,∃K > 0,∀M:ℕ,2*j*j+8*j+1 ≤ M → 
      let H:=M+j-1
      C/(H:ℝ)^2 ≤ sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹ ∧ 
      sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹ ≤ K/(H:ℝ)^2 := by
  sorry

theorem theorem_1_3_leading (k:Fin 4 → ℤ)(hl:4 ≤ relationLength k)(hk:∀i,k i ≠ 0):
    ∃C D0:ℝ,0 < C ∧ 1 ≤ D0 ∧ ∀A B H:ℕ,normalizedTuple A B H → ∀b:Fin 4 → ℤ,
      rankTwoAffineLattice (fourTuple A B H) k b → D0 ≤ transverseDistance k b → 
      |sidonConstant (fourTuple A B H)-fullSidonLeading k b| ≤ C*(transverseDistance k b)⁻¹^3 := by
  sorry

theorem theorem_1_3_real_phases (k:Fin 4 → ℤ)(hl:4 ≤ relationLength k)(hk:∀i,k i ≠ 0):
    ∃H0:ℝ,0 < H0 ∧ ∀A B H:ℕ,normalizedTuple A B H → shortestAffineRelation (fourTuple A B H) k → 
      H0 ≤ (H:ℝ) → ∀a:Fin 4 → ℂ,a ≠ 0 → 
      coefficientMass a = sidonConstant (fourTuple A B H)*circleNorm (fourTuple A B H) a → 
      ∃s t:ℝ,∀i:Fin 4,(cis (s+(fourTuple A B H i:ℝ)*t)*a i).im = 0 := by
  sorry

theorem theorem_1_4:
    (∀k:ℕ,k = 1 ∨ k = 2 → signOperatorConstant (fourTuple k 3 6) realSign = Real.sqrt 2 ∧ 
      Real.sqrt 2 < signOperatorConstant (fourTuple k 3 6) complexSign) ∧ 
    (∀m:ℕ,0 < m → m ≤ 3 → ∀n:Fin m → ℤ,Function.Injective n → 
      signOperatorConstant n realSign = signOperatorConstant n complexSign) ∧ 
    (∀p:ℝ,10000 ≤ p → 
      signLpConstant (fourTuple 2 3 6) realSign (ENNReal.ofReal p) < 
      signLpConstant (fourTuple 2 3 6) complexSign (ENNReal.ofReal p)) := by
  sorry

theorem lemma_2_1 {m d:ℕ}(n:Fin m → Fin d → ℤ)(hn:Function.Injective n)
    (k:Fin m → ℤ)(hk:∃i,k i ≠ 0)(h:rankOneLattice (characterRows n) k):
    Even (relationLength k) ∧ 4 ≤ relationLength k ∧ 
    IsGreatest (truePhaseGuarantee (characterRows n)) (cos (π/relationLength k)) ∧ 
    ∀φ:Fin m → ℝ,relationDot k φ = π → 
      (∃x:Fin m → ℝ,multiPhaseOrbit (characterRows n) φ x ∧ 
        cosineWeight (relationWeight k) x = cos (π/relationLength k)) ∧ 
      ∀x:Fin m → ℝ,multiPhaseOrbit (characterRows n) φ x → 
        cosineWeight (relationWeight k) x ≤ cos (π/relationLength k) ∧ 
        (cosineWeight (relationWeight k) x = cos (π/relationLength k) → 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (angleSign (k i)*(π/relationLength k))) ∨ 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k))))) := by
  sorry

theorem lemma_2_1_minimax {m d:ℕ}(n:Fin m → Fin d → ℤ)(hn:Function.Injective n)
    (k:Fin m → ℤ)(hk:∃i,k i ≠ 0)(h:rankOneLattice (characterRows n) k):
    actualCL (characterRows n) = cos (π/relationLength k) ∧ 
    ∀φ:Fin m → ℝ,relationDot k φ = π → 
      actualPhaseF (characterRows n) (relationWeight k) φ = cos (π/relationLength k) ∧ 
      ∀x:Fin m → ℝ,multiPhaseOrbit (characterRows n) φ x → 
        cosineWeight (relationWeight k) x = cos (π/relationLength k) → 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (angleSign (k i)*(π/relationLength k))) ∨ 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k)))) := by
  sorry

theorem lemma_3_1 (k:Fin 4 → ℤ)(hl:4 ≤ relationLength k)(hEven:Even (relationLength k))
    (j:Fin 4)(hj:k j = 0)(hsupp:∀i,i ≠ j → k i ≠ 0):
    ∃C > 0,∃D₀ > 0,∀A B H:ℕ,∀b:Fin 4 → ℤ,normalizedTuple A B H → 
      shortestAffineRelation (fourTuple A B H) k → affineBasis (fourTuple A B H) k b → 
      ∀g:ℤ,0 < g → b j = g → 
      let c:=cos (π/relationLength k)
      let α:=relationDot b (branchCenter k 1)
      let v:=missingAStar (g:ℝ) α
      let D:=transverseDistance k b
      let cL:=actualCL (oneDimensionalRows (fourTuple A B H))
      g.toNat = supportingTripleGcd A B H j  ∧ 
      (relationLength k ≤ g.toNat → cL = c) ∧ 
      (g.toNat < relationLength k → 
        (g = 1 → v =  -|cos α|) ∧ 
        (2 ≤ g → v = (cos (π/(g:ℝ))+cos ((π-2*halfCircularDistance α)/(g:ℝ)))/2) ∧ 
        v ≠ c ∧ 
        (v < c → cL < c ∧ C/D^2 ≤ c-cL ∧ c-cL ≤ π^2/(2*D^2)) ∧ 
        (c < v → D₀ ≤ D → cL = c)) := by
  sorry

theorem lemma_9_1_uniform_degree (d B:ℕ):
    ∃C:ℕ,0 < C ∧ ∀r u m:ℕ,r+u ≤ d → m ≤ d+1 → 
      ∀(E:ContactExpr ℚ (Fin r) (Option (Fin u)))(H:ℕ),
      literalClearNeg E ≤ H → literalClearPos E ≤ H → literalClearBase E ≤ B → 
      {t:ℂ|∃x:Fin r → ℂ,∃v:Fin u → ℂ,∃z w:Fin m → ℂ,
        ActualContactCritical (algebraMap ℚ ℂ) E x v z w t}.ncard ≤ C*(H+1)^m := by
  sorry

section
variable {F K R U I:Type*}[Field F][DecidableEq F][CharZero F]
  [Field K][IsAlgClosed K][CharZero K][Algebra F K]
  [Fintype R][Fintype U][Fintype I][DecidableEq R][DecidableEq U][DecidableEq I]

theorem lemma_9_1_projection (E:ContactExpr F R (Option U)):
    (contactExactEliminant (I:=I) E).Monic  ∧  contactExactEliminant (I:=I) E ≠ 0  ∧ 
    Squarefree (contactExactEliminant (I:=I) E)  ∧ 
    (∀t:K,(contactExactEliminant (I:=I) E).eval₂ (algebraMap F K) t = 0  ↔ 
       ∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t)  ∧ 
    {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}.Finite := by
  sorry

theorem lemma_9_1_degree (B:ℕ):
    ∃C:ℕ,0 < C ∧ ∀(E:ContactExpr F R (Option U))(H:ℕ),
      literalClearNeg E ≤ H → literalClearPos E ≤ H → literalClearBase E ≤ B → 
      {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}.ncard
         ≤ C*(H+1)^Fintype.card I := by
  sorry

theorem lemma_9_1_exact_degree (E:ContactExpr F R (Option U)):
    (contactExactEliminant (I:=I) E).natDegree = 
      {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}.ncard := by
  sorry

end
end
end PalomarR533
