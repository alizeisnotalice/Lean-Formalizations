module
public import Mathlib
public import R533

@[expose] public section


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


/-- All Laurent expressions have precisely the original degree, not a
larger bounding surrogate. -/
theorem literalSyntaxDegree_eq {F R U:Type*} [Field F] (r:R → ℕ) (u v:U → ℕ)
    (E:ContactExpr F R U) :
    literalSyntaxDegree r u v E  =  ContactExpr.syntaxDegree r u v E := by
  induction E with
  | const _ => rfl
  | realVar _ => rfl
  | unitVar _ => rfl
  | invVar _ => rfl
  | add p q hp hq =>
    change max (literalSyntaxDegree r u v p) (literalSyntaxDegree r u v q)  =  _
    simp only [ContactExpr.syntaxDegree, hp, hq]
  | mul p q hp hq =>
    change literalSyntaxDegree r u v p + literalSyntaxDegree r u v q  =  _
    simp only [ContactExpr.syntaxDegree, hp, hq]

theorem literalClearNeg_eq {F R U:Type*} [Field F] (E:ContactExpr F R (Option U)) :
    literalClearNeg E  =  ContactExpr.clearNeg E :=
  literalSyntaxDegree_eq _ _ _ E

theorem literalClearPos_eq {F R U:Type*} [Field F] (E:ContactExpr F R (Option U)) :
    literalClearPos E  =  ContactExpr.clearPos E :=
  literalSyntaxDegree_eq _ _ _ E

theorem literalClearBase_eq {F R U:Type*} [Field F] (E:ContactExpr F R (Option U)) :
    literalClearBase E  =  ContactExpr.clearBase E :=
  literalSyntaxDegree_eq _ _ _ E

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
  exact ⟨secondValue, actual_theorem11⟩

theorem theorem_1_1_normalization (n:Fin 4 → ℤ)(hn:Function.Injective n):
    ∃A B H:ℕ,normalizedTuple A B H ∧ 
      sidonConstant n = sidonConstant (fourTuple A B H) ∧ 
      (repeatedDifference n ↔ repeatedDifference (fourTuple A B H)) := by
  exact actual_four_universal_normalization n hn

theorem theorem_1_1_all_sets (n:Fin 4 → ℤ)(hn:Function.Injective n):
    (¬repeatedDifference n → sidonConstant n < Real.sqrt 2) ∧ 
    (repeatedDifference n → Real.sqrt 2 ≤ sidonConstant n) := by
  exact actual_four_universal_threshold n hn

theorem sidon_definition_maximum {m:ℕ}(hm:0 < m)(n:Fin m → ℤ)(hn:Function.Injective n):
    ∃a:Fin m → ℂ,coefficientMass a = 1 ∧ 0 < circleNorm n a ∧ 
      sidonConstant n = coefficientMass a/circleNorm n a ∧ 
      ∀b:Fin m → ℂ,b ≠ 0 → coefficientMass b/circleNorm n b ≤ sidonConstant n := by
  exact sidonConstant_maximum_ratio hm n hn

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
  exact actual_theorem12

theorem theorem_1_2_interval {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    1 ≤ rationalLPLower A B H N ∧ rationalLPLower A B H N ≤ sidonConstant (fourTuple A B H) ∧ 
    sidonConstant (fourTuple A B H) ≤ rationalLPUpper A B H N ∧ rationalLPUpper A B H N ≤ 2 := by
  exact actual_LP_interval hn hN

theorem theorem_1_2_constraint_row {A B H N:ℕ}{z ω:ℂ}(hz:z ∈ rationalLPGrid N)(hω:ω ∈ rationalLPGrid N):
    ∃q:Fin 4 → RationalComplex,∀a:Fin 4 → ℂ,
      (ω*evalLaurent (fourTuple A B H) a z).re = realLPRow q (realLPCoord a) := by
  exact rationalLP_constraint_row hz hω

theorem theorem_1_2_objective_row {N:ℕ}{ξ η:ℂ}(hξ:ξ ∈ rationalLPGrid N)(hη:η ∈ rationalLPGrid N):
    ∃q:Fin 4 → RationalComplex,∀a:Fin 4 → ℂ,
      rationalLPObjective ξ η a = realLPRow q (realLPCoord a) := by
  exact rationalLP_objective_row hξ hη

theorem theorem_1_2_optimum {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    IsGreatest ((fun p:((ℂ × ℂ) × (Fin 4 → ℂ)) =>rationalLPObjective p.1.1 p.1.2 p.2) ''
      rationalLPDomain (fourTuple A B H) N) (rationalLPV (fourTuple A B H) N) := by
  exact rationalLPV_greatest hn hN

theorem theorem_1_2_rational_optimum {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1 < N):
    ∃r:ℚ,(r:ℝ) = rationalLPV (fourTuple A B H) N := by
  exact rationalLPV_is_rational hn hN

theorem theorem_1_3_accumulation (x:ℝ):sidonAccumulation x ↔ 
    x = 1 ∨ ∃j:ℕ,2 ≤ j ∧ x = (cos (π/(2*j)))⁻¹ := by
  exact actual_sidon_accumulation_iff x

theorem theorem_1_3_all_sets:
    normalizedSidonValues = {s:ℝ|∃n:Fin 4 → ℤ,Function.Injective n ∧ sidonConstant n = s} := by
  exact normalizedSidonValues_all_frequency_sets

theorem theorem_1_3_fixed_rate {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4 → ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hH:4*relationLength k ≤ H):
    0 ≤ sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹ ∧ 
    sidonConstant (fourTuple A B H)-(cos (π/relationLength k))⁻¹ ≤ 
      π^2*(relationLength k:ℝ)^2/(2*(H:ℝ)^2) := by
  exact actual_fixed_relation_upper hn hk hH

theorem theorem_1_3_growing_rate {A B H:ℕ}(hn:normalizedTuple A B H)
    {k:Fin 4 → ℤ}(h:shortestAffineRelation (fourTuple A B H) k)
    (hl:10 ≤ relationLength k):
    2/(relationLength k:ℝ)^2 ≤ sidonConstant (fourTuple A B H)-1 ∧ 
    sidonConstant (fourTuple A B H)-1 ≤ 5*π^2/(relationLength k:ℝ)^2 := by
  exact actual_growing_relation_bounds hn h hl

theorem theorem_1_3_sharp (j:ℕ)(hj:2 ≤ j):
    ∃C > 0,∃K > 0,∀M:ℕ,2*j*j+8*j+1 ≤ M → 
      let H:=M+j-1
      C/(H:ℝ)^2 ≤ sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹ ∧ 
      sidonConstant (fourTuple 1 M H)-(cos (π/(2*j)))⁻¹ ≤ K/(H:ℝ)^2 := by
  exact actual_sharp_order_all_secants j hj

theorem theorem_1_3_leading (k:Fin 4 → ℤ)(hl:4 ≤ relationLength k)(hk:∀i,k i ≠ 0):
    ∃C D0:ℝ,0 < C ∧ 1 ≤ D0 ∧ ∀A B H:ℕ,normalizedTuple A B H → ∀b:Fin 4 → ℤ,
      rankTwoAffineLattice (fourTuple A B H) k b → D0 ≤ transverseDistance k b → 
      |sidonConstant (fourTuple A B H)-fullSidonLeading k b| ≤ C*(transverseDistance k b)⁻¹^3 := by
  exact actual_fullSupport_Sidon_leading k hl hk

theorem theorem_1_3_real_phases (k:Fin 4 → ℤ)(hl:4 ≤ relationLength k)(hk:∀i,k i ≠ 0):
    ∃H0:ℝ,0 < H0 ∧ ∀A B H:ℕ,normalizedTuple A B H → shortestAffineRelation (fourTuple A B H) k → 
      H0 ≤ (H:ℝ) → ∀a:Fin 4 → ℂ,a ≠ 0 → 
      coefficientMass a = sidonConstant (fourTuple A B H)*circleNorm (fourTuple A B H) a → 
      ∃s t:ℝ,∀i:Fin 4,(cis (s+(fourTuple A B H i:ℝ)*t)*a i).im = 0 := by
  exact actual_fixed_fullSupport_eventual_real k hl hk

theorem theorem_1_4:
    (∀k:ℕ,k = 1 ∨ k = 2 → signOperatorConstant (fourTuple k 3 6) realSign = Real.sqrt 2 ∧ 
      Real.sqrt 2 < signOperatorConstant (fourTuple k 3 6) complexSign) ∧ 
    (∀m:ℕ,0 < m → m ≤ 3 → ∀n:Fin m → ℤ,Function.Injective n → 
      signOperatorConstant n realSign = signOperatorConstant n complexSign) ∧ 
    (∀p:ℝ,10000 ≤ p → 
      signLpConstant (fourTuple 2 3 6) realSign (ENNReal.ofReal p) < 
      signLpConstant (fourTuple 2 3 6) complexSign (ENNReal.ofReal p)) := by
  exact actual_theorem14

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
  exact actual_lemma21 n hn k hk h

theorem lemma_2_1_minimax {m d:ℕ}(n:Fin m → Fin d → ℤ)(hn:Function.Injective n)
    (k:Fin m → ℤ)(hk:∃i,k i ≠ 0)(h:rankOneLattice (characterRows n) k):
    actualCL (characterRows n) = cos (π/relationLength k) ∧ 
    ∀φ:Fin m → ℝ,relationDot k φ = π → 
      actualPhaseF (characterRows n) (relationWeight k) φ = cos (π/relationLength k) ∧ 
      ∀x:Fin m → ℝ,multiPhaseOrbit (characterRows n) φ x → 
        cosineWeight (relationWeight k) x = cos (π/relationLength k) → 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (angleSign (k i)*(π/relationLength k))) ∨ 
          (∀i,k i ≠ 0 → phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k)))) := by
  exact actual_lemma21_minimax n hn k hk h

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
  exact actual_lemma31 k hl hEven j hj hsupp

theorem lemma_9_1_uniform_degree (d B:ℕ):
    ∃C:ℕ,0 < C ∧ ∀r u m:ℕ,r+u ≤ d → m ≤ d+1 → 
      ∀(E:ContactExpr ℚ (Fin r) (Option (Fin u)))(H:ℕ),
      literalClearNeg E ≤ H → literalClearPos E ≤ H → literalClearBase E ≤ B → 
      {t:ℂ|∃x:Fin r → ℂ,∃v:Fin u → ℂ,∃z w:Fin m → ℂ,
        ActualContactCritical (algebraMap ℚ ℂ) E x v z w t}.ncard ≤ C*(H+1)^m := by
  simpa only [literalClearNeg_eq,literalClearPos_eq,literalClearBase_eq] using actual_contact_projected_degree_uniform d B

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
  refine ⟨contact_radical_monic _,contactExactEliminant_ne_zero E,contactExactEliminant_squarefree E,
    fun t=>actual_contact_exact_projection E t,?_⟩
  have he:(contactExactEliminant (I:=I) E).rootSet K = 
      {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}:=by
    ext t
    rw[Polynomial.mem_rootSet_of_ne (contactExactEliminant_ne_zero E)]
    exact actual_contact_exact_projection E t
  rw[←he]
  exact Polynomial.rootSet_finite _ _

theorem lemma_9_1_degree (B:ℕ):
    ∃C:ℕ,0 < C ∧ ∀(E:ContactExpr F R (Option U))(H:ℕ),
      literalClearNeg E ≤ H → literalClearPos E ≤ H → literalClearBase E ≤ B → 
      {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}.ncard
         ≤ C*(H+1)^Fintype.card I := by
  refine ⟨contactDimensionConstant R U I B,?_,fun E H hn hp hb=>actual_contact_projected_degree E H B (by simpa only [literalClearNeg_eq] using hn) (by simpa only [literalClearPos_eq] using hp) (by simpa only [literalClearBase_eq] using hb)⟩
  unfold contactDimensionConstant
  positivity

theorem lemma_9_1_exact_degree (E:ContactExpr F R (Option U)):
    (contactExactEliminant (I:=I) E).natDegree = 
      {t:K|∃x:R → K,∃u:U → K,∃z w:I → K,ActualContactCritical (algebraMap F K) E x u z w t}.ncard := by
  exact contactExactEliminant_degree_eq_projected_count E

end
end
end PalomarR533
