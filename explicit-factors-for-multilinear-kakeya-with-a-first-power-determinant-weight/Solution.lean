module
public import Mathlib
public import R529

@[expose] public section
namespace PalomarR529
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory Finset MvPolynomial
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder Topology NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

abbrev Coord (n:ℕ):=Fin n → ℝ
abbrev Space (n:ℕ):=EuclideanSpace ℝ (Fin n)
abbrev UnitDirection (n:ℕ):={v:Space n//‖v‖=1}
abbrev DirectionBundle (n:ℕ):={p:UnitDirection n×Space n//inner ℝ p.1.val p.2=0}
def columns {n:ℕ}(v:Fin n → Coord n):Matrix (Fin n) (Fin n) ℝ:=fun j i => v i j
def perpendicularProjection {n:ℕ}(v:UnitDirection n)(x:Space n):Space n:=x-inner ℝ v.val x • v.val
def bundleProjection {n:ℕ}(v:UnitDirection n)(x:Space n):DirectionBundle n:=
  ⟨(v,perpendicularProjection v x),by
    rw [perpendicularProjection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,v.property]
    ring⟩
def fiberSpace {m:ℕ}(v:UnitDirection (m+1)):Submodule ℝ (Space (m+1)):=(ℝ ∙ v.val)ᗮ
def directionMass {m:ℕ}(σ:Measure (UnitDirection (m+1)))(f:DirectionBundle (m+1) → ℝ≥0∞):ℝ≥0∞:=
  ∫⁻v,(∫⁻y:fiberSpace v,f ⟨(v,y.val),Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩) ∂σ
def kakeyaA {n:ℕ}(σ:Fin n → Measure (UnitDirection n))(f:Fin n → DirectionBundle n → ℝ≥0∞)(x:Coord n):ℝ≥0∞:=
  ∫⁻v,ENNReal.ofReal |(columns (fun i => (v i).val.ofLp)).det| *
    ∏i,f i (bundleProjection (v i) (WithLp.toLp 2 x)) ∂Measure.pi σ

abbrev Mono (n d:ℕ):=Sym (Fin (n+1)) d
abbrev CoeffSpace (n d:ℕ):=EuclideanSpace ℝ (Mono n d)
abbrev RadialMatrix (n d:ℕ):=Matrix (Mono n d) (Mono n d) ℝ
def monoCount (n d:ℕ):ℕ:=Fintype.card (Mono n d)
def monoExponent {n d:ℕ}(a:Mono n d)(i:Fin n):ℕ:=(a:Multiset (Fin (n+1))).count i.succ
def monomialValue {n d:ℕ}(x:Space n)(a:Mono n d):ℝ:=∏i:Fin n,x i^monoExponent a i
def evalVector (n d:ℕ)(x:Space n):CoeffSpace n d:=WithLp.toLp 2 (monomialValue x)
def transformedEval {n d:ℕ}(A:RadialMatrix n d)(x:Space n):CoeffSpace n d:=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) (evalVector n d x)
def radialEval {n d:ℕ}(A:RadialMatrix n d)(x:Space n):CoeffSpace n d:=
  ‖transformedEval A x‖⁻¹ • transformedEval A x
def radialCoords {n d:ℕ}(A:RadialMatrix n d)(x:Coord n):CoeffSpace n d:=radialEval A (WithLp.toLp 2 x)
def momentMatrix {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Coord n)):RadialMatrix n d:=
  fun i j => ∫x,radialCoords A x i * radialCoords A x j ∂μ
def radialTarget {n d:ℕ}(A:RadialMatrix n d)(μ:Measure (Coord n)):Prop:=
  momentMatrix A μ ≤ (2/(monoCount n d:ℝ)) • (1:RadialMatrix n d)
def stepCov {n d:ℕ}(M:RadialMatrix n d):RadialMatrix n d:=(1/2:ℝ) • (1+(monoCount n d:ℝ) • M)
def radialSequence {n d:ℕ}(μ:Measure (Coord n)):ℕ → RadialMatrix n d
  | 0 => 1
  | k+1 => let A:RadialMatrix n d:=radialSequence μ k
      (CFC.sqrt (stepCov (momentMatrix A μ)))⁻¹ * A
def lineMeasure (a s:ℝ):Measure ℝ:=ENNReal.ofReal s⁻¹ • volume.restrict (Ioc a (a+s))
def cubeProb {n:ℕ}(a:Coord n)(s:ℝ):Measure (Coord n):=Measure.pi (fun i => lineMeasure (a i) s)
def cubeMixture {n:ℕ}{ι:Type* }[Fintype ι](a:ι → Coord n)(w:ι → ℝ)(s:ℝ):Measure (Coord n):=
  ∑i,ENNReal.ofReal (w i) • cubeProb (a i) s
def logScale (s R:ℝ):ℝ:=Real.log (6 * Real.exp 2 * (1+R+s)/s)
def radialGap (n d:ℕ):ℝ:=((1:ℝ)/2-Real.log (3/2))/(monoCount n d:ℝ)
def radialBudget (n d:ℕ)(s R:ℝ):ℝ:=
  2 * Real.log (monoCount n d:ℝ)+2 * n * d * logScale s R+2 * d * Real.log (1+R+s)
def iterationBound (n d:ℕ)(s R:ℝ):ℕ:=Nat.ceil (radialBudget n d s R/radialGap n d)+1
def directionalSpeed {n d:ℕ}(A:RadialMatrix n d)(x v:Space n):ℝ:=‖fderiv ℝ (radialEval A) x v‖
def unitCube (n:ℕ):Set (Coord n):=Set.pi Set.univ (fun _ => Set.Ioc 0 1)
def closedUnitCube (n:ℕ):Set (Coord n):=Set.Icc (fun _ => 0) (fun _ => 1)
def cubeRect {n:ℕ}(a:Coord n)(s:ℝ):Set (Coord n):=Set.pi Set.univ (fun i => Set.Ioc (a i) (a i+s))
def axisSpeed {E:Type* }[NormedAddCommGroup E][NormedSpace ℝ E]{n:ℕ}(f:Coord n → E)(i:Fin n)(x:Coord n):ℝ:=
  ‖fderiv ℝ f x (Pi.single i 1)‖

abbrev Plane (n k:ℕ):={E:Submodule ℝ (Space n)//Module.finrank ℝ E=k}
def planeProjection {n k:ℕ}(E:Plane n k):Space n →L[ℝ] Space n:=E.val.starProjection
instance planeMeasurableSpace (n k:ℕ):MeasurableSpace (Plane n k):=
  MeasurableSpace.comap (planeProjection (n:=n) (k:=k)) inferInstance

section Tangent
variable {n m k:ℕ}
def coordinateUnit (i:Fin n):Space n:=WithLp.toLp 2 (Pi.single i 1:Coord n)

def framePlane (v:Fin k → Space n)(hv:Orthonormal ℝ v):Plane n k:=
  ⟨Submodule.span ℝ (Set.range v),by rw [finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]⟩

lemma coordinateUnits_orthonormal (n:ℕ):Orthonormal ℝ (coordinateUnit (n:=n)):=by
  change Orthonormal ℝ (fun i:Fin n => EuclideanSpace.single i (1:ℝ))
  exact EuclideanSpace.orthonormal_single

def coordinatePlane (σ:Fin k↪Fin n):Plane n k:=
  framePlane (coordinateUnit∘σ) ((coordinateUnits_orthonormal n).comp σ σ.injective)


lemma regularKer_dim (D:Space n →L[ℝ] Space m)(hs:Function.Surjective D)(hm:m+k=n):
    Module.finrank ℝ D.ker=k:=by
  have h:=D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  simp at h
  exact Nat.add_left_cancel (h.trans hm.symm)

def kernelPlane (D:Space n →L[ℝ] Space m)(hs:Function.Surjective D)(hm:m+k=n):Plane n k:=
  ⟨D.ker,regularKer_dim D hs hm⟩


def regularDomain (P:Space n → Space m):Set (Space n):={x|Function.Surjective (fderiv ℝ P x)}

def tangentPlane (P:Space n → Space m)(hm:m+k=n)(x:Space n):Plane n k:=
  @dite (Plane n k) (Function.Surjective (fderiv ℝ P x))
    (Classical.propDecidable _)
    (fun h=>kernelPlane (fderiv ℝ P x) h hm)
    (fun _=>coordinatePlane (Fin.castLEEmb ((Nat.le_add_left k m).trans_eq hm)))


end Tangent
def affinePlaneSet {n k:ℕ}(E:Plane n k)(y:Space n):Set (Space n):={x|x-y∈E.val}
abbrev Poly (n:ℕ):=MvPolynomial (Fin n) ℝ
def polynomialFiberMap {n m:ℕ}(P:Fin m → Poly n)(x:Space n):Space m:=
  WithLp.toLp 2 (fun i => MvPolynomial.eval x.ofLp (P i))
def polynomialRegular {n m:ℕ}(P:Fin m → Poly n):Set (Space n):=
  {x|polynomialFiberMap P x=0 ∧ Function.Surjective (fderiv ℝ (polynomialFiberMap P) x)}
def blConstant {n m:ℕ}{k:Fin m → ℕ}(E:∀i:Fin m,Plane n (k i))(p:Fin m → ℝ):ℝ≥0∞:=
  sInf {C:ℝ≥0∞|∀ f:((i:Fin m) → (E i).valᗮ → ℝ≥0∞),
    (∀i,Measurable (f i)) →
    (∫⁻x:Space n,∏i,(f i ((E i).valᗮ.orthogonalProjectionOnto x))^(p i)) ≤ C * ∏i,(∫⁻y,f i y)^(p i)}

theorem theorem_1_1 :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,0 < n → ∀F:Coord n → ℝ,
      Integrable F volume → (∀ᵐx ∂(volume:Measure (Coord n)),0 ≤ F x) → (∫x,F x)=1 →
      ∃g:Coord n×Space n → ℝ,Measurable g ∧ (∀p,0 ≤ g p) ∧
        (∀x:Coord n,∀v:Space n,‖v‖=1 → Integrable (fun t:ℝ => g (x+t•WithLp.ofLp v,v)) volume ∧
          (∫t:ℝ,g (x+t•WithLp.ofLp v,v)) ≤ 1) ∧
        (∀ᵐx ∂(volume:Measure (Coord n)),∀v:Fin n → Space n,(∀i,‖v i‖=1) →
          F x * |(columns (fun i => WithLp.ofLp (v i))).det| ≤ (C * n)^n * ∏i,g (x,v i)):=by
  exact R529.actual_manuscript_factor

theorem corollary_1_2 :
    ∃C:ℝ,0 < C ∧ ∀m:ℕ,0 < m → ∀ σ : Fin (m+1) → Measure (UnitDirection (m+1)),∀[∀i,SigmaFinite (σ i)],
      ∀f:Fin (m+1) → DirectionBundle (m+1) → ℝ≥0∞,(∀i,Measurable (f i)) →
      (∫⁻x,kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ))) ≤
        ENNReal.ofReal (C * (m+1)) * ∏i,directionMass (σ i) (f i)^((1:ℝ)/((m+1:ℕ)-1:ℝ)):=by
  obtain ⟨C,hC,H⟩:=R529.actual_weighted_kakeya
  refine ⟨C,hC,?_⟩
  intro m hm σ hσ f hf
  have h:=H m hm σ f hf
  have he(i:Fin (m+1)):R529.directionMass (σ i) (f i)=directionMass (σ i) (f i):=by
    unfold R529.directionMass directionMass
    apply lintegral_congr
    intro v
    exact R529.fiberLIntegral_intrinsic (f i) (hf i) v
  simp_rw [he] at h
  exact h

theorem lemma_2_1 {n d:ℕ}{ι:Type* }[Fintype ι]
    (a:ι → Coord n)(w:ι → ℝ){s R:ℝ}(hs:0 < s)(hR:0 ≤ R)(hw:∀i,0 ≤ w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R ≤ a i j)(hb:∀i j,a i j+s ≤ R):
    ∃k ≤ iterationBound n d s R,radialTarget (radialSequence (n:=n) (d:=d) (cubeMixture a w s) k) (cubeMixture a w s):=by
  let μ:=cubeMixture a w s
  letI:IsProbabilityMeasure μ:=R529.cubeMixture_probability a w hs hw hw1
  have he (k : ℕ) : radialSequence (n:=n) (d:=d) μ k=(R529.radialSequence (n:=n) (d:=d) μ k).val:=by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [radialSequence,R529.radialSequence,ih]
      change (CFC.sqrt (stepCov (momentMatrix (R529.radialSequence (n:=n) (d:=d) μ k).val μ)))⁻¹ *
        (R529.radialSequence (n:=n) (d:=d) μ k).val=
        R529.radialStep (R529.radialSequence (n:=n) (d:=d) μ k).val
          (R529.radialSequence (n:=n) (d:=d) μ k).property μ
      rw [R529.radialStep_eq]
      rfl
  obtain ⟨k,hk,hT⟩:=R529.actual_radial_isotropy_stops (d:=d) a w hs hR hw hw1 ha hb
  refine ⟨k,hk,?_⟩
  change radialTarget (radialSequence (n:=n) (d:=d) μ k) μ
  rw [he]
  exact hT

theorem lemma_3_1 {n d:ℕ}(A:RadialMatrix n d)(hA:IsUnit A)(x v:Space n):
    Integrable (fun t:ℝ => directionalSpeed A (x+t•v) v) volume ∧
    (∫t:ℝ,directionalSpeed A (x+t•v) v) ≤ Real.pi * d:=by
  exact R529.actual_line_variation A hA x v

theorem lemma_4_1 {E:Type* }[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]
    {n:ℕ}(hn:0 < n)
    (f:Coord n → E)(hf:ContDiff ℝ 1 f)(hUnit:∀x∈closedUnitCube n,‖f x‖=1)
    (B:ℝ)(hB:0 < B)
    (hCov:∀v:E,‖v‖=1 → (∫x in unitCube n,(inner ℝ v (f x))^2) ≤ B⁻¹):
    B ≤ ((2:ℝ)^19)^n * ∏i:Fin n,(1+∫x in unitCube n,axisSpeed f i x):=by
  exact R529.actual_tensor_entropy hn f hf hUnit B hB hCov

theorem lemma_5_1 {n d:ℕ}(hn:0 < n)(A:RadialMatrix n d)(hA:IsUnit A)(ν:Measure (Coord n))[IsFiniteMeasure ν]
    (hM:radialTarget A ν)(a:Coord n){s m:ℝ}(hs:0 < s)(hm:0 < m)
    (hDensity:ENNReal.ofReal m • volume.restrict (cubeRect a s) ≤ ν)
    (v:Fin n → Space n)(hv:∀i,‖v i‖=1):
    (m * (monoCount n d:ℝ)) * |(columns (fun i => WithLp.ofLp (v i))).det| ≤ ((2:ℝ)^22)^n *
      ∏i:Fin n,((n:ℝ)^2/s+(s^n)⁻¹ * ∫x in cubeRect a s,directionalSpeed A (WithLp.toLp 2 x) (v i)):=by
  exact R529.actual_local_determinant hn A hA ν hM a hs hm hDensity v hv

theorem theorem_8_higher :
    ∃ C:ℕ → ℝ → ℝ≥0∞,(∀n q,1 < q → 0 < C n q ∧ C n q < ∞) ∧
      ∀n:ℕ,0 < n → ∀F:Coord n → ℝ,
      Integrable F volume → (∀ᵐx ∂(volume:Measure (Coord n)),0 ≤ F x) → (∫x,F x)=1 →
      ∃G:∀k:ℕ,Coord n×Plane n k → ℝ≥0∞,
      (∀k,Measurable (G k)) ∧ (∀k p,G k p < ∞) ∧
      (∀k,0 < k → ∀(E:Plane n k)(y:Space n),(∫⁻x in affinePlaneSet E y,G k (x.ofLp,E) ∂μHE[k]) ≤ 1) ∧
      (∀k m,0 < k → ∀(hm:m+k=n)(Q:Fin m → Poly n)(S:Set (Space n)),S⊆polynomialRegular Q →
        (∫⁻x in S,G k (x.ofLp,tangentPlane (polynomialFiberMap Q) hm x) ∂μHE[k]) ≤
          ((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)) ∧
      (∀ᵐx ∂(volume:Measure (Coord n)),∀m:ℕ,∀k:Fin m → ℕ,∀E:∀i:Fin m,Plane n (k i),∀p:Fin m → ℝ,
        (∀i,0 < k i) → (∀i,0 < p i) → 1 < ∑i,p i → ∑i,p i * ((n:ℝ)-(k i:ℝ))=n →
        ENNReal.ofReal (F x)^((∑i,p i)-1) * (blConstant E p)⁻¹ ≤
          C n (∑i,p i) * ∏i,G (k i) (x,E i)^(p i)):=by
  exact R529.actual_manuscript_higher

end
end PalomarR529
