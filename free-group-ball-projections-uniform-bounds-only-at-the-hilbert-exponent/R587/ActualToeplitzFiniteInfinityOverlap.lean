module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualToeplitzOriginalLocalizedReceivers
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
universe u
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

/-- A representation-independent statement that the two finite
exponent data are the same actual field. The lowering map is identified
by its values on every actual algebra element, not by a free choice of
abstract Banach-space identification. -/
def SamePhysicalTracialField (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (f:ActualTimeP τ p)(g:ActualTimeP τ q):Prop:=
  ∃J:CompleteP τ q→L[ℂ]CompleteP τ p,
    (∀a:A,J ((show TracialDataCore τ q from a):CompleteP τ q)=
      ((show TracialDataCore τ p from a):CompleteP τ p)) ∧
    (∀ᵐz∂circleProbability,f z=J (g z))

theorem samePhysicalTracialField_inclusion (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q)
    (f:ActualTimeP τ p)(g:ActualTimeP τ q)(h:SamePhysicalTracialField τ p q f g):
    physicalTimeInclusion τ p q hpq g=f:=by
  obtain ⟨J,hJ,hF⟩:=h
  have hEq:J=completedTracialInclusion τ p q hpq:=by
    apply ContinuousLinearMap.ext
    intro x
    induction x using Completion.induction_on with
    | hp=>exact isClosed_eq J.continuous (completedTracialInclusion τ p q hpq).continuous
    | ih x=>
      rw [completedTracialInclusion,ContinuousLinearMap.completion_apply_coe]
      exact hJ (show A from x)
  apply Lp.ext
  filter_upwards [physicalTimeInclusion_coe τ p q hpq g,hF] with z h1 h2
  rw [h1,h2,hEq]

variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- The finite-p compression and infinity compression of the very
same field are the very same original matrix. This uses the faithful
finite-exponent inclusions, including p=1, and the genuine original
normal trace infinity endpoint, not a new chosen representative. -/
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
        T g=((show TracialDataCore (matrixTracialState τ hk) p from Y):CompleteP (matrixTracialState τ hk) p):=by
  obtain ⟨Y,hY,hEntry,hSame2⟩:=paperLemma5_1_normal_weak_infinity M τ hN hk f hC hF
  have h2:physicalToeplitzMap τ hk 2 f=((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk)):=by
    let u:TimeCompleteP τ 2:=(actualTimeRealizationP τ 2).symm f
    have hu:actualTimeRealizationP τ 2 u=f:=(actualTimeRealizationP τ 2).apply_symm_apply f
    have hu':actualTimeRealization2 τ u=f:=hu
    rw [←hu,physicalToeplitzMap_on_realization]
    exact (hSame2 u hu').symm
  refine ⟨physicalToeplitzMap τ hk p,physicalToeplitzMap_contract τ hk p,
    physicalToeplitzMap_rawSimple τ hk p,Y,hY,hEntry,?_⟩
  rcases hSame with ⟨hle,hf⟩|⟨hle,hf⟩
  · have hg:=samePhysicalTracialField_inclusion τ p 2 hle g f hf
    rw [←hg,←physicalToeplitzMap_same_field τ hk p 2 hle,h2]
    let b:TracialDataCore (matrixTracialState τ hk) 2:=Y
    change (tracialCoreInclusion (matrixTracialState τ hk) p 2 hle).completion (b:CompleteP _ 2)=_
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl
  · have hf':physicalTimeInclusion τ 2 p hle g=f:=samePhysicalTracialField_inclusion τ 2 p hle f g hf
    apply completedTracialInclusion_injective (matrixTracialState τ hk) 2 p hle (by linarith:1<p)
    rw [physicalToeplitzMap_same_field τ hk 2 p hle,hf',h2]
    let b:TracialDataCore (matrixTracialState τ hk) p:=Y
    change _=(tracialCoreInclusion (matrixTracialState τ hk) 2 p hle).completion (b:CompleteP _ p)
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl


/-- A finite-exponent representation of a localized L² field has
exactly the same matrix under its canonical physical Toeplitz map. In
the p>=2 branch the faithful completion inclusion is actually injective. -/
theorem physicalToeplitzMap_of_L2_matrix (τ:ComplexTracialState A)(hk:0<k)
    (p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:ActualTime2 τ)(g:ActualTimeP τ p)
    (hSame:(p≤2 ∧ SamePhysicalTracialField τ p 2 g f)∨
      (2≤p ∧ SamePhysicalTracialField τ 2 p f g))
    (Y:CStarMatrix (Fin k) (Fin k) A)
    (h2:physicalToeplitzMap τ hk 2 f=
      ((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk))):
    physicalToeplitzMap τ hk p g=
      ((show TracialDataCore (matrixTracialState τ hk) p from Y):CompleteP (matrixTracialState τ hk) p):=by
  rcases hSame with ⟨hle,hf⟩|⟨hle,hf⟩
  · have hg:=samePhysicalTracialField_inclusion τ p 2 hle g f hf
    rw [←hg,←physicalToeplitzMap_same_field τ hk p 2 hle,h2]
    let b:TracialDataCore (matrixTracialState τ hk) 2:=Y
    change (tracialCoreInclusion (matrixTracialState τ hk) p 2 hle).completion (b:CompleteP _ 2)=_
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl
  · have hf':physicalTimeInclusion τ 2 p hle g=f:=samePhysicalTracialField_inclusion τ 2 p hle f g hf
    apply completedTracialInclusion_injective (matrixTracialState τ hk) 2 p hle (by linarith:1<p)
    rw [physicalToeplitzMap_same_field τ hk 2 p hle,hf',h2]
    let b:TracialDataCore (matrixTracialState τ hk) p:=Y
    change _=(tracialCoreInclusion (matrixTracialState τ hk) 2 p hle).completion (b:CompleteP _ p)
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl

/-- One true field, two localized original matrices, and simultaneously
all their actual compatible finite-p physical Toeplitz realizations.
The finite-p map is the same for I and J, contractive on the full
space and identified on actual simple fields; the two matrices are
chosen before p. No operator-norm Bochner measurability. -/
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
            T g=((show TracialDataCore (matrixTracialState τ hk) p from Z):CompleteP (matrixTracialState τ hk) p))):=by
  have helper (S:Set Circle)(hS:MeasurableSet S){B:ℝ}(hB:0≤B)
      (hFS:∀ᵐz∂circleProbability,z∈S→f z∈tracialBoundedBall τ B):
      ∃Y:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),‖Y‖≤B ∧
      (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
        ∫z in S,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
      physicalToeplitzMap τ hk 2 (physicalLocalize τ 2 S hS f)=
        ((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk)):=by
    have hLoc:∀ᵐz∂circleProbability,physicalLocalize τ 2 S hS f z∈tracialBoundedBall τ B:=by
      filter_upwards [physicalLocalize_coe τ 2 S hS f,hFS] with z h1 h2
      rw [h1]
      by_cases hz:z∈S
      · rw [indicator_of_mem hz];exact h2 hz
      · rw [indicator_of_notMem hz]
        exact ⟨0,by simpa using hB,by change ((0:Core2 τ):Complete2 τ)=0;rw [Completion.coe_zero]⟩
    obtain ⟨Y,hY,hE,hSame⟩:=paperLemma5_1_normal_weak_infinity M τ hN hk _ hB hLoc
    refine ⟨Y,hY,?_,?_⟩
    · intro i j
      rw [hE,←integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [physicalLocalize_coe τ 2 S hS f] with z hz
      rw [hz]
      by_cases he:z∈S <;> simp [he]
    · let u:TimeCompleteP τ 2:=(actualTimeRealizationP τ 2).symm (physicalLocalize τ 2 S hS f)
      have hu:actualTimeRealizationP τ 2 u=physicalLocalize τ 2 S hS f:=
        (actualTimeRealizationP τ 2).apply_symm_apply _
      have hu':actualTimeRealization2 τ u=physicalLocalize τ 2 S hS f:=hu
      rw [←hu,physicalToeplitzMap_on_realization]
      exact (hSame u hu').symm
  obtain ⟨Y,hY,hEY,h2Y⟩:=helper I hI hC hFI
  obtain ⟨Z,hZ,hEZ,h2Z⟩:=helper J hJ hD hFJ
  refine ⟨Y,Z,hY,hZ,hEY,hEZ,?_⟩
  intro p hp hpp
  refine ⟨physicalToeplitzMap τ hk p,physicalToeplitzMap_contract τ hk p,
    physicalToeplitzMap_rawSimple τ hk p,?_,?_⟩
  · intro g hg
    exact physicalToeplitzMap_of_L2_matrix τ hk p _ g hg Y h2Y
  · intro g hg
    exact physicalToeplitzMap_of_L2_matrix τ hk p _ g hg Z h2Z

end R587
