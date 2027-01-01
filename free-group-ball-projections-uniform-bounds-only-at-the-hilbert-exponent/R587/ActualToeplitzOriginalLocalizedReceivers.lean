module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualOrthogonalPhysicalCircleField
public import R587.ActualToeplitzPhysicalNorm
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

theorem physicalToeplitzMap_local_entry (τ:ComplexTracialState A)(hk:0<k)
    (f:ActualTime2 τ)(I:Set Circle)(hI:MeasurableSet I)(i j:Fin k):
    completed2Entry τ hk i j (physicalToeplitzMap τ hk 2 (physicalLocalize τ 2 I hI f))=
      ∫z in I,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability:=by
  rw [physicalToeplitzMap_L2_integral,←integral_indicator hI]
  apply integral_congr_ae
  filter_upwards [physicalLocalize_coe τ 2 I hI f] with z hz
  rw [hz]
  by_cases h:z∈I <;> simp [h]

theorem circleMode_exp_phase (r:ℤ)(t:ℝ):circleMode r (Circle.exp t)=toeplitzPhase ((r:ℝ)*t):=by
  rw [circleMode_apply,Circle.coe_exp,←Complex.exp_intCast_mul]
  unfold toeplitzPhase
  congr 1
  push_cast
  ring

/-- Arbitrary index orthogonal expansion, true physical normalized
tracial L² field, and two actual Fourier compressions at the precise
paper time sets I and J. Every entry has the original real-angle
integral; finite-p same-field agreement is handled by the public
physical finite-exponent receiver, not by a new field. -/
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
          ‖y‖≤‖physicalLocalize τ 2 (Circle.exp '' paperTimeJ M h κ) hJ f‖)):=by
  let Z:=orthogonalCircleField X r
  have hC:Continuous Z:=orthogonalCircleField_continuous X hOrth hX.summable r
  let hL:=orthogonalCircleField_memLp X hOrth hX r
  let f:=hL.toLp Z
  let T:=physicalToeplitzMap τ hk 2
  let E:=completed2Entry τ hk
  have hf:(f:Circle → Complete2 τ)=ᵐ[circleProbability] Z:=hL.coeFn_toLp
  have hF:∀ᵐz∂circleProbability,HasSum (fun a=>circleMode (r a) z•X a) (f z):=by
    filter_upwards [hf] with z hz
    rw [hz]
    exact orthogonalCircleField_hasSum X hOrth hX.summable r z
  have hEntry (I:Set ℝ)(hI:IsCompact I)(hs:I⊆Ico 0 (2*Real.pi))(i j:Fin k):
      E i j (T (physicalLocalize τ 2 (Circle.exp '' I) (hI.image Circle.exp.continuous).isClosed.measurableSet f))=
        (2*Real.pi)⁻¹•∫t in I,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•Z (Circle.exp t):=by
    rw [physicalToeplitzMap_local_entry]
    have he:(∫z in Circle.exp '' I,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability)=
        ∫z in Circle.exp '' I,circleMode ((j:ℤ)-(i:ℤ)) z•Z z ∂circleProbability:=by
      apply integral_congr_ae
      exact (ae_restrict_of_ae hf).mono fun z hz=>by
        change circleMode ((j:ℤ)-(i:ℤ)) z•f z=circleMode ((j:ℤ)-(i:ℤ)) z•Z z
        rw [hz]
    rw [he,circleProbability_setIntegral_angle I hI hs (fun z=>circleMode ((j:ℤ)-(i:ℤ)) z•Z z) ((circleMode _).continuous.smul hC)]
    simp_rw [circleMode_exp_phase]
  refine ⟨f,T,E,hF,physicalToeplitzMap_contract τ hk 2,physicalToeplitzMap_rawSimple τ hk 2,
    completed2Entry_on_matrix τ hk,physicalToeplitzMap_L2_integral τ hk,hEntry,?_⟩
  have hI:IsCompact (paperTimeI h):=isCompact_Icc
  have hsI:paperTimeI h⊆Ico 0 (2*Real.pi):=fun t ht=>⟨ht.1,by linarith [ht.2,Real.pi_gt_three]⟩
  have hJ:IsCompact (paperTimeJ M h κ):=isCompact_iUnion fun _=>isCompact_Icc
  have hsJ:paperTimeJ M h κ⊆Ico 0 (2*Real.pi):=by
    intro t ht
    have H:=paperTimeJ_subset hM hh hκ ht
    exact ⟨by linarith [H.1,hh],by linarith [H.2,Real.pi_gt_three]⟩
  refine ⟨T (physicalLocalize τ 2 _ (hI.image Circle.exp.continuous).isClosed.measurableSet f),
    T (physicalLocalize τ 2 _ (hJ.image Circle.exp.continuous).isClosed.measurableSet f),
    hEntry _ hI hsI,hEntry _ hJ hsJ,?_,?_⟩
  · intro _;exact ⟨rfl,physicalToeplitzMap_contract τ hk 2 _⟩
  · intro _;exact ⟨rfl,physicalToeplitzMap_contract τ hk 2 _⟩

variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- Original two localized matrices at infinity, in the precise
original von Neumann algebra. Both derive from one tracial L² field,
and use the essential operator-norm bound only on their own set. -/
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
        ∫z in J,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability):=by
  have helper (S:Set Circle)(hS:MeasurableSet S){B:ℝ}(hB:0≤B)
      (hF:∀ᵐz∂circleProbability,z∈S→f z∈tracialBoundedBall τ B):
      ∃Y:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),‖Y‖≤B ∧
      (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
        ∫z in S,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability):=by
    have hLoc:∀ᵐz∂circleProbability,physicalLocalize τ 2 S hS f z∈tracialBoundedBall τ B:=by
      filter_upwards [physicalLocalize_coe τ 2 S hS f,hF] with z h1 h2
      rw [h1]
      by_cases hz:z∈S
      · rw [indicator_of_mem hz];exact h2 hz
      · rw [indicator_of_notMem hz]
        exact ⟨0,by simpa using hB,by change ((0:Core2 τ):Complete2 τ)=0;rw [Completion.coe_zero]⟩
    obtain ⟨Y,hY,hE,hSame⟩:=paperLemma5_1_normal_weak_infinity M τ hN hk _ hB hLoc
    refine ⟨Y,hY,?_⟩
    intro i j
    rw [hE,←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [physicalLocalize_coe τ 2 S hS f] with z hz
    rw [hz]
    by_cases he:z∈S <;> simp [he]
  obtain ⟨Y,hY,hY'⟩:=helper I hI hC hFI
  obtain ⟨Z,hZ,hZ'⟩:=helper J hJ hD hFJ
  exact ⟨Y,Z,hY,hZ,hY',hZ'⟩

end R587
