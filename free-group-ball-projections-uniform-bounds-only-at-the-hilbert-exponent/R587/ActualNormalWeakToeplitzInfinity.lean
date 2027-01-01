module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualBoundedTracialSimpleApprox
public import R587.ActualNormalTracialMatrixBall
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion CStarMatrix
open scoped ENNReal Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

/-- Lemma 5.1's actual infinity endpoint on the ORIGINAL arbitrary
concrete finite von Neumann algebra with faithful normal normalized
trace. The field is measured in physical tracial L²; its values lie a.e.
in the actual operator norm ball, not an operator-norm Bochner space.
The output is the same completed L² Fourier matrix and its entries are
the actual L² integrals. There is no trace-vector representation,
separability, polynomial infinity-norm density, or k-dependent bound. -/
theorem paperLemma5_1_normal_weak_infinity (M:VonNeumannAlgebra H)
    (τ:ComplexTracialState (VNAlgebraType M))(hN:NormalTracialState M τ)
    (hk:0<k)(f:ActualTime2 τ){C:ℝ}(hC:0≤C)
    (hF:∀ᵐz∂circleProbability,f z∈tracialBoundedBall τ C):
    ∃Y:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),‖Y‖≤C ∧
      (∀i j:Fin k,((show Core2 τ from Y i j):Complete2 τ)=
        ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability) ∧
      (∀g:TimeComplete2 τ,actualTimeRealization2 τ g=f →
        ((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk))=
          fullToeplitzMap τ hk 2 g):=by
  let A:=VNAlgebraType M
  let τM:=matrixTracialState τ hk
  have hSurj:Function.Surjective (actualTimeRealization2 τ):=
    realizeTimeCompletion_surjective circleProbability (ENNReal.ofReal 2) ENNReal.ofReal_ne_top
  obtain ⟨g,hg⟩:=hSurj f
  have hIso:Isometry (actualTimeRealization2 τ):=realizeTimeCompletion_isometry circleProbability (ENNReal.ofReal 2)
  obtain ⟨s,hS,hL⟩:=actual_bounded_tracial_simple_approx τ f hC hF
  let r:=fun n=>(s n).toLp ((s n).memLp_of_isFiniteMeasure (ENNReal.ofReal 2) circleProbability)
  let r' := fun n=>(show TimeComplete2 τ from (r n:TimeCore2 τ))
  have ht:Tendsto r' atTop (𝓝 g):=by
    apply hIso.tendsto_nhds_iff.mpr
    rw [hg]
    exact hL
  let X:=fun n=>measurableToeplitz (k:=k) (tracialSimpleFunc τ 2 (r n))
  have hB:∀n,‖X n‖≤C:=by
    intro n
    apply measurableToeplitz_infinity_contraction hk _ hC (tracialSimpleFunc τ 2 (r n)).aestronglyMeasurable
    filter_upwards [Lp.simpleFunc.toSimpleFunc_toLp (s n) ((s n).memLp_of_isFiniteMeasure (ENNReal.ofReal 2) circleProbability)] with z hz
    change ‖(show A from Lp.simpleFunc.toSimpleFunc (r n) z)‖≤C
    rw [show Lp.simpleFunc.toSimpleFunc (r n) z=s n z from hz]
    exact hS n z
  have hMat:∀n,((show Core2 τM from X n):Complete2 τM)=fullToeplitzMap τ hk 2 (r' n):=fun n=>
    (fullToeplitz_simple τ hk 2 (r n)).symm
  have hML:Tendsto (fun n=>((show Core2 τM from X n):Complete2 τM)) atTop
      (𝓝 (fullToeplitzMap τ hk 2 g)):=by
    simp_rw [hMat]
    exact ((fullToeplitzMap τ hk 2).continuous.tendsto g).comp ht
  obtain ⟨Y,hY,hE⟩:=normalTracialMatrixBall_seq_limit M τ hN hk X _ hC hB hML
  refine ⟨Y,hY,?_,?_⟩
  · intro i j
    rw [←completed2Entry_on_matrix τ hk i j Y,hE,actual_full_L2_field_entries τ hk i j g,hg]
  · intro g' hg'
    have he:g'=g:=hIso.injective (hg'.trans hg.symm)
    rw [he]
    exact hE

end R587
