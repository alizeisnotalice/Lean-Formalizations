module

public import Gap.Recovery.ObservedVectorLp

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure X}

def squareRestrict (S : Set X) (v : Lp H 2 μ) : Lp H 2 (μ.restrict S) :=
  ((Lp.memLp v).restrict S).toLp v

theorem squareRestrict_ae (S : Set X) (v : Lp H 2 μ) : squareRestrict S v =ᵐ[μ.restrict S] v :=
  MemLp.coeFn_toLp _

theorem squareRestrict_normSq (S : Set X) (v : Lp H 2 μ) :
    ‖squareRestrict S v‖^2 = ∫ x in S,‖v x‖^2 ∂μ := by
  rw [YauGap.Recovery.hilbert_Lp_normSq]
  exact integral_congr_ae ((squareRestrict_ae S v).mono (fun _ hx =>
    congrArg (fun z : H => ‖z‖^2) hx))

theorem squareRestrict_norm_le (S : Set X) (v : Lp H 2 μ) : ‖squareRestrict S v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [squareRestrict_normSq,YauGap.Recovery.hilbert_Lp_normSq]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1
    (Lp.memLp v)) (ae_of_all _ fun x => sq_nonneg (‖v x‖))

theorem squareRestrict_sub (S : Set X) (v w : Lp H 2 μ) :
    squareRestrict S (v-w) = squareRestrict S v-squareRestrict S w := by
  apply Lp.ext
  filter_upwards [squareRestrict_ae S (v-w),squareRestrict_ae S v,squareRestrict_ae S w,
    ae_restrict_of_ae (Lp.coeFn_sub v w), Lp.coeFn_sub (squareRestrict S v) (squareRestrict S w)]
    with x hvw hv hw h₀ h₁
  change squareRestrict S (v-w) x = (squareRestrict S v-squareRestrict S w) x
  rw [hvw,h₀,h₁]
  change v x-w x = squareRestrict S v x-squareRestrict S w x
  rw [hv,hw]

theorem continuous_squareRestrict (S : Set X) : Continuous (squareRestrict S : Lp H 2 μ → _) := by
  apply (show LipschitzWith 1 (squareRestrict S : Lp H 2 μ → _) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm,dist_eq_norm,← squareRestrict_sub,NNReal.coe_one,one_mul]
  exact squareRestrict_norm_le S (v-w)

end YauGap.Selection
