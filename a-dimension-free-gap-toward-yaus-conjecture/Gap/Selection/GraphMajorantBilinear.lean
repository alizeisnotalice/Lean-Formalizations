module

public import Gap.Selection.WeakMajorantTail
public import Gap.Moving.IntrinsicHeatFlow
public import Gap.Recovery.LpHeatContinuity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery YauGap.Limit

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

theorem graphWeighted_memLp {φ : Amb n → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hB : ∀ᵐ x ∂μ, |φ x| ≤ M) (u : Lp ℝ 2 μ) :
    MemLp (fun x => φ x*u x) 2 μ :=
  (Lp.memLp u).of_le_mul (c := M)
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (hB.mono fun x hx => by
      change ‖φ x*u x‖ ≤ M*‖u x‖
      rw [Real.norm_eq_abs,abs_mul,← Real.norm_eq_abs (u x)]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by a bounded scalar on the original L² law. -/
def graphBoundedWeight {φ : Amb n → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hB : ∀ᵐ x ∂μ, |φ x| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let F (u : Lp ℝ 2 μ) : MemLp (fun x => φ x*u x) 2 μ := graphWeighted_memLp hφ hB u
  let T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u => (F u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (F (u+v)),MemLp.coeFn_toLp (F u),MemLp.coeFn_toLp (F v),
          Lp.coeFn_add u v,Lp.coeFn_add ((F u).toLp _) ((F v).toLp _)] with x hx hu hv hh hk
        rw [hx,hk,hh,Pi.add_apply,Pi.add_apply,hu,hv,mul_add]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (F (r • u)),MemLp.coeFn_toLp (F u),
          Lp.coeFn_smul r u,Lp.coeFn_smul r ((F u).toLp _)] with x hx hu hh hk
        simp only [RingHom.id_apply]
        rw [hx,hk,hh,Pi.smul_apply,Pi.smul_apply,hu]
        simp [smul_eq_mul,mul_left_comm] }
  exact T.mkContinuous |M| (fun u => by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [real_Lp_normSq,mul_pow,sq_abs,real_Lp_normSq,← integral_const_mul]
    have hI : Integrable (fun x => (T u x)^2) μ := (Lp.memLp _).integrable_sq
    have hJ : Integrable (fun x => M^2*(u x)^2) μ := (Lp.memLp u).integrable_sq.const_mul _
    apply integral_mono_ae hI hJ
    filter_upwards [MemLp.coeFn_toLp (F u),hB] with x hx hxx
    change T u x = φ x*u x at hx
    change (T u x)^2 ≤ M^2*(u x)^2
    rw [hx,mul_pow,← sq_abs (φ x),← sq_abs M]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hxx.trans (le_abs_self _)) 2)
      (sq_nonneg _))

theorem graphBoundedWeight_ae {φ : Amb n → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hB : ∀ᵐ x ∂μ, |φ x| ≤ M) (u : Lp ℝ 2 μ) :
    graphBoundedWeight hφ hB u =ᵐ[μ] fun x => φ x*u x := by
  change (graphWeighted_memLp hφ hB u).toLp _ =ᵐ[μ] (fun x => φ x*u x)
  exact MemLp.coeFn_toLp _

theorem graphWeightedPair_tendsto (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : Continuous φ)
    {f g : ℕ → Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hF : Tendsto f atTop (𝓝 u)) (hG : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun i => ∫ x, φ x*(f i x*g i x) ∂μ) atTop (𝓝 (∫ x, φ x*(u x*v x) ∂μ)) := by
  obtain ⟨M,hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hBA : ∀ᵐ x ∂μ, |φ x| ≤ M := hμ.mono fun x hx => hB x (mem_sphere_zero_iff_norm.mpr hx)
  let F := graphBoundedWeight hφ hBA
  have hEq (a b : Lp ℝ 2 μ) : ⟪F a,b⟫_ℝ = ∫ x, φ x*(a x*b x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphBoundedWeight_ae hφ hBA a] with x hx
    change F a x = _ at hx
    simp only [RCLike.inner_apply,RCLike.conj_to_real,hx]
    ring
  simp_rw [← hEq]
  exact ((F.continuous.tendsto u).comp hF).inner hG

/-- Smooth approximants in the true round H² graph, hence in the L² norm
and the intrinsic generator graph norm at a fixed input. -/
theorem graphSmoothApproximation (u : RoundDomain n) :
    ∃ f : ℕ → SmoothSphereTests n, Tendsto
      (fun i => smoothRoundH2 (round n) (round_support n) (f i).val (SmoothSphereTests.smooth (f i)))
      atTop (𝓝 u) := by
  let F (f : SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
  obtain ⟨x,hx,hLim⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hx
  exact ⟨f,by simpa only [F, hf] using hLim⟩

end YauGap.Selection
