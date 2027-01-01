module

public import Gap.Selection.GraphMajorantBilinear
public import Gap.Selection.GraphMajorantAlgebra

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery YauGap.Limit

variable {ι : Type*} [Fintype ι] {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

theorem represented_mul_integrable (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : Continuous φ) (u v : Lp ℝ 2 μ) :
    Integrable (fun x => φ x*(u x*v x)) μ := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hBA : ∀ᵐ x ∂μ, |φ x| ≤ M := hμ.mono fun x hx => hM x (mem_sphere_zero_iff_norm.mpr hx)
  have hMem := graphWeighted_memLp hφ hBA u
  have hLp : MemLp ((fun x => φ x*u x)* (v : Amb n → ℝ)) 1 μ := hMem.mul (Lp.memLp v)
  have hi := memLp_one_iff_integrable.mp hLp
  apply hi.congr
  exact ae_of_all _ fun x => mul_assoc _ _ _

theorem geometric_integral_expand (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : Continuous φ) (r : ι → ℝ) (u v : ι → Lp ℝ 2 μ) :
    (∫ x, φ x*geometricBandForm r (fun i => u i x) (fun i => v i x) ∂μ) =
      ∑ i, ∑ j, (1-r i*r j)⁻¹ * ∫ x, φ x*(u i x*v j x) ∂μ := by
  let k i j := (1-r i*r j)⁻¹
  let f (i j : ι) (x : Amb n) := k i j*(φ x*(u i x*v j x))
  have hi (i j : ι) : Integrable (f i j) μ :=
    (represented_mul_integrable hμ hφ (u i) (v j)).const_mul _
  have he : (fun x => φ x*geometricBandForm r (fun i => u i x) (fun i => v i x)) =
      fun x => ∑ i, ∑ j, f i j x := by
    funext x
    unfold geometricBandForm
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold f k
    ring
  rw [he,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_const_mul _ _

theorem geometric_integral_integrable (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : Continuous φ) (r : ι → ℝ) (u v : ι → Lp ℝ 2 μ) :
    Integrable (fun x => φ x*geometricBandForm r (fun i => u i x) (fun i => v i x)) μ := by
  let f (i j : ι) (x : Amb n) := (1-r i*r j)⁻¹*(φ x*(u i x*v j x))
  refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ =>
    (represented_mul_integrable hμ hφ (u i) (v j)).const_mul ((1-r i*r j)⁻¹)))).congr ?_
  change (fun x => ∑ i, ∑ j, f i j x) =ᵐ[μ] _
  apply ae_of_all
  intro x
  unfold geometricBandForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  ring

theorem geometric_integral_tendsto (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : Continuous φ) (r : ι → ℝ) {u v : ℕ → ι → Lp ℝ 2 μ}
    {a b : ι → Lp ℝ 2 μ} (hu : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (a i)))
    (hv : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (b i))) :
    Tendsto (fun k => ∫ x, φ x*geometricBandForm r (fun i => u k i x) (fun i => v k i x) ∂μ)
      atTop (𝓝 (∫ x, φ x*geometricBandForm r (fun i => a i x) (fun i => b i x) ∂μ)) := by
  simp_rw [geometric_integral_expand hμ hφ]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ =>
    (graphWeightedPair_tendsto hμ hφ (hu i) (hv j)).const_mul _)

theorem graphMajorant_smooth_dual (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hPair : SmoothPair ρ A) (r : ι → ℝ) (u : ι → Amb n → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ φ x) :
    (∫ x, Lop A φ x*lowBandMajorant r u x ∂weighted ρ) ≤
      (3/2)*(∫ x, φ x*lowBandMajorant r u x ∂weighted ρ) +
        ∫ x, φ x*bandGeneratorError A r u x ∂weighted ρ := by
  let τ := weighted ρ
  let w := lowBandMajorant r u
  let e := bandGeneratorError A r u
  have hw := lowBandMajorant_smooth r u hu
  have hA := hPair.2.2.1
  have hSym : mixedEnergy τ A φ w = mixedEnergy τ A w φ :=
    integral_congr_ae (hA.2.2.2.1.mono fun x hx => (hx.2.1 _ _).trans (real_inner_comm _ _))
  have hEq := (mixedEnergy_eq_integral_Lop hn hPair hφ hw).symm.trans
    (hSym.trans (mixedEnergy_eq_integral_Lop hn hPair hw hφ))
  have hU (i : ι) : Continuous (bandEigenResidual A r u i) :=
    (continuous_Lop hPair.2.1.continuous (hu i)).sub ((hu i).continuous.const_mul _)
  have he : Continuous e := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((((hu i).continuous.mul (hU j)).add ((hu j).continuous.mul (hU i))).const_mul _)
  have hi : Integrable (fun x => (3/2)*(φ x*w x)) τ :=
    (hA.integrable (hφ.continuous.mul hw.continuous)).const_mul _
  have hj : Integrable (fun x => φ x*e x) τ := hA.integrable (hφ.continuous.mul he)
  change (∫ x, Lop A φ x*w x ∂τ) ≤ (3/2)*(∫ x, φ x*w x ∂τ)+∫ x, φ x*e x ∂τ
  rw [show (∫ x,Lop A φ x*w x ∂τ) = ∫ x,φ x*Lop A w x ∂τ from by
    simpa only [mul_comm] using hEq]
  rw [← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_ae (hA.integrable (hφ.continuous.mul (continuous_Lop hPair.2.1.continuous hw)))
    (hi.add hj)
  filter_upwards [hA.2.1] with x hx
  change φ x*Lop A w x ≤ (3/2)*(φ x*w x)+φ x*e x
  exact (mul_le_mul_of_nonneg_left
    (lowBandMajorant_generator_residual_le r u hr₀ hr₁ hu x (hPair.2.2.2 x hx).2.1)
    (hφ₀ x hx)).trans_eq (by ring)

end YauGap.Selection
