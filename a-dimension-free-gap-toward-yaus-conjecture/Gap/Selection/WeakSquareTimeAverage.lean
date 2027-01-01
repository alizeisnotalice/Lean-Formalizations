module

public import Gap.Selection.DenseHilbertDual
public import Gap.Recovery.ObservedVectorLp

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology InnerProductSpace ENNReal

namespace YauGap.Selection

variable {X R H : Type*} [MeasurableSpace X] [MeasurableSpace R]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {μ : Measure X} {τ : Measure R}

omit [MeasurableSpace R] [CompleteSpace H] in
private theorem timed_inner_congr {Z : R → X → H} {v w : X → H} (he : v =ᵐ[μ] w) :
    (fun r => ∫ x,⟪Z r x,v x⟫_ℝ ∂μ) = fun r => ∫ x,⟪Z r x,w x⟫_ℝ ∂μ := by
  funext r
  exact integral_congr_ae (he.mono fun x hx => congrArg (fun v => ⟪Z r x,v⟫_ℝ) hx)

omit [MeasurableSpace R] [CompleteSpace H] in
private theorem explicit_time_pair_of_Lp {Z : R → X → H}
    (hZ : ∀ r, MemLp (Z r) 2 μ) (W : Lp H 2 μ) (r : R) :
    ⟪(hZ r).toLp (Z r),W⟫_ℝ = ∫ x,⟪Z r x,W x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((MemLp.coeFn_toLp (hZ r)).mono fun x hx =>
    congrArg (fun z => ⟪z,W x⟫_ℝ) hx)

/-- The bounded weak temporal integral of square-integrable spatial slices
belongs to every closed linear subspace containing those slices almost
everywhere. This recovers a summed Sobolev jet by taking the closed jet graph. -/
theorem weak_square_time_average_exists {Z : R → X → H}
    (hZ : ∀ r, MemLp (Z r) 2 μ) (K : Submodule ℝ (Lp H 2 μ)) (hK : IsClosed (K : Set (Lp H 2 μ)))
    (hZK : ∀ᵐ r ∂τ, (hZ r).toLp (Z r) ∈ K)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ W : X → H, StronglyMeasurable W → Integrable (fun x => ‖W x‖^2) μ →
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂μ) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂μ ∂τ| ≤ B*Real.sqrt (∫ x,‖W x‖^2 ∂μ)) :
    ∃ u : Lp H 2 μ, u ∈ K ∧ ‖u‖ ≤ B ∧ ∀ W : Lp H 2 μ,
      ⟪u,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂μ ∂τ := by
  let Zi (r : R) := (hZ r).toLp (Z r)
  have hPair (W : Lp H 2 μ) :
      Integrable (fun r => ⟪Zi r,W⟫_ℝ) τ ∧ |∫ r,⟪Zi r,W⟫_ℝ ∂τ| ≤ B*‖W‖ := by
    let g := (Lp.aestronglyMeasurable W).mk W
    have hg : StronglyMeasurable g := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk
    have he : (fun x => W x) =ᵐ[μ] g := (Lp.aestronglyMeasurable W).ae_eq_mk
    have hW : MemLp (fun x => W x) 2 μ := Lp.memLp W
    have hW₂ := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
    have hg₂ : Integrable (fun x => ‖g x‖^2) μ :=
      hW₂.congr (he.mono fun _ hx => congrArg (fun z : H => ‖z‖^2) hx)
    have ht : (fun r => ⟪Zi r,W⟫_ℝ) = (fun r => ∫ x,⟪Z r x,g x⟫_ℝ ∂μ) :=
      (funext (explicit_time_pair_of_Lp hZ W)).trans (timed_inner_congr (Z := Z) he)
    rw [ht]
    have hnorm : ‖W‖^2 = ∫ x,‖g x‖^2 ∂μ :=
      (YauGap.Recovery.hilbert_Lp_normSq W).trans (integral_congr_ae (he.mono fun _ hx => congrArg (fun z : H => ‖z‖^2) hx))
    simpa only [← hnorm,Real.sqrt_sq (norm_nonneg W)] using hBound g hg hg₂
  let F : Lp H 2 μ →ₗ[ℝ] ℝ := {
    toFun := fun W => ∫ r,⟪Zi r,W⟫_ℝ ∂τ
    map_add' := by intro U W; simp only [inner_add_right,integral_add (hPair U).1 (hPair W).1]
    map_smul' := by intro a W; simp only [real_inner_smul_right,integral_const_mul,smul_eq_mul,
      RingHom.id_apply] }
  let T := F.mkContinuous B (fun W => by
    simpa only [F,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs] using (hPair W).2)
  let u := (toDual ℝ (Lp H 2 μ)).symm T
  have hu (W : Lp H 2 μ) : ⟪u,W⟫_ℝ = ∫ r,⟪Zi r,W⟫_ℝ ∂τ := toDual_symm_apply
  have hn : ‖u‖ ≤ B := (le_of_eq ((toDual ℝ (Lp H 2 μ)).symm.norm_map T)).trans
    (LinearMap.mkContinuous_norm_le F hB _)
  refine ⟨u,?_,hn,fun W => (hu W).trans (integral_congr_ae
    (ae_of_all _ fun r => explicit_time_pair_of_Lp hZ W r))⟩
  have : CompleteSpace K := hK.completeSpace_coe
  rw [← K.orthogonal_orthogonal]
  apply (Kᗮ.mem_orthogonal u).mpr
  intro W hWo
  rw [real_inner_comm,hu]
  have hNull : (fun r => ⟪Zi r,W⟫_ℝ) =ᵐ[τ] (0 : R → ℝ) :=
    hZK.mono (fun r hr => (K.mem_orthogonal W).mp hWo _ hr)
  rw [integral_congr_ae hNull]
  exact integral_zero _ _

end YauGap.Selection
