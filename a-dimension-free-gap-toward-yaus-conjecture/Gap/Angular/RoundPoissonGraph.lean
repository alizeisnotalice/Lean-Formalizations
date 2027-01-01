module

public import Gap.Core.Poisson.Solution
public import Gap.Endpoint.RoundHeatPrimitiveGraph
public import Gap.Selection.RoundGraphPoincare

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

variable {n : ℕ}

/-- The physical second-order graph with the single round-volume mean removed. -/
def CenteredRoundDomain (n : ℕ) : Submodule ℝ (RoundDomain n) :=
  ((lpMean (round n)).comp roundH2Value).ker

instance (n : ℕ) : CompleteSpace (CenteredRoundDomain n) :=
  ((lpMean (round n)).comp roundH2Value).isClosed_ker.isComplete.completeSpace_coe

theorem centeredRoundDomain_dist {u v : CenteredRoundDomain n} :
    dist u v = ‖u-v‖ := by
  change dist u.val.val v.val.val = ‖u.val.val-v.val.val‖
  exact dist_eq_norm _ _

/-- Projection of volume loads off the constant mode. -/
def centerRoundLoad (n : ℕ) : RoundL2 n →L[ℝ] RoundL2 n :=
  ContinuousLinearMap.id ℝ _ - (lpMean (round n)).smulRight (lpOne (round n))

theorem centerRoundLoad_apply (f : RoundL2 n) :
    centerRoundLoad n f = f - lpMean (round n) f • lpOne (round n) := rfl

theorem centerRoundLoad_ae (f : RoundL2 n) {F : Amb n → ℝ} (hF : f =ᵐ[round n] F) :
    centerRoundLoad n f =ᵐ[round n] fun x ↦ F x - ∫ y, F y ∂round n := by
  rw [centerRoundLoad_apply,lpMean_ae_eq _ _ hF]
  filter_upwards [Lp.coeFn_sub f ((∫ y, F y ∂round n) • lpOne (round n)),
    Lp.coeFn_smul (∫ y, F y ∂round n) (lpOne (round n)),lpOne_ae (round n),hF]
    with x hx hs ho hf
  simpa [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ho,hf,hs] using hx

/-- A fixed-dimensional inverse estimate for the actual centered second-order graph. -/
theorem centered_round_graph_D_bound (hn : 0 < n) :
    ∃ C : NNReal, ∀ u : CenteredRoundDomain n, ‖u‖ ≤ C * ‖roundH2D n u.val‖ := by
  obtain ⟨C,hC,hP⟩ := round_graph_poincare hn
  refine ⟨⟨max 1 (Real.sqrt C),le_trans zero_le_one (le_max_left _ _)⟩, fun u ↦ ?_⟩
  have hm : lpMean (round n) (roundH2Value u.val) = 0 := u.property
  obtain ⟨hG,hH⟩ := physical_jet_components_le hn u.val
  have hV : ‖roundH2Value u.val‖ ≤ Real.sqrt C * ‖roundH2Gradient u.val‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC.le]
    simpa [hm] using hP u.val
  change ‖u.val.val‖ ≤ max 1 (Real.sqrt C) * ‖roundH2D n u.val‖
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨?_,⟨?_,?_⟩⟩
  · exact hV.trans <| (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact hG.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · exact hH.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))

def centeredRoundD (n : ℕ) : CenteredRoundDomain n →L[ℝ] RoundL2 n :=
  (roundH2D n).comp (CenteredRoundDomain n).subtypeL

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every square-integrable volume load has a unique centered graph potential
whose weak negative Laplacian is its centered part. -/
theorem centered_round_poisson_existsUnique (hn : 0 < n) (f : RoundL2 n) :
    ∃! u : CenteredRoundDomain n, centeredRoundD n u = centerRoundLoad n f := by
  obtain ⟨C,hC⟩ := centered_round_graph_D_bound hn
  have hAnti : AntilipschitzWith C (centeredRoundD n) :=
    (centeredRoundD n).antilipschitz_of_bound (K := C) (fun u ↦ hC u)
  let S : Set (RoundL2 n) := centerRoundLoad n ⁻¹' range (centeredRoundD n)
  have hUniform : UniformContinuous (centeredRoundD n : CenteredRoundDomain n → RoundL2 n) := by
    have hD : UniformContinuous ((roundH2D n) : RoundDomain n → RoundL2 n) :=
      (roundH2D n).uniformContinuous
    exact hD.comp uniformContinuous_subtypeVal
  have hS : IsClosed S := (hAnti.isClosed_range hUniform).preimage
    (centerRoundLoad n).continuous
  let lift (φ : Limit.SmoothSphereTests n) :=
    smoothRoundH2 (round n) (round_support n) φ.val φ.property
  have hDense : DenseRange (fun φ ↦ roundH2Value (lift φ)) :=
    (denseRange_roundH2Value hn).comp (smoothRoundH2_denseRange (round_support n))
      roundH2Value.continuous
  have hAll : ∀ f, f ∈ S := by
    intro f
    apply closure_minimal _ hS (hDense f)
    rintro _ ⟨φ,rfl⟩
    let c := ∫ y, φ.val y ∂round n
    have hφ : ContDiff ℝ ∞ φ.val := φ.property
    have hφ₀ : ContDiff ℝ ∞ (fun x ↦ φ.val x-c) := hφ.sub contDiff_const
    have hInt : Integrable φ.val (round n) :=
      (memLp_roundSupport (round_support n) hφ.continuous).integrable (by norm_num)
    have hMean : (∫ y, φ.val y-c ∂round n) = 0 := by
      rw [integral_sub hInt (integrable_const _)]
      simp [c]
    obtain ⟨g,hg,hgm,hD⟩ := smooth_poisson_centered hn hφ₀ hMean
    let u := smoothRoundH2 (round n) (round_support n) g hg
    have hu : u ∈ CenteredRoundDomain n := by
      change lpMean (round n) (roundH2Value u) = 0
      have hu : roundH2Value u =ᵐ[round n] g :=
        (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
      rw [lpMean_ae_eq _ _ hu,hgm]
    refine ⟨⟨u,hu⟩,Lp.ext ?_⟩
    change roundH2D n u =ᵐ[round n] centerRoundLoad n (roundH2Value (lift φ))
    refine ((roundH2D_smooth_ae hg).trans ((round_support n).mono hD)).trans ?_
    exact (centerRoundLoad_ae _ (memLp_roundSupport (round_support n) hφ.continuous).coeFn_toLp).symm
  obtain ⟨u,hu⟩ := hAll f
  exact ⟨u,hu,fun v hv ↦ hAnti.injective (hv.trans hu.symm)⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The centered Poisson solution depends continuously and linearly on the
physical volume load. The fixed-dimensional bound is used only to close the graph. -/
def centeredRoundPoisson (hn : 0 < n) : RoundL2 n →L[ℝ] CenteredRoundDomain n := by
  let u : RoundL2 n → CenteredRoundDomain n := fun f ↦
    (centered_round_poisson_existsUnique hn f).exists.choose
  have hu : ∀ f, centeredRoundD n (u f) = centerRoundLoad n f :=
    fun f ↦ (centered_round_poisson_existsUnique hn f).exists.choose_spec
  let C := (centered_round_graph_D_bound hn).choose
  have hC : ∀ v : CenteredRoundDomain n, ‖v‖ ≤ (C : ℝ) * ‖centeredRoundD n v‖ :=
    (centered_round_graph_D_bound hn).choose_spec
  have hAnti : AntilipschitzWith C (centeredRoundD n : CenteredRoundDomain n → RoundL2 n) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [centeredRoundDomain_dist,dist_eq_norm,← map_sub]
    exact hC (u-v)
  have hInj := hAnti.injective
  let T : RoundL2 n →ₗ[ℝ] CenteredRoundDomain n :=
    { toFun := u
      map_add' := fun f g ↦ hInj (by simp only [map_add,hu])
      map_smul' := fun c f ↦ hInj (by simp only [map_smul,hu,RingHom.id_apply]) }
  have hBound (f : RoundL2 n) : ‖T f‖ ≤ C * ‖centerRoundLoad n‖ * ‖f‖ := by
    change ‖u f‖ ≤ C * ‖centerRoundLoad n‖ * ‖f‖
    refine (hC _).trans ?_
    rw [hu,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((centerRoundLoad n).le_opNorm f) C.coe_nonneg
  refine ⟨T, ?_⟩
  have hLip : LipschitzWith (C * ‖centerRoundLoad n‖₊) T := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [centeredRoundDomain_dist,dist_eq_norm]
    have he : T (f-g) = T f-T g := by
      rw [sub_eq_add_neg, map_add, map_neg]
      apply Subtype.ext
      apply Subtype.ext
      exact (sub_eq_add_neg (T f).val.val (T g).val.val).symm
    rw [← he]
    exact hBound (f-g)
  exact hLip.continuous

set_option backward.isDefEq.respectTransparency false in
theorem centeredRoundPoisson_D (hn : 0 < n) (f : RoundL2 n) :
    roundH2D n (centeredRoundPoisson hn f).val = centerRoundLoad n f := by
  let u := (centered_round_poisson_existsUnique hn f).exists.choose
  have hSol : centeredRoundD n u = centerRoundLoad n f :=
    (centered_round_poisson_existsUnique hn f).exists.choose_spec
  change centeredRoundD n u = centerRoundLoad n f
  exact hSol

end YauGap.Geometry
