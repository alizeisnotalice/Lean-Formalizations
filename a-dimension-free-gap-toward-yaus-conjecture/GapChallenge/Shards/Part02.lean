module
public import GapChallenge.Shards.Part01
public import Gap.Geometry.HeatTraceCommutation
public import Gap.Recovery.AnnulusNormalSource
public import Gap.Angular.MixedDerivativeAssembly
public import Gap.Moving.IntrinsicHeatGraph
public import Gap.Recovery.RoundResolventCross
public import Gap.Core.Quadratic
public import Gap.Endpoint.ProjectionPairing
public import Gap.Geometry.RoundRoughSemigroup
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Gap.Moving.KernelSpatialTransport
public import Gap.Recovery.TraceDetection
public import Gap.Angular.ActualAngularEnergy
public import Gap.Moving.ActualSaturation


/- Original independently audited shadow block: GapChallenge.Core.Poisson.Scale -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem average_dilation {g : Amb n → ℝ} (hg : Continuous g) :
    roundAverage n (unitPhysicalCoefficient n g hg) = ∫ x, g x ∂round n := by
  have hd : Continuous (fun x : Amb n => g (Real.sqrt n • x)) :=
    hg.comp ((Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).continuous)
  change roundAverage n (roundRestrict _ hd) = _
  rw [roundAverage_apply,integral_roundRestrict,integral_round n g hg,div_eq_inv_mul,
    measureReal_def,measureReal_def,roundVolume_univ]

theorem rescale (hn : 0 < n) (f : SmoothSphereTests n) (z : RoundSphere n) :
    physicalSmoothTest n f (radial n z) = smoothUnitRestrict n f z := by
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  unfold radial physicalSmoothTest
  rw [inv_smul_smul₀ hr]
  rfl

theorem rescale_lap (hn : 0 < n) (f : SmoothSphereTests n) (z : RoundSphere n) :
    roundLaplaceLinear n f z = n * lapS (physicalSmoothTest n f) (radial n z) := by
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have he : (fun y => physicalSmoothTest n f (Real.sqrt n • y)) = f.val := by
    funext y
    simp only [physicalSmoothTest, inv_smul_smul₀ hr]
  have hl := unitLap_dilation hn (smooth_physicalSmoothTest n f)
    (show ‖z.val‖ = 1 by simp)
  rw [he,unitDivergence_eq_sphereDivergence,unitGrad_eq_roundGradient] at hl
  exact hl

theorem radial_surj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ z : RoundSphere n, radial n z = x := by
  refine ⟨roundUnitPoint hn x,?_⟩
  rw [radial,roundUnitPoint_on_sphere hn hx,smul_inv_smul₀
    (Real.sqrt_pos.mpr (show (0:ℝ) < n by exact_mod_cast hn)).ne']

theorem average_restrict (hn : 0 < n) (f : SmoothSphereTests n) :
    roundAverage n (smoothUnitRestrict n f) = ∫ x, physicalSmoothTest n f x ∂round n := by
  rw [← average_dilation (smooth_physicalSmoothTest n f).continuous]
  exact congrArg _ (ContinuousMap.ext fun z => (rescale hn f z).symm)

theorem norm_center (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SmoothSphereTests n,
      ‖centerRoundMap n (smoothUnitRestrict n f)‖ ≤ D * ‖roundLaplaceLinear n f‖ := by
  obtain ⟨a,ha,hK⟩ := heat_floor hn
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro f
  let u := physicalSmoothTest n f
  let C := ‖centerRoundMap n (smoothUnitRestrict n f)‖
  let L := ‖roundLaplaceLinear n f‖
  let m := ∫ z, u z ∂round n
  have hu := smooth_physicalSmoothTest n f
  have hc (z : RoundSphere n) : centerRoundMap n (smoothUnitRestrict n f) z = u (radial n z) - m := by
    rw [centerRoundMap_apply,average_restrict hn,← rescale hn]
  have hb (x) (hx : x ∈ shell n) : |u x - m| ≤ C := by
    obtain ⟨z,rfl⟩ := radial_surj hn hx
    rw [← hc,← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  have hl (x) (hx : x ∈ shell n) : |lapS u x| ≤ L := by
    obtain ⟨z,rfl⟩ := radial_surj hn hx
    have hL := (roundLaplaceLinear n f).norm_coe_le_norm z
    rw [Real.norm_eq_abs,rescale_lap hn,abs_mul,Nat.abs_cast] at hL
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans hL
  have hM : C ≤ (1-a)*C + L := by
    have he (z : RoundSphere n) :
        ‖centerRoundMap n (smoothUnitRestrict n f) z‖ ≤ (1-a)*C + L := by
      have hp := heat_centered hn hu.continuous (norm_radial z) (hK _ (norm_radial z)) hb
      have hd := heat_laplace_error hn hu (norm_radial z) hl
      rw [Real.norm_eq_abs,hc]
      exact (abs_sub_le _ (heatApply (kernel n) 1 u (radial n z)) _).trans
        (by rw [add_comm,abs_sub_comm (u _)]; exact add_le_add hp hd)
    exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans (he (unitBasePoint n)))).mpr he
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  change C*a ≤ L
  linarith only [hM]

end YauGap.Poisson

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Inverse -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

abbrev InputPair (n : ℕ) := SmoothSphereTests n × ℝ

def load (n : ℕ) : InputPair n →ₗ[ℝ] UnitValues n :=
  (roundLaplaceLinear n).comp (LinearMap.fst ℝ _ _) +
    (LinearMap.snd ℝ (SmoothSphereTests n) ℝ).smulRight 1

def value (n : ℕ) : InputPair n →ₗ[ℝ] UnitValues n :=
  (centerRoundMap n).toLinearMap.comp ((smoothUnitRestrict n).comp (LinearMap.fst ℝ _ _))

theorem load_apply (p : InputPair n) :
    load n p = roundLaplaceLinear n p.1 + p.2 • 1 := rfl

theorem center_load (p : InputPair n) : centerRoundMap n (load n p) = roundLaplaceLinear n p.1 := by
  rw [load_apply,map_add,centerRoundMap_roundLaplaceLinear,map_smul]
  have he : centerRoundMap n 1 = 0 := by
    ext x
    rw [centerRoundMap_apply,roundAverage_one]
    simp
  rw [he,smul_zero,add_zero]

theorem avg_load (p : InputPair n) : roundAverage n (load n p) = p.2 := by
  rw [load_apply,map_add,roundAverage_roundLaplaceLinear,map_smul,roundAverage_one]
  simp

theorem dense_load (n : ℕ) : DenseRange (load n) := by
  intro g
  obtain ⟨f,hf⟩ := exists_laplace_approximants (centerRoundMap n g) (roundAverage_centerRoundMap g)
  have hlim := hf.add_const (roundAverage n g • (1 : UnitValues n))
  have he : centerRoundMap n g + roundAverage n g • 1 = g :=
    sub_add_cancel _ _
  rw [he] at hlim
  exact mem_closure_of_tendsto hlim (Eventually.of_forall
    fun j => ⟨(f j, roundAverage n g),rfl⟩)

theorem value_bound (hn : 0 < n) : ∃ C : ℝ, ∀ p : InputPair n, ‖value n p‖ ≤ C * ‖load n p‖ := by
  obtain ⟨D,hD,h⟩ := norm_center hn
  refine ⟨D * ‖centerRoundMap n‖,?_⟩
  intro p
  have hi := (centerRoundMap n).le_opNorm (load n p)
  rw [center_load] at hi
  rw [mul_assoc]
  exact (h p.1).trans (mul_le_mul_of_nonneg_left hi hD.le)

/-- This inverse removes the constant component and uses a zero-mean
normalization for the output. -/
def inverse (n : ℕ) : UnitValues n →L[ℝ] UnitValues n :=
  (value n).extendOfNorm (load n)

theorem inverse_load (hn : 0 < n) (p : InputPair n) :
    inverse n (load n p) = centerRoundMap n (smoothUnitRestrict n p.1) :=
  LinearMap.extendOfNorm_eq (dense_load n) (value_bound hn) p

theorem inverse_centered (hn : 0 < n) (g : UnitValues n) : roundAverage n (inverse n g) = 0 := by
  have hclosed : IsClosed {g | roundAverage n (inverse n g) = 0} :=
    isClosed_eq ((roundAverage n).continuous.comp (inverse n).continuous) continuous_const
  refine (dense_load n).induction_on g hclosed ?_
  intro p
  rw [inverse_load hn,roundAverage_centerRoundMap]

end YauGap.Poisson

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Rotations -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

variable (e : Amb n ≃ₗᵢ[ℝ] Amb n)

def rotate (f : SmoothSphereTests n) : SmoothSphereTests n :=
  ⟨f.val ∘ e,(SmoothSphereTests.smooth f).comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff⟩

theorem rotate_load (p : InputPair n) :
    precompUnitIso e (load n p) = load n (rotate e p.1,p.2) := by
  rw [load_apply,load_apply,map_add,map_smul,precompUnitIso_one]
  apply congrArg (· + p.2 • (1:UnitValues n))
  ext z
  exact (roundLaplacian_precomp_iso e (SmoothSphereTests.smooth p.1) z.val).symm

theorem rotate_avg (g : UnitValues n) :
    roundAverage n (precompUnitIso e g) = roundAverage n g := by
  have hc : IsClosed {g | roundAverage n (precompUnitIso e g) = roundAverage n g} :=
    isClosed_eq ((roundAverage n).continuous.comp (precompUnitIso e).continuous)
      (roundAverage n).continuous
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [rotate_load,avg_load,avg_load]

theorem rotate_center (g : UnitValues n) :
    centerRoundMap n (precompUnitIso e g) = precompUnitIso e (centerRoundMap n g) := by
  ext z
  change centerRoundMap n (precompUnitIso e g) z = centerRoundMap n g (unitSiteRotate e z)
  rw [centerRoundMap_apply,centerRoundMap_apply,rotate_avg]
  rfl

theorem inverse_rotate (hn : 0 < n) (g : UnitValues n) :
    inverse n (precompUnitIso e g) = precompUnitIso e (inverse n g) := by
  have hc : IsClosed {g | inverse n (precompUnitIso e g) = precompUnitIso e (inverse n g)} :=
    isClosed_eq ((inverse n).continuous.comp (precompUnitIso e).continuous)
      ((precompUnitIso e).continuous.comp (inverse n).continuous)
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [rotate_load,inverse_load hn,inverse_load hn,← rotate_center]
  rfl

end YauGap.Poisson

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Smooth -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

variable (T : UnitValues n →L[ℝ] UnitValues n)
  (hT : ∀ (e : Amb n ≃ₗᵢ[ℝ] Amb n) (g : UnitValues n),
    T (precompUnitIso e g) = precompUnitIso e (T g))

include hT in
theorem smooth_radial {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => T (roundRestrict f hf.continuous) (unitRadialSite y)) x := by
  let q := unitRadialSite x
  let R (y : Amb n) := q.val + radialRetraction y
  have hq : ‖q.val‖ = 1 := by simp
  have hR : R x ≠ 0 := by
    change q.val + radialRetraction x ≠ 0
    rw [← unitRadialSite_ne_zero hx]
    intro he
    have hz : (2:ℝ) • q.val = 0 := by rw [two_smul]; exact he
    have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num : (2:ℝ) ≠ 0)
    simp [h0] at hq
  have hc : ContinuousAt R x :=
    continuousAt_const.add (contDiffAt_radialRetraction (k := ∞) hx).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ R y ≠ 0 :=
    (isOpen_compl_singleton.eventually_mem hx).and
      (hc.eventually (isOpen_compl_singleton.eventually_mem hR))
  let ev : UnitValues n →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
  have he : ContDiffAt ℝ ∞ (fun y => T (rotatedUniformData hf.continuous q y) q) x :=
    (ev.comp T).contDiff.contDiffAt.comp x (contDiffAt_rotatedUniformData hf q hx hR)
  apply he.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hm : unitSiteRotate (siteReflection (R y)) q = unitRadialSite y := by
    apply Subtype.ext
    change siteReflection (q.val + radialRetraction y) q.val = (unitRadialSite y).val
    rw [unitRadialSite_ne_zero hy.1]
    exact siteReflection_moves_unit hq (norm_radialRetraction hy.1) hy.2
  rw [rotatedUniformData_eq,hT,← hm]
  rfl

include hT in
theorem smooth_image {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u : SmoothSphereTests n, smoothUnitRestrict n u = T (roundRestrict f hf.continuous) := by
  let u := T (roundRestrict f hf.continuous)
  let W := fun y => u (unitRadialSite y)
  let χ (y : Amb n) := Real.smoothTransition (2*‖y‖^2-1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))).sub contDiff_const)
  let F (y : Amb n) := χ y * W y
  have hc : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases hy : y = 0
    · subst y
      apply (show ContDiffAt ℝ ∞ (fun _ : Amb n => (0:ℝ)) 0 from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:Amb n) (by norm_num : (0:ℝ) < 1/2)] with z hz
      have hz' : ‖z‖ < 1/2 := by simpa [mem_ball,dist_zero_right] using hz
      have he : χ z = 0 := Real.smoothTransition.zero_of_nonpos
        (by nlinarith only [hz',norm_nonneg z,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz'.le)])
      exact mul_eq_zero_of_left he _
    · exact hχ.contDiffAt.mul (smooth_radial T hT hf hy)
  refine ⟨⟨F,hc⟩,?_⟩
  ext q
  change χ q.val * u (unitRadialSite q.val) = u q
  have he : χ q.val = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [show ‖q.val‖ = 1 by simp]; norm_num)
  rw [he,unitRadialSite_on_unit,one_mul]

end YauGap.Poisson

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Pairing -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem avg_pair (hn : 0 < n) (f g : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n f * smoothUnitRestrict n g) =
      n * ∫ y, lapS (physicalSmoothTest n f) y * physicalSmoothTest n g y ∂round n := by
  let H := fun y => (n:ℝ) * (lapS (physicalSmoothTest n f) y * physicalSmoothTest n g y)
  have hc : Continuous H := continuous_const.mul
    ((Geometry.contDiff_lapS (smooth_physicalSmoothTest n f)).continuous.mul
      (smooth_physicalSmoothTest n g).continuous)
  have he : roundLaplaceLinear n f * smoothUnitRestrict n g = unitPhysicalCoefficient n H hc := by
    ext q
    change roundLaplaceLinear n f q * smoothUnitRestrict n g q =
      (n:ℝ)*(lapS (physicalSmoothTest n f) (radial n q) * physicalSmoothTest n g (radial n q))
    rw [rescale_lap hn,rescale hn,mul_assoc]
  rw [he,average_dilation hc]
  exact integral_const_mul _ _

theorem lap_pair (hn : 0 < n) (f g : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n f * smoothUnitRestrict n g) =
      roundAverage n (smoothUnitRestrict n f * roundLaplaceLinear n g) := by
  rw [mul_comm (smoothUnitRestrict n f),avg_pair hn,avg_pair hn,
    round_lap_pair_symm hn (smooth_physicalSmoothTest n f) (smooth_physicalSmoothTest n g)]
  simp only [mul_comm]

theorem avg_center_pair (g : UnitValues n) (f : SmoothSphereTests n) :
    roundAverage n (centerRoundMap n g * roundLaplaceLinear n f) =
      roundAverage n (g * roundLaplaceLinear n f) := by
  change roundAverage n ((g - roundAverage n g • (1 : UnitValues n)) * _) = _
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,roundAverage_roundLaplaceLinear,smul_zero,
    sub_zero]

theorem weak_eq (hn : 0 < n) (g : UnitValues n) (f : SmoothSphereTests n) :
    roundAverage n (centerRoundMap n g * smoothUnitRestrict n f) =
      roundAverage n (inverse n g * roundLaplaceLinear n f) := by
  have hc : IsClosed {g | roundAverage n (centerRoundMap n g * smoothUnitRestrict n f) =
      roundAverage n (inverse n g * roundLaplaceLinear n f)} :=
    isClosed_eq ((roundAverage n).continuous.comp ((centerRoundMap n).continuous.mul continuous_const))
      ((roundAverage n).continuous.comp ((inverse n).continuous.mul continuous_const))
  refine (dense_load n).induction_on g hc ?_
  intro p
  rw [center_load,inverse_load hn,avg_center_pair,lap_pair hn]

theorem lap_eq_of_inverse (hn : 0 < n) {g : UnitValues n} (hg : roundAverage n g = 0)
    {u : SmoothSphereTests n} (hu : smoothUnitRestrict n u = inverse n g) (v : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n u * smoothUnitRestrict n v) =
      roundAverage n (g * smoothUnitRestrict n v) := by
  have hc : centerRoundMap n g = g :=
    ContinuousMap.ext fun z => by rw [centerRoundMap_apply,hg,sub_zero]
  rw [lap_pair hn,hu,← weak_eq hn,hc]

end YauGap.Poisson

end
end

/- Original independently audited shadow block: GapChallenge.Core.Poisson.Solution -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

def pull (n : ℕ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothSphereTests n :=
  ⟨fun z => f (Real.sqrt n • z), hf.comp ((Real.sqrt n) • ContinuousLinearMap.id ℝ (Amb n)).contDiff⟩

theorem undo_pull (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    physicalSmoothTest n (pull n hf) = f := by
  funext x
  change f (Real.sqrt n • (Real.sqrt n)⁻¹ • x) = f x
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr (show (0:ℝ) < n by exact_mod_cast hn)).ne']

theorem weak_sol (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
        (∫ y, lapS u y * v y ∂round n) = -(∫ y, f y * v y ∂round n) := by
  let g := fun x => -(n:ℝ)*f x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hf
  let G := unitPhysicalCoefficient n g hg.continuous
  have hG : roundAverage n G = 0 := by
    rw [show G = unitPhysicalCoefficient n g hg.continuous from rfl,average_dilation]
    unfold g
    rw [integral_const_mul,hm,mul_zero]
  obtain ⟨U,hU⟩ := smooth_image (inverse n) (fun e => inverse_rotate e hn)
    (SmoothSphereTests.smooth (pull n hg))
  change smoothUnitRestrict n U = inverse n G at hU
  refine ⟨physicalSmoothTest n U,smooth_physicalSmoothTest n U,?_,?_⟩
  · rw [← average_restrict hn,hU,inverse_centered hn]
  intro v hv
  have he := lap_eq_of_inverse hn hG hU (pull n hv)
  rw [avg_pair hn,undo_pull hn hv] at he
  have hprod : G * smoothUnitRestrict n (pull n hv) =
      unitPhysicalCoefficient n (fun x => g x*v x) (hg.continuous.mul hv.continuous) := rfl
  rw [hprod,average_dilation] at he
  unfold g at he
  simp only [mul_assoc,integral_neg,integral_const_mul,neg_mul] at he
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  rw [he,mul_neg]

theorem unique_by_tests (hn : 0 < n) {u f : Amb n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) (he : ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
      (∫ y, lapS u y * v y ∂round n) = -(∫ y, f y * v y ∂round n)) :
    ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  let w := fun y => lapS u y + f y
  have hd := Geometry.contDiff_lapS hu
  have hw : ContDiff ℝ ∞ w := hd.add hf
  have h := isotropic_round_stress hn
  have hz : (∫ y, w y ^ 2 ∂round n) = 0 := by
    have hi : Integrable (fun z => lapS u z * w z) (round n) :=
      h.integrable (hd.continuous.mul hw.continuous)
    have hj : Integrable (fun z => f z * w z) (round n) :=
      h.integrable (hf.continuous.mul hw.continuous)
    have hp (z) : w z ^ 2 = lapS u z*w z + f z*w z := by rw [← add_mul,sq]
    simp only [hp]
    rw [integral_add hi hj,he w hw,neg_add_cancel]
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (w z))
    (h.integrable (hw.continuous.pow 2))).mp hz
  intro x hx
  have ho : w x ^ 2 = 0 := round_eq_on_sphere_of_ae hn (hw.continuous.pow 2) continuous_const ha hx
  exact neg_eq_iff_add_eq_zero.mpr (sq_eq_zero_iff.mp ho)

end YauGap.Poisson

namespace YauGap

theorem smooth_poisson_centered {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  obtain ⟨u,hu,h0,he⟩ := Poisson.weak_sol hn hf hm
  exact ⟨u,hu,h0,Poisson.unique_by_tests hn hu hf he⟩

theorem smooth_poisson {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : (∫ x, f x ∂round n) = 0) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ ∀ x, ‖x‖ = Real.sqrt n → -lapS u x = f x := by
  obtain ⟨u,hu,_,he⟩ := smooth_poisson_centered hn hf hm
  exact ⟨u,hu,he⟩

end YauGap

end
end

/- Original independently audited shadow block: GapChallenge.Core.Mixed.Hodge -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def Tangent (α : Amb n → Amb n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ⟪α x,x⟫_ℝ = 0

end YauGap.Mixed

end
end

/- Original independently audited shadow block: GapChallenge.Core.SmoothResolvent -/
section
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap
open Geometry Moving Selection Recovery Limit

variable {n : ℕ} {ρ F G b : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}

/-- The smooth test included into the weighted Hilbert space, with the same
representative in the closed second-derivative graph. -/
def smoothValue (p : RoundDensityBounds ρ) (f : SmoothSphereTests n) : Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p (smoothGraphMap n f)

end YauGap

end
end

/- Original independently audited shadow block: GapChallenge.Core.Mixed.Pair -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def intrinsic (ρ : Amb n → ℝ) (A : Amb n → End n) (α : Amb n → Amb n) :=
  ∫ x, ⟪A x (α x),α x⟫_ℝ ∂weighted ρ

end YauGap.Mixed

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transfer.Volume -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def Bounded (M : ℝ) (F : Amb n → ℝ) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → |F x| ≤ M

end YauGap.Transfer

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transfer.Source -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}


def stressSource (ρ : Amb n → ℝ) (A : Amb n → End n) (w : Amb n → ℝ) (x : Amb n) :=
  (ρ x*w x) • A x

end YauGap.Transfer

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ActualTraceDetection -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem round_lapS_const (c : ℝ) : lapS (fun _ : Amb n => c) = 0 := by
  have h : gradS (fun _ : Amb n => c) = 0 := by
    funext x
    change proj x (gradient (fun _ : Amb n => c) x) = 0
    simp [gradient]
  unfold lapS
  rw [h]
  funext x
  simp [divS,covD]

/-- A smooth representative of the actual heat primitive of a smooth
source, and its precise pointwise Poisson equation on the sphere. -/
theorem smooth_scaled_round_heat_primitive (hn : 0 < n)
    {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → U x = s⁻¹*Endpoint.roundHeatPrimitive n l F x) ∧
      ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        s*lapS U x = scalarRotationHeat hn (Real.toNNReal l) F x - F x := by
  let c := ∫ x, F x ∂round n
  let Fc := fun x => F x-c
  have hFc := hF.sub (contDiff_const (c := c))
  have hM : (∫ x, Fc x ∂round n) = 0 := by
    change (∫ x, F x-c ∂round n) = 0
    have hMass : (round n).real Set.univ = 1 := by simp [measureReal_def]
    rw [integral_sub (round_integrable_of_continuous hF.continuous) (integrable_const c),
      integral_const, hMass, one_smul]
    exact sub_self c
  obtain ⟨v,hv,hvLap⟩ := smooth_poisson hn hFc hM
  have hLap (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      lapS v x = c-F x := by
    have he := hvLap x hx
    change -lapS v x = F x-c at he
    linarith only [he]
  let P := scalarRotationHeat hn (Real.toNNReal l)
  let u := fun x => v x-(P v x-l*c)
  let U := s⁻¹ • u
  have hP : ContDiff ℝ ∞ (P v) := scalarRotationHeat_contDiff hn (Real.toNNReal l) hv
  have hu : ContDiff ℝ ∞ u := hv.sub (hP.sub contDiff_const)
  have hU : ContDiff ℝ ∞ U := hu.const_smul s⁻¹
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    rw [round_heat_primitive_charge hn hl hv hF.continuous hLap hx]
    change s⁻¹*(v x-(P v x-l*c)) = _
    ring
  · intro x hx
    rw [congrFun (lapS_smul s⁻¹ hu) x, Pi.smul_apply, smul_eq_mul]
    have huEq : lapS u x = lapS v x - (lapS (P v) x - lapS (fun _ : Amb n => l*c) x) := by
      have hc : ContDiff ℝ ∞ (fun _ : Amb n => l*c) := contDiff_const
      have hPc : ContDiff ℝ ∞ (P v - fun _ => l*c) := hP.sub hc
      rw [show u = v - (P v - fun _ => l*c) from rfl,
        lapS_sub_smooth hv hPc, Pi.sub_apply, lapS_sub_smooth hP hc, Pi.sub_apply]
    rw [huEq,round_lapS_const,Pi.zero_apply,hLap x hx,
      scalarRotationHeat_solution_lap hn (Real.toNNReal l) hv hF.continuous hLap hx]
    change s*(s⁻¹*(c-F x-(c-P F x-0))) = P F x-F x
    field_simp
    ring

end YauGap.Recovery

end
end
