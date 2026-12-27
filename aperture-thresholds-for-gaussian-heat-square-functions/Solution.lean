module

public import Mathlib
public import R245.ActualPaperAudit
public import Spatial
public import ExactTwo

@[expose] public section

/-!
# Aperture Thresholds for Gaussian Heat Square Functions

Peng, Tang and Zheng, Hexagon 2612.07293v2. The dimension is positive.
The input to the norm is any complex Lᵖ function. Time and spatial integration
of nonnegative energies use extended values.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace PTZ.R245

/-- The real Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Density of the centered Gaussian of covariance 2t times the identity at positive t. -/
def kernel {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))

/-- Complex heat evolution P_t f, with the identity at time zero. -/
def heat {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℂ :=
  if t = 0 then f x else ∫ y : Space d, kernel t (x - y) • f y ∂volume

/-- Real heat evolution P_t g, with the identity at time zero. -/
def heatReal {d : ℕ} (g : Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  if t = 0 then g x else ∫ y : Space d, kernel t (x - y) * g y ∂volume

/-- Squared spatial gradient norm of P_t f, summing squared complex moduli. -/
def energy {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ (heat f t) x (EuclideanSpace.single i 1)‖ ^ 2

/-- Q(x,t) is the heat average at time λt of the spatial gradient energy at time t. -/
def Q {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  heatReal (energy f t) (lam * t) x

/-- Equation (1), with integration over the full positive time axis. -/
def square {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Q lam f t x) ∂volume) ^ ((1 : ℝ) / 2)

/-- Output to input norm ratio for the square function. -/
def ratio {d : ℕ} (p lam : ℝ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (square lam f) (ENNReal.ofReal p) volume / eLpNorm f (ENNReal.ofReal p) volume

/-- Strong operator norm on all nonzero complex Lᵖ classes. -/
def operatorNorm (p : ℝ) (d : ℕ) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Space d → ℂ) (_ : MemLp f (ENNReal.ofReal p) volume)
    (_ : 0 < eLpNorm f (ENNReal.ofReal p) volume), ratio p lam f

/-- The threshold (p−1)/(2−p) for 1 < p < 2. -/
def threshold (p : ℝ) : ℝ := (p - 1) / (2 - p)

/-- The Gaussian witness f_d(x) = exp(−|x|²/2). -/
def gaussian (d : ℕ) (x : Space d) : ℂ := (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)

/-- The coefficient p[(p−1)−λ(2−p)] of the subcaloric energy estimate. -/
def eta (p lam : ℝ) : ℝ := p * ((p - 1) - lam * (2 - p))

/-- The averaged squared heat solution F(x,t). -/
def F {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  heatReal (fun y => ‖heat f t y‖ ^ 2) (lam * t) x

/-- Squared Euclidean gradient norm of a real scalar function. -/
def gradSq {d : ℕ} (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- The spatial Laplacian computed along the coordinate vectors. -/
def laplacian {d : ℕ} (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1))
    x (EuclideanSpace.single i 1)

/-- The operator (1+λ)Δ−∂ₜ used in Section 4. -/
def evolution {d : ℕ} (lam : ℝ) (u : ℝ → Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  (1 + lam) * laplacian (u t) x - deriv (fun s => u s x) t

/-- F^(q−1)Q with the zero and infinite conventions at F = 0. -/
def weightedEnergy (q v w : ℝ) : ℝ≥0∞ :=
  if v = 0 then (if 0 < w then ∞ else 0) else ENNReal.ofReal (v ^ (q - 1) * w)

open _root_.R245
open Set
open scoped Topology
set_option maxHeartbeats 2500000

private abbrev coords (d : ℕ) := (MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm

private lemma radial {d : ℕ} (x : Space d) : radiusSq (coords d x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold radiusSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

private lemma kernel_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (x y : Space d) :
    kernel t (x-y) = heatKernel d t (coords d x) (coords d y) := by
  have he : radiusSq (coords d y - coords d x) = ‖x-y‖ ^ 2 := by
    rw [norm_sub_rev]
    exact radial (y-x)
  rw [heatKernel_exp _ _ _ ht,he] <;> rfl

private lemma kernel_mass {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Space d) :
    Integrable (fun y => kernel t (x-y)) volume ∧ (∫ y, kernel t (x-y)) = 1 := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  simp only [kernel_eq ht]
  exact ⟨(hv.integrable_comp_emb (coords d).measurableEmbedding).mpr
    (heatKernel_integrable t (coords d x) ht),
    (hv.integral_comp' (heatKernel d t (coords d x))).trans (heatKernel_mass _ _ ht)⟩

private lemma kernel_weight {d : ℕ} {t p : ℝ} (ht : 0 < t) (hp : 1 < p)
    (f : Space d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space d) :
    Integrable (fun y => kernel t (x-y) * ‖f y‖) volume ∧
    (∫ y, kernel t (x-y) * ‖f y‖) ≤
      1 + heatPref d t * (∫ y, ‖f y‖ ^ p) := by
  obtain ⟨hi,hm⟩ := kernel_mass ht x
  have hp' : 0 < p := by linarith
  have hf' : Integrable (fun y => ‖f y‖ ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp'.le] using hf.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
  have hb (y : Space d) : ‖kernel t (x-y) * ‖f y‖‖ ≤ kernel t (x-y) + heatPref d t * ‖f y‖ ^ p := by
    have hk : 0 ≤ kernel t (x-y) := by unfold kernel; positivity
    have hpre : 0 ≤ heatPref d t := by unfold heatPref; positivity
    have hle : kernel t (x-y) ≤ heatPref d t := by
      exact mul_le_of_le_one_right hpre
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [Real.norm_of_nonneg (mul_nonneg hk (norm_nonneg _))]
    rcases le_total ‖f y‖ 1 with h|h
    · exact (mul_le_of_le_one_right hk h).trans (le_add_of_nonneg_right (by positivity))
    · have hpow : ‖f y‖ ≤ ‖f y‖ ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hp.le
      exact (mul_le_mul hle hpow (norm_nonneg _) hpre).trans (le_add_of_nonneg_left hk)
  have hI : Integrable (fun y => kernel t (x-y) + heatPref d t * ‖f y‖ ^ p) volume :=
    hi.add (hf'.const_mul (heatPref d t))
  have hae := Eventually.of_forall (f := ae (volume : Measure (Space d))) hb
  refine ⟨hI.mono' (hi.aestronglyMeasurable.mul hf.aestronglyMeasurable.norm) hae,?_⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hI hae).trans_eq ?_
  rw [integral_add hi (hf'.const_mul _),hm,integral_const_mul]

private def dk {d : ℕ} (t : ℝ) (x y : Space d) : Space d →L[ℝ] ℝ :=
  (-(kernel t (x-y)) / (2*t)) • innerSL ℝ (x-y)

private lemma dk_has {d : ℕ} (t : ℝ) (x y : Space d) :
    HasFDerivAt (fun u => kernel t (u-y)) (dk t x y) x := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.const_mul
    (-1 / (4*t))).exp.const_mul ((4*Real.pi*t) ^ (-(d : ℝ)/2)))
  have he (u : Space d) : (-1 : ℝ)/(4*t)*‖u-y‖^2 = -(‖u-y‖^2)/(4*t) := by ring
  simp only [id_eq,he] at h
  apply h.congr_fderiv
  ext v
  simp only [dk,kernel,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_id]
  ring

private def dkBound (d : ℕ) (t : ℝ) : ℝ :=
  heatPref d t / (2*t) * (1+8*t) * Real.exp (1/(8*t)) / heatPref d (4*t)

private lemma dkBound_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ dkBound d t := by
  unfold dkBound heatPref
  positivity

private lemma dk_bound {d : ℕ} {t : ℝ} (ht : 0 < t) (x z y : Space d) (hz : dist z x < 1) :
    ‖dk t z y‖ ≤ dkBound d t * kernel (4*t) (x-y) := by
  let r := ‖z-y‖
  have hr : 0 ≤ r := norm_nonneg _
  have ha : ‖x-y‖ ≤ 1+r := by
    rw [dist_comm,dist_eq_norm] at hz
    have hab := dist_triangle x z y
    simp only [dist_eq_norm] at hab
    exact hab.trans (add_le_add hz.le le_rfl)
  have hs : ‖x-y‖ ^ 2 ≤ 2 + 2*r^2 := by nlinarith [norm_nonneg (x-y), sq_nonneg (r-1)]
  have hm : -(r^2)/(8*t) ≤ 1/(8*t) + -(‖x-y‖^2)/(4*(4*t)) := by
    field_simp
    nlinarith
  have hpre : 0 < heatPref d t := by unfold heatPref; positivity
  have hwide : 0 < heatPref d (4*t) := by unfold heatPref; positivity
  have hw := scalar_weighted_abs (2*t) r (by positivity)
  rw [abs_of_nonneg hr, show 4*(2*t) = 8*t by ring] at hw
  have hk : 0 ≤ kernel t (z-y) := by unfold kernel; positivity
  rw [dk,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_nonneg hk,abs_of_pos (by positivity : 0 < 2*t)]
  change heatPref d t * Real.exp (-(r^2)/(4*t)) / (2*t) * r ≤ _
  rw [show -(r^2)/(4*t) = -(r^2)/(8*t) + -(r^2)/(8*t) by ring,Real.exp_add]
  calc
    _ = heatPref d t / (2*t) * (r*Real.exp (-(r^2)/(8*t))) * Real.exp (-(r^2)/(8*t)) := by ring
    _ ≤ heatPref d t / (2*t) * (1+8*t) *
        Real.exp (1/(8*t) + -(‖x-y‖^2)/(4*(4*t))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) (Real.exp_le_exp.mpr hm)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [Real.exp_add, dkBound]
      change _ = _ / heatPref d (4*t) * (heatPref d (4*t) * Real.exp (-(‖x-y‖^2)/(4*(4*t))))
      field_simp [hwide.ne'] <;> ring_nf <;>
        rw [show t * 4 = 4 * t by ring, mul_inv_cancel₀ hwide.ne']

private def kernelDiff {d : ℕ} (t : ℝ) (f : Space d → ℂ) (x y : Space d) :
    Space d →L[ℝ] ℂ := (dk t x y).smulRight (f y)

private lemma gradient_integral {d : ℕ} {p t : ℝ} (hp : 1 < p) (ht : 0 < t)
    {f : Space d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space d) :
    Integrable (kernelDiff t f x) volume ∧
    fderiv ℝ (heat f t) x = ∫ y, kernelDiff t f x y ∧
    ‖fderiv ℝ (heat f t) x‖ ≤ dkBound d t *
      (1 + heatPref d (4*t) * (∫ y, ‖f y‖ ^ p)) := by
  let H := fun z y => kernel t (z-y) • f y
  let bound := fun y => dkBound d t * (kernel (4*t) (x-y) * ‖f y‖)
  have hB := dkBound_nonneg d ht
  have hk := kernel_weight (by positivity : 0 < 4*t) hp f hf x
  have hi : Integrable bound volume := hk.1.const_mul _
  have hdom (y z : Space d) (hz : z ∈ Metric.ball x 1) : ‖kernelDiff t f z y‖ ≤ bound y := by
    rw [kernelDiff,ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul_of_nonneg_right (dk_bound ht x z y hz) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  have hc : Continuous (dk t x) := by unfold dk kernel; fun_prop
  have hsm : AEStronglyMeasurable (kernelDiff t f x) volume := by
    have hcont : Continuous (fun z : (Space d →L[ℝ] ℝ) × ℂ => z.1.smulRight z.2) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Space d) (F := ℂ)).continuous
    exact hcont.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  have hmeas (z : Space d) : AEStronglyMeasurable (H z) volume :=
    (kernel_mass ht z).1.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hI : Integrable (H x) volume := by
    apply (kernel_weight ht hp f hf x).1.mono' (hmeas x)
    filter_upwards with y
    have hnn : 0 ≤ kernel t (x-y) := by unfold kernel; positivity
    exact le_of_eq (by simp only [H,norm_smul,Real.norm_of_nonneg hnn])
  have hx := Metric.mem_ball_self (x := x) (by norm_num : (0 : ℝ) < 1)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := kernelDiff t f)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)) (Eventually.of_forall hmeas) hI hsm
    (Eventually.of_forall hdom) hi
    (Eventually.of_forall fun y z _ => (dk_has t z y).smul_const (f y))
  have he : heat f t = fun z => ∫ y, H z y := by funext z; simp only [heat,if_neg ht.ne',H]
  refine ⟨hi.mono' hsm (Eventually.of_forall fun y => hdom y x hx),by rw [he]; exact hd.fderiv,?_⟩
  rw [he,hd.fderiv]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => hdom y x hx)).trans ?_
  unfold bound
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk.2 hB

private lemma gradient_eq {d : ℕ} {p t : ℝ} (hp : 1 < p) (ht : 0 < t)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space d) :
    energy (f ∘ coords d) t x = heatGradSq t f (coords d x) := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  obtain ⟨hi,he,_⟩ := gradient_integral hp ht (hf.comp_measurePreserving hv) x
  apply Finset.sum_congr rfl
  intro i _
  rw [he,ContinuousLinearMap.integral_apply hi,heatGrad,← hv.integral_comp']
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  simp only [kernelDiff,dk,ContinuousLinearMap.smulRight_apply,smul_apply,
    innerSL_apply_apply,EuclideanSpace.inner_single_right,star_trivial,one_mul,
    smul_eq_mul,Function.comp_apply,Complex.real_smul,kernel_eq ht]
  change (((-(heatKernel d t (coords d x) (coords d y)) / (2*t) *
    (x i - y i) : ℝ) : ℂ) * f (coords d y)) = _
  congr 2
  change -(heatKernel d t (coords d x) (coords d y)) / (2*t) * (x i - y i) =
    (y i - x i) / (2*t) * heatKernel d t (coords d x) (coords d y)
  ring

private lemma real_heat_eq {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (g : HeatSpace d → ℝ)
    (x : Space d) : heatReal (g ∘ coords d) t x = heatR t g (coords d x) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [heatReal,heatR]
  rw [heatReal,heatR,if_neg h.ne',if_neg h.ne',
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp']
  simp only [kernel_eq h,Function.comp_apply,coords]

private lemma Q_real_eq {d : ℕ} {p t lam : ℝ} (hp : 1 < p) (ht : 0 < t) (hl : 0 ≤ lam)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space d) :
    Q lam (f ∘ coords d) t x = heatQReal lam t f (coords d x) := by
  have he : energy (f ∘ coords d) t = heatGradSq t f ∘ coords d :=
    funext (gradient_eq hp ht hf)
  rw [Q,he]
  exact real_heat_eq (mul_nonneg hl ht.le) _ _

private lemma Q_eq {d : ℕ} {p t lam : ℝ} (hp : 1 < p) (ht : 0 < t) (hl : 0 ≤ lam)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space d) :
    ENNReal.ofReal (Q lam (f ∘ coords d) t x) = actualQ lam t f (coords d x) := by
  rw [Q_real_eq hp ht hl hf]
  let B := dkBound d t * (1 + heatPref d (4*t) * ∫ y : Space d, ‖(f ∘ coords d) y‖ ^ p)
  have hb (z : HeatSpace d) : |heatGradSq t f z| ≤ (d : ℝ) * B ^ 2 := by
    obtain ⟨y,rfl⟩ := (coords d).surjective z
    rw [abs_of_nonneg (heatGradSq_nonneg _ _ _), ← gradient_eq hp ht hf]
    have hu := (gradient_integral hp ht (hf.comp_measurePreserving
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))) y).2.2
    unfold energy
    refine le_trans (Finset.sum_le_sum (g := fun _ => B ^ 2) ?_) (by simp [nsmul_eq_mul])
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using hu
  have hm := hf.aestronglyMeasurable.aemeasurable
  have hmeas : Measurable (heatGradSq t f) := by
    have he : heatGradSq t f = heatGradSq t (hm.mk f) := by
      funext y
      unfold heatGradSq
      simp_rw [heatGrad_ae_congr t _ hm.ae_eq_mk y]
    rw [he]
    exact heatGradSq_measurable t hm.measurable_mk
  exact heatR_to_heatPos _ (mul_nonneg hl ht.le) hmeas (heatGradSq_nonneg t f)
    ((d : ℝ) * B ^ 2) (by positivity) hb _

private lemma square_eq {d : ℕ} {p lam : ℝ} (hp : 1 < p) (hl : 0 ≤ lam)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    square lam (f ∘ coords d) = actualSquare lam f ∘ coords d := by
  funext x
  unfold square
  exact congrArg (fun z : ℝ≥0∞ => z ^ ((1 : ℝ)/2))
    (setLIntegral_congr_fun measurableSet_Ioi (fun t ht => Q_eq hp ht hl hf x))

private lemma sq_meas {d : ℕ} {p : ℝ} (lam : ℝ) {f : HeatSpace d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) : Measurable (actualSquare lam f) := by
  have hm := hf.aestronglyMeasurable.aemeasurable
  rw [show actualSquare lam f = actualSquare lam (hm.mk f) from
    funext (actualSquare_ae_congr lam hm.ae_eq_mk)]
  exact actualSquare_measurable lam hm.measurable_mk

private lemma output_eq {d : ℕ} {p lam : ℝ} (hp : 1 < p) (hl : 0 ≤ lam)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (square lam (f ∘ coords d)) (ENNReal.ofReal p) volume =
      eLpNorm (actualSquare lam f) (ENNReal.ofReal p) volume := by
  rw [square_eq hp hl hf]
  exact eLpNorm_comp_measurePreserving (sq_meas lam hf).aestronglyMeasurable
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))

private lemma energy_iff {d : ℕ} {p : ℝ} (hp : 1 < p) (lam : ℝ)
    {f : HeatSpace d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (B : ℝ≥0∞) :
    squareOutputEnergy p lam f ≤ B ^ p * complexInputEnergy p f ↔
    eLpNorm (actualSquare lam f) (ENNReal.ofReal p) volume ≤ B * eLpNorm f (ENNReal.ofReal p) volume := by
  have h : 0 < p := by linarith
  have he := (ENNReal.ofReal_pos.mpr h).ne'
  have hm := (sq_meas lam hf).aestronglyMeasurable (μ := volume)
  rw [← (ENNReal.strictMono_rpow_of_pos h).le_iff_le
      (a := eLpNorm (actualSquare lam f) (ENNReal.ofReal p) volume)
      (b := B * eLpNorm f (ENNReal.ofReal p) volume),
    ENNReal.mul_rpow_of_nonneg _ _ h.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal he ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal he ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal h.le,one_div, ENNReal.rpow_inv_rpow h.ne', ENNReal.rpow_inv_rpow h.ne']
  simp only [squareOutputEnergy,complexInputEnergy,eNorm_eq_self]

private lemma bound_for_input {d : ℕ} {p lam : ℝ} (hp : 1 < p) (hl : 0 ≤ lam)
    {B : ℝ≥0∞} (hb : heatAdmissible d p lam B) (f : Space d → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (square lam f) (ENNReal.ofReal p) volume ≤ B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g := f ∘ (coords d).symm
  have hg : MemLp g (ENNReal.ofReal p) volume := hf.comp_measurePreserving hv.symm
  have he : g ∘ coords d = f := by funext x; simp [g]
  have hi : eLpNorm (g ∘ coords d) (ENNReal.ofReal p) volume = eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hv
  rw [← he, output_eq hp hl hg, hi]
  exact (energy_iff hp lam hg B).mp (hb g hg)

private lemma norm_eq (d : ℕ) {p lam : ℝ} (hp : 1 < p) (hl : 0 ≤ lam) :
    operatorNorm p d lam = actualOpNorm d p lam := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  apply le_antisymm
  · apply le_sInf
    intro B hB
    refine iSup_le fun g => iSup_le fun hg => iSup_le fun hpos => ?_
    rw [ratio,ENNReal.div_le_iff hpos.ne' hg.eLpNorm_lt_top.ne]
    exact bound_for_input hp hl hB g hg
  · apply sInf_le
    intro f hf
    apply (energy_iff hp lam hf _).mpr
    by_cases h0 : eLpNorm f (ENNReal.ofReal p) volume = 0
    · have hz := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne').mp h0
      rw [show actualSquare lam f = actualSquare lam 0 from funext (actualSquare_ae_congr lam hz)]
      have hem : actualSquare lam (0 : HeatSpace d → ℂ) = 0 := by
        funext x
        simp [actualSquare,actualQ,heatPos,heatGradSq,heatGrad,ENNReal.zero_rpow_of_pos]
      rw [hem,eLpNorm_zero]
      exact bot_le
    have hin : eLpNorm (f ∘ coords d) (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hv
    rw [← ENNReal.div_le_iff h0 hf.eLpNorm_lt_top.ne]
    unfold operatorNorm
    refine le_iSup_of_le (f ∘ coords d) (le_iSup_of_le (hf.comp_measurePreserving hv)
      (le_iSup_of_le (show 0 < eLpNorm (f ∘ coords d) (ENNReal.ofReal p) volume by
        rw [hin];exact pos_iff_ne_zero.mpr h0) ?_))
    rw [ratio,output_eq hp hl hf,hin]

private lemma gauss_eq (d : ℕ) : gaussian d = gaussInput d ∘ coords d := by
  funext x
  rw [Function.comp_apply,gaussInput,radial] <;> rfl

private lemma gauss_pos (p : ℝ) (hp : 1 < p) (d : ℕ) :
    0 < eLpNorm (gaussInput d) (ENNReal.ofReal p) volume := by
  have h : 0 < p := by linarith
  have hg := gaussInput_memLp d h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal h.le]
  change 0 < complexInputEnergy p (gaussInput d) ^ (1/p)
  rw [gaussInput_energy d h]
  exact ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (gaussWeightMass_pos h d))
    (by positivity)

private lemma gauss_bound (p : ℝ) (hp : 1 < p) (lam : ℝ) (hl : 0 ≤ lam) (d : ℕ) :
    squareOutputEnergy p lam (gaussInput d) ≤ ratio p lam (gaussian d) ^ p *
      complexInputEnergy p (gaussInput d) := by
  have hf := gaussInput_memLp d (by linarith : 0 < p)
  apply (energy_iff hp lam hf _).mpr
  have he : eLpNorm (gaussInput d ∘ coords d) (ENNReal.ofReal p) volume =
      eLpNorm (gaussInput d) (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  rw [ratio,gauss_eq,output_eq hp hl hf,he,← ENNReal.div_le_iff (gauss_pos p hp d).ne'
    hf.eLpNorm_lt_top.ne]

private lemma shell_ratio {d:ℕ} (hd:0<d) {p lam L:ℝ} (hp:0<p) (hL0:0≤L)
    (hpoint:∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p)
    {C:ℝ≥0∞} (hC:squareOutputEnergy p lam (gaussInput d) ≤ C^p * complexInputEnergy p (gaussInput d)) (hfin:C≠⊤) :
    (7/8:ℝ)*L^(p/2)≤C.toReal^p := by
  have htest := hC
  unfold squareOutputEnergy at htest
  rw [gaussInput_energy d hp] at htest
  let S:=gaussianShell d p
  have hmeas:=gaussianShell_measurable d p
  have hh : ENNReal.ofReal (L^(p/2))*gaussEnergyMeasure d p S≤
      ∫⁻ x:HeatSpace d,(actualSquare lam (gaussInput d) x)^p := by
    rw [gaussEnergyMeasure,withDensity_apply _ hmeas,← lintegral_const_mul _ ((gaussWeight_measurable p).ennreal_ofReal),
      ← lintegral_indicator hmeas]
    apply lintegral_mono
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]; exact hpoint x hx
    · rw [indicator_of_notMem hx]; exact bot_le
  have hs := mul_le_mul_right (gaussEnergyMeasure_shell d hd hp) (ENNReal.ofReal (L^(p/2)))
  have hfull := hs.trans (hh.trans htest)
  have htop : C^p*ENNReal.ofReal (gaussWeightMass p d)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hfin) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono htop hfull
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hL0 _),
    ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity),
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (gaussWeightMass_pos hp d).le] at hr
  apply le_of_mul_le_mul_right (a:=gaussWeightMass p d) _ (gaussWeightMass_pos hp d)
  simpa [mul_assoc,mul_comm,mul_left_comm] using hr

private lemma critical_ratio {p:ℝ} (hp1:1<p) (hp2:p<2) :
    ∃ c:ℝ,0<c∧∀ d:ℕ,64≤d→
      ENNReal.ofReal (c*(d:ℝ)^(1/4:ℝ))≤ratio p (lambdaStar p) (gaussian d) := by
  let lam:=lambdaStar p
  let c:=cParam lam
  let Cp:=c*(4/p)+c^2*(2/p)
  let ci:=Real.exp (-Cp)/(2*p*(1+c)^2)
  let co:=(7/8:ℝ)^(1/p)*Real.sqrt ci
  have hp:0<p:=by linarith
  have hla:=lambdaStar_pos hp1 hp2
  have hc:0<c:=cParam_pos hla.le
  have hci:0<ci:=by dsimp [ci]; positivity
  have hco:0<co:=by dsimp [co]; positivity
  refine ⟨co,hco,?_⟩
  intro d hd
  have hdR : (64:ℝ)≤d := by exact_mod_cast hd
  have hdpos : 0<d:=by omega
  have hdp : (0:ℝ)<d:=by exact_mod_cast hdpos
  let L:=ci*Real.sqrt d
  have hL:0≤L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla (a:=0) (b:=(d:ℝ)^(-(1/2:ℝ))) (by norm_num)
      (by positivity) hL
    exact critical_integral_lower hp1 hp2 hdR hx
  let C := ratio p lam (gaussian d)
  have hC := gauss_bound p hp1 lam hla.le d
  change _ ≤ C
  by_cases hfin:C=⊤
  · rw [hfin]; exact le_top
  · have h := shell_ratio hdpos hp hL hpoint hC hfin
    have hreal := critical_ratio_lower hp hdp hci ENNReal.toReal_nonneg h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal

private lemma supercritical_ratio {p lam:ℝ} (hp1:1<p) (hp2:p<2) (hlam:lambdaStar p<lam) :
    ∃ c c':ℝ,0<c∧0<c'∧∃ D:ℕ,∀ d≥D,
      ENNReal.ofReal (c*Real.exp (c'*(d:ℝ)))≤ratio p lam (gaussian d) := by
  have hp:0<p:=by linarith
  have hla : 0<lam := (lambdaStar_pos hp1 hp2).trans hlam
  obtain ⟨t0,t1,α,D0,ht0,ht01,hα,hD0,hi⟩ := supercritical_integral_lower hp1 hp2 hlam
  let K:=(t1-t0)/(2*p*(1+cParam lam*t1)^2)
  have hcparam:=cParam_pos hla.le
  have hK:0<K:=by
    have ht1:=ht0.trans ht01
    dsimp [K]
    apply div_pos (sub_pos.mpr ht01)
    positivity
  let c:=(7/8:ℝ)^(1/p)*Real.sqrt K
  let c':=α/4
  refine ⟨c,c',by dsimp [c]; positivity,by dsimp [c']; positivity, Nat.ceil D0,?_⟩
  intro d hd
  have hD : D0≤(d:ℝ):=(Nat.le_ceil D0).trans (by exact_mod_cast hd)
  have hdpos : 0<d:=by have : (64:ℝ)≤d:=hD0.trans hD; exact_mod_cast (show (0:ℝ)<d by linarith)
  have hd1 : (1:ℝ)≤d:=by exact_mod_cast hdpos
  let L:=K*Real.exp ((α/2)*(d:ℝ))
  have hL:0≤L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla ht0.le ht01.le hL
    apply le_trans _ (hi d (radiusSq x) hD hx)
    have hh : (t1-t0)*(d:ℝ)/(2*p*(1+cParam lam*t1)^2)=K*d:=by dsimp [K]; ring
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa [L] using le_mul_of_one_le_right hK.le hd1
  let C := ratio p lam (gaussian d)
  have hC := gauss_bound p hp1 lam hla.le d
  change _ ≤ C
  by_cases hf:C=⊤
  · rw [hf]; exact le_top
  · have h := shell_ratio hdpos hp hL hpoint hC hf
    have hh := Real.rpow_le_rpow (by positivity : 0≤(7/8:ℝ)*L^(p/2)) h (by positivity : 0≤1/p)
    have he : ((7/8:ℝ)*L^(p/2))^(1/p)=c*Real.exp (c'*(d:ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL _),← Real.rpow_mul hL,
        show p/2*(1/p)=(1/2:ℝ) by field_simp [ne_of_gt hp] <;> ring]
      dsimp [L,c,c']
      rw [Real.mul_rpow hK.le (Real.exp_pos _).le,← Real.exp_mul]
      rw [← Real.sqrt_eq_rpow]
      rw [show α/2*(d:ℝ)*(1/2)=α/4*(d:ℝ) by ring]
      ring
    rw [he,← Real.rpow_mul ENNReal.toReal_nonneg,mul_one_div_cancel (ne_of_gt hp),Real.rpow_one] at hh
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hh


private lemma F_eq {d : ℕ} {t lam : ℝ} (ht : 0 < t) (hl : 0 ≤ lam)
    (f : HeatSpace d → ℂ) (x : Space d) :
    F lam (f ∘ coords d) t x = heatF lam t f (coords d x) := by
  have he : (fun y => ‖heat (f ∘ coords d) t y‖ ^ 2) = heatG t f ∘ coords d := by
    funext y
    rw [Function.comp_apply,heatG,heat,heatP,if_neg ht.ne',if_neg ht.ne',
      ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp']
    simp only [Complex.real_smul,kernel_eq ht,Function.comp_apply,coords]
  rw [F,he]
  exact real_heat_eq (mul_nonneg hl ht.le) _ _

private lemma schwartz_pull {d : ℕ} (f : SchwartzMap (Space d) ℂ) :
    ∃ g : HeatSpace d → ℂ, (fun x => f x) = g ∘ coords d ∧ Continuous g ∧
      Integrable g volume ∧ ∃ M : ℝ, ∀ y, ‖g y‖ ≤ M := by
  let g : HeatSpace d → ℂ := fun y => f ((coords d).symm y)
  have e : (fun x => f x) = g ∘ coords d := by funext x; simp [g]
  refine ⟨g,e,f.continuous.comp (PiLp.continuous_toLp 2 _),?_,
    SchwartzMap.seminorm ℝ 0 0 f,fun y => SchwartzMap.norm_le_seminorm ℝ f _⟩
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    (coords d).measurableEmbedding).mp
  rw [← e]
  exact f.integrable

private lemma weighted_eq {q v w : ℝ} (hq : q < 1) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    weightedEnergy q v w = ENNReal.ofReal v ^ (q-1) * ENNReal.ofReal w := by
  rcases hv.eq_or_lt with h|h
  · subst v
    rw [weightedEnergy,if_pos rfl,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (by linarith : q-1 < 0)]
    rcases hw.eq_or_lt with hh|hh
    · subst w
      simp
    · rw [if_pos hh,ENNReal.top_mul (ENNReal.ofReal_pos.mpr hh).ne']
  · rw [weightedEnergy,if_neg h.ne',ENNReal.ofReal_mul (Real.rpow_nonneg h.le _),
      ENNReal.ofReal_rpow_of_pos h]

/-- The exact operator norm portion of Theorem 2.1 at p = 2. -/
private lemma exact_two_norm (d : ℕ) (hd : 0 < d) (lam : ℝ) (hl : 0 ≤ lam) :
    operatorNorm 2 d lam = ENNReal.ofReal (1 / Real.sqrt 2) := by
  rw [norm_eq d (by norm_num : (1 : ℝ) < 2) hl]
  exact actual_p2_norm hd lam hl

/-- Differentiation of a positive-time Gaussian average of bounded data. -/
private lemma real_smoothing {d : ℕ} {s : ℝ} (hs : 0 < s) {g : HeatSpace d → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, |g y| ≤ M) :
    Differentiable ℝ (heatR s g ∘ coords d) := by
  let H (z y : Space d) := kernel s (z-y) * g (coords d y)
  let D (z y : Space d) := g (coords d y) • dk s z y
  have he : heatR s g ∘ coords d = fun z => ∫ y, H z y := by
    funext z
    rw [Function.comp_apply, ← real_heat_eq hs.le, heatReal, if_neg hs.ne']
    rfl
  rw [he]
  intro x
  have hm := (hg.comp (coords d).measurable).aestronglyMeasurable (μ := volume)
  have hmeas (z : Space d) : AEStronglyMeasurable (H z) volume :=
    (kernel_mass hs z).1.aestronglyMeasurable.mul hm
  have hi : Integrable (H x) volume := by
    apply ((kernel_mass hs x).1.norm.mul_const M).mono' (hmeas x)
    filter_upwards with y
    simp only [H, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hc : Continuous (dk s x) := by unfold dk kernel; fun_prop
  have hdm : AEStronglyMeasurable (D x) volume := hm.smul hc.aestronglyMeasurable
  let B (y : Space d) := M * (dkBound d s * kernel (4*s) (x-y))
  have hB : Integrable B volume :=
    ((kernel_mass (by positivity : 0 < 4*s) x).1.const_mul _).const_mul _
  have hdom (y z : Space d) (hz : z ∈ Metric.ball x 1) : ‖D z y‖ ≤ B y := by
    simp only [D, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hb _) (dk_bound hs x z y hz) (norm_nonneg _) hM
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := D)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)) (Eventually.of_forall hmeas) hi hdm
    (Eventually.of_forall hdom) hB
    (Eventually.of_forall fun y z _ => (dk_has s z y).mul_const (g (coords d y)))).differentiableAt

/-- Differentiability of F and each of its actual first partial derivatives. -/
private lemma F_smooth {d : ℕ} (f : SchwartzMap (Space d) ℂ)
    {g : HeatSpace d → ℂ} (he : (fun x => f x) = g ∘ coords d) (hi : Integrable g)
    (hg : Measurable g) {t lam : ℝ} (ht : 0 < t) (hl : 0 ≤ lam) :
    Differentiable ℝ (heatF lam t g ∘ coords d) ∧
    ∀ i, Differentiable ℝ (heatF1 lam t g i ∘ coords d) := by
  rcases hl.eq_or_lt with hz|hl'
  · subst lam
    simpa only [heatF, heatF1, heatR, zero_mul, if_true, Function.comp_def] using
      Spatial.data_differentiable f he ht
  obtain ⟨M,hM,hb⟩ := heatG_bounded_all ht (le_rfl : t ≤ t) hi
  refine ⟨real_smoothing (mul_pos hl' ht) (heatG_measurable t hg) hM.le
    (fun y => (hb t ⟨le_rfl,le_rfl⟩ y).1), fun i => ?_⟩
  exact real_smoothing (mul_pos hl' ht) (heatG1_measurable t i hg) hM.le
    (fun y => ((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).1)

/-- Compute the two spatial quantities from actual first and second line derivatives. -/
private lemma spatial_terms {d : ℕ} {g : HeatSpace d → ℝ}
    {g₁ g₂ : Fin d → HeatSpace d → ℝ}
    (hd : Differentiable ℝ (g ∘ coords d) ∧ ∀ i, Differentiable ℝ (g₁ i ∘ coords d))
    (h₁ : ∀ y i, HasDerivAt (fun s => g (coordLine y i s)) (g₁ i y) 0)
    (h₂ : ∀ y i, HasDerivAt (fun s => g₁ i (coordLine y i s)) (g₂ i y) 0) (x : Space d) :
    gradSq (g ∘ coords d) x = ∑ i, g₁ i (coords d x) ^ 2 ∧
    laplacian (g ∘ coords d) x = ∑ i, g₂ i (coords d x) := by
  have h (y : Space d) (i : Fin d) := Spatial.line hd.1 y i (h₁ (coords d y) i)
  constructor
  · exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2) (h x i)
  · apply Finset.sum_congr rfl
    intro i _
    have e : (fun y => fderiv ℝ (g ∘ coords d) y (EuclideanSpace.single i 1)) =
        g₁ i ∘ coords d := funext fun y => h y i
    rw [e]
    exact Spatial.line (hd.2 i) x i (h₂ (coords d x) i)

/-- The same coordinate calculation for the regularized power of F. -/
private lemma U_laplacian {d : ℕ} {g : HeatSpace d → ℂ} (hi : Integrable g)
    (hg : Measurable g) {t lam ε : ℝ} (ht : 0 < t) (hl : 0 ≤ lam) (he : 0 < ε)
    (q : ℝ) (hd : Differentiable ℝ (heatF lam t g ∘ coords d) ∧
      ∀ i, Differentiable ℝ (heatF1 lam t g i ∘ coords d)) (x : Space d) :
    laplacian (heatU q ε lam t g ∘ coords d) x =
      ∑ i, heatU2 q ε lam t g i (coords d x) := by
  have hpow (r : ℝ) : Differentiable ℝ (fun y : Space d =>
      (heatF lam t g (coords d y) + ε) ^ r) :=
    (hd.1.add_const ε).rpow_const fun _ =>
      Or.inl (add_pos_of_nonneg_of_pos (heatF_nonneg _ _ _ _) he).ne'
  have hu : Differentiable ℝ (heatU q ε lam t g ∘ coords d) ∧
      ∀ i, Differentiable ℝ (heatU1 q ε lam t g i ∘ coords d) :=
    ⟨(hpow q).sub_const _, fun i => ((hpow (q-1)).const_mul q).mul (hd.2 i)⟩
  exact (spatial_terms hu (heatU1_deriv q ε lam t he hl ht hi hg)
    (heatU2_deriv q ε lam t he hl ht hi hg) x).2

/-- Transfer L² membership of a Schwartz function to the product coordinates. -/
private lemma schwartz_two {d : ℕ} (f : SchwartzMap (Space d) ℂ)
    {g : HeatSpace d → ℂ} (he : (fun x => f x) = g ∘ coords d) :
    MemLp g (ENNReal.ofReal 2) volume := by
  have hgf : g = (fun x => f x) ∘ (coords d).symm := by rw [he]; funext y; simp
  rw [hgf]
  exact (f.memLp (ENNReal.ofReal 2) (by norm_num) volume).comp_measurePreserving
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm

/-- Theorem 2.1, criterion (2) for each nonnegative aperture below p = 2. -/
theorem theorem_2_1_threshold (p lam : ℝ) (hp : 1 < p) (hp₂ : p < 2) (hl : 0 ≤ lam) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d lam) < ∞ ↔ lam < threshold p := by
  rw [show lam < threshold p ↔ actualUniform p lam from
    (theorem_2_1_dimension_free_iff p lam hp hp₂ hl).symm]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    intro d hd
    rw [← norm_eq d hp hl]
    exact le_iSup_of_le d (le_iSup_of_le hd le_rfl)
  · rintro ⟨C,hC,h⟩
    refine lt_of_le_of_lt (iSup_le fun d => iSup_le fun hd => ?_) hC
    rw [norm_eq d hp hl]
    exact h d hd

/-- Theorem 2.1, explicit subcritical estimate for every admissible p₀ and every Lᵖ input. -/
theorem theorem_2_1_explicit (p lam p₀ : ℝ) (hp : 1 < p) (hp₂ : p < 2)
    (hl : 0 ≤ lam) (hsub : lam < threshold p)
    (h₀ : 1 + lam / (1 + lam) < p₀) (h₁ : p₀ < p)
    (d : ℕ) (hd : 0 < d) (f : Space d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    let r := p / p₀
    let q := p / 2
    eLpNorm (square lam f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((r / (r - 1)) ^ ((1 - q) / p₀) * eta p lam ^ (-(1 : ℝ) / 2)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have h := bound_for_input hp hl (actual_subcritical p p₀ lam hp hp₂ hl h₀ h₁) f hf
  simpa only [subcriticalConstant,neg_div,_root_.R245.eta,eta] using h

/-- The Gaussian test is in Lᵖ with positive norm and its ratio bounds the operator norm below. -/
theorem gaussian_test (p lam : ℝ) (hp : 1 < p) (hl : 0 ≤ lam) (d : ℕ) (hd : 0 < d) :
    MemLp (gaussian d) (ENNReal.ofReal p) volume ∧
    0 < eLpNorm (gaussian d) (ENNReal.ofReal p) volume ∧
    ratio p lam (gaussian d) ≤ operatorNorm p d lam := by
  have hf := gaussInput_memLp d (by linarith : 0 < p)
  have hg : MemLp (gaussian d) (ENNReal.ofReal p) volume := by
    rw [gauss_eq]
    exact hf.comp_measurePreserving (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have hn : 0 < eLpNorm (gaussian d) (ENNReal.ofReal p) volume := by
    rw [gauss_eq]
    exact (gauss_pos p hp d).trans_eq
      (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))).symm
  refine ⟨hg,hn,?_⟩
  unfold operatorNorm
  exact le_iSup_of_le (gaussian d) (le_iSup_of_le hg (le_iSup_of_le hn le_rfl))

/-- Theorem 2.1, critical d^(1/4) lower bound witnessed by the specified Gaussian. -/
theorem theorem_2_1_critical (p : ℝ) (hp : 1 < p) (hp₂ : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * (d : ℝ) ^ ((1 : ℝ) / 4)) ≤ ratio p (threshold p) (gaussian d) ∧
      ratio p (threshold p) (gaussian d) ≤ operatorNorm p d (threshold p) := by
  obtain ⟨c,hc,h⟩ := critical_ratio hp hp₂
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with d hd
  exact ⟨h d hd,(gaussian_test p (threshold p) hp (lambdaStar_pos hp hp₂).le d (by omega)).2.2⟩

/-- Theorem 2.1, supercritical Gaussian lower bound with two positive constants depending
on p and λ only, for all sufficiently large dimensions. -/
theorem theorem_2_1_supercritical (p lam : ℝ) (hp : 1 < p) (hp₂ : p < 2)
    (hl : threshold p < lam) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * Real.exp (c' * d)) ≤ ratio p lam (gaussian d) ∧
      ratio p lam (gaussian d) ≤ operatorNorm p d lam := by
  obtain ⟨c,c',hc,hc',N,h⟩ := supercritical_ratio hp hp₂ hl
  refine ⟨c,c',hc,hc',?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0 : ℕ)] with d hd hd'
  exact ⟨h d hd,(gaussian_test p lam hp ((lambdaStar_pos hp hp₂).trans hl).le d hd').2.2⟩

/-- Theorem 2.1, a single bound for all dimensions and all nonnegative apertures at fixed p ≥ 2. -/
theorem theorem_2_1_uniform (p : ℝ) (hp : 2 ≤ p) :
    (⨆ (d : ℕ) (_ : 0 < d) (lam : ℝ) (_ : 0 ≤ lam), operatorNorm p d lam) < ∞ := by
  obtain ⟨C,hC,h⟩ := theorem_2_1_pge2_actual p hp
  refine lt_of_le_of_lt (iSup_le fun d => iSup_le fun hd => iSup_le fun lam => iSup_le fun hl => ?_) hC
  rw [norm_eq d (by linarith : 1 < p) hl]
  exact h d lam hd hl

/-- Theorem 2.1, exact norm and the energy identity on every L² input. -/
theorem theorem_2_1_two (d : ℕ) (hd : 0 < d) (lam : ℝ) (hl : 0 ≤ lam) :
    operatorNorm 2 d lam = ENNReal.ofReal (1 / Real.sqrt 2) ∧
    ∀ f : Space d → ℂ, MemLp f 2 volume →
      eLpNorm (square lam f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 / 2 := by
  refine ⟨exact_two_norm d hd lam hl, ?_⟩
  intro f hf
  let g := f ∘ (coords d).symm
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hg : MemLp g 2 volume := hf.comp_measurePreserving hv.symm
  have hg' : MemLp g (ENNReal.ofReal 2) volume := by simpa only [ENNReal.ofReal_ofNat] using hg
  have he : g ∘ coords d = f := by funext x; simp [g]
  have hsq := output_eq (by norm_num : (1:ℝ) < 2) hl hg'
  rw [ENNReal.ofReal_ofNat] at hsq
  rw [← he, hsq, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hv]
  exact ExactTwo.exact_energy hd hl hg

/-- Equation (3), the pointwise Gaussian comparison for Schwartz data. -/
theorem gaussian_comparison (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t p₀ : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (hp : 1 < p₀) (hp₂ : p₀ ≤ 2)
    (hgap : lam / (1 + lam) ≤ p₀ - 1) (x : Space d) :
    F lam f t x ≤ heatReal (fun y => ‖f y‖ ^ p₀) ((1 + lam) * t) x ^ (2 / p₀) := by
  obtain ⟨g,he,hg,hI,M,hM⟩ := schwartz_pull f
  have hp0 : 0 < p₀ := by linarith
  have h := heatComparison_bounded p₀ lam hp hl hgap hg hI M hM t ht (coords d x)
  let u := fun y => ‖g y‖ ^ p₀
  have hu : ∀ y, 0 ≤ u y := fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb : ∀ y, |u y| ≤ M ^ p₀ := by
    intro y
    rw [abs_of_nonneg (hu y)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM y) hp0.le
  have ht' : 0 ≤ (1+lam)*t := by positivity
  have hu' := heatR_to_heatPos _ ht' (show Measurable u from hg.measurable.norm.pow_const _)
    hu (M ^ p₀) (by positivity) hb (coords d x)
  have heu : (fun y => ‖g y‖ₑ ^ p₀) = fun y => ENNReal.ofReal (u y) := by
    funext y
    rw [← ofReal_norm,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [heatFEn,heu,← hu',ENNReal.ofReal_rpow_of_nonneg
    (heatR_nonneg _ _ hu _) (by positivity : 0 ≤ 2/p₀)] at h
  have htgt := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (heatR_nonneg _ _ hu _) _)).mp h
  change F lam (fun z => f z) t x ≤
    heatReal (fun y => ‖f y‖ ^ p₀) ((1+lam)*t) x ^ (2/p₀)
  have hu'' : (fun y => ‖f y‖ ^ p₀) = u ∘ coords d := by
    funext y
    change ‖f y‖ ^ p₀ = ‖g (coords d y)‖ ^ p₀
    rw [show f y = g (coords d y) from congrFun he y]
  have hfcoe : (f : Space d → ℂ) = g ∘ coords d := he
  rw [hu'',real_heat_eq ht',hfcoe,F_eq ht hl]
  exact htgt

/-- Equation (4), the exact heat identity and the spatial gradient estimate. -/
theorem energy_identity (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (x : Space d) :
    evolution lam (F lam f) t x = 2 * Q lam f t x ∧
    gradSq (F lam f t) x ≤ 4 * F lam f t x * Q lam f t x := by
  obtain ⟨g,he,hg,hi,_⟩ := schwartz_pull f
  have hfcoe : (f : Space d → ℂ) = g ∘ coords d := he
  have hdif := F_smooth f he hi hg.measurable ht hl
  have hs := spatial_terms hdif (heatF1_actual_deriv lam t hl ht hi hg.measurable)
    (heatF2_actual_deriv lam t hl ht hi hg.measurable) x
  have hF : F lam f t = heatF lam t g ∘ coords d := by
    rw [hfcoe]
    exact funext (F_eq ht hl g)
  have hT : deriv (fun s => F lam f s x) t = heatFT lam t g (coords d x) := by
    apply HasDerivAt.deriv
    apply (heatFT_actual_deriv lam t hl ht hi hg.measurable (coords d x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs'
    rw [hfcoe, F_eq hs' hl]
  have hQ : Q lam f t x = heatQReal lam t g (coords d x) := by
    rw [hfcoe, Q_real_eq (by norm_num : (1 : ℝ) < 2) ht hl (schwartz_two f he)]
  rw [evolution, hT, hF, hQ, hs.1, hs.2, Function.comp_apply]
  exact ⟨heatF_subcaloric_identity lam t hl ht hi hg.measurable _,
    heatF_grad_bound lam t hl ht hi hg.measurable _⟩

/-- Equation (5), the regularized chain rule and its lower estimate for 1 < p < 2. -/
theorem regularized_energy (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t p ε : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (hp : 1 < p) (hp₂ : p < 2)
    (he : 0 < ε) (x : Space d) :
    let q := p / 2
    let u := fun s y => (F lam f s y + ε) ^ q - ε ^ q
    let v := F lam f t x + ε
    evolution lam u t x =
      2 * q * v ^ (q - 1) * Q lam f t x +
        (1 + lam) * q * (q - 1) * v ^ (q - 2) * gradSq (F lam f t) x ∧
    eta p lam * v ^ (q - 1) * Q lam f t x ≤ evolution lam u t x := by
  intro q u v
  obtain ⟨g,hfg,hg,hi,_⟩ := schwartz_pull f
  have hfcoe : (f : Space d → ℂ) = g ∘ coords d := hfg
  have hdif := F_smooth f hfg hi hg.measurable ht hl
  have hs := spatial_terms hdif (heatF1_actual_deriv lam t hl ht hi hg.measurable)
    (heatF2_actual_deriv lam t hl ht hi hg.measurable) x
  have hF : F lam f t = heatF lam t g ∘ coords d := by
    rw [hfcoe]
    exact funext (F_eq ht hl g)
  have hQ : Q lam f t x = heatQReal lam t g (coords d x) := by
    rw [hfcoe, Q_real_eq (by norm_num : (1 : ℝ) < 2) ht hl (schwartz_two f hfg)]
  have hu (s : ℝ) (hs' : 0 < s) : u s = heatU q ε lam s g ∘ coords d := by
    funext y
    dsimp only [u, Function.comp_apply, heatU]
    rw [hfcoe, F_eq hs' hl]
  have hT : deriv (fun s => u s x) t = heatUT q ε lam t g (coords d x) := by
    apply HasDerivAt.deriv
    apply (heatUT_deriv q ε lam t he hl ht hi hg.measurable (coords d x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs'
    exact congrFun (hu s hs') x
  have hE : evolution lam u t x = (1+lam) * (∑ i, heatU2 q ε lam t g i (coords d x)) -
      heatUT q ε lam t g (coords d x) := by
    rw [evolution, hT, hu t ht, U_laplacian hi hg.measurable ht hl he q hdif]
  have hv : v = heatF lam t g (coords d x) + ε := by unfold v; rw [hF]; rfl
  rw [hE, hQ, hv, hF, hs.1]
  refine ⟨theorem_eq5_identity q ε lam t hl ht hi hg.measurable _, ?_⟩
  have h := heatU_subcaloric p ε lam t hp hp₂ he hl ht hi hg.measurable (coords d x)
  rw [heatW, ← mul_assoc] at h
  exact h

/-- Equation (6), integrated subcritical energy over space and all positive times. -/
theorem integrated_energy (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam p : ℝ) (hl : 0 ≤ lam) (hp : 1 < p) (hp₂ : p < 2) (hsub : lam < threshold p) :
    (∫⁻ x : Space d, ∫⁻ t in Set.Ioi (0 : ℝ),
      weightedEnergy (p / 2) (F lam f t x) (Q lam f t x) ∂volume) ≤
        ENNReal.ofReal (1 / eta p lam) * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume ^ p := by
  obtain ⟨g,he,hg,hI,M,hM⟩ := schwartz_pull f
  have ht := (hypercontractivity_threshold_iff hp hp₂ hl).mpr hsub
  obtain ⟨p₀,h₀,h₁⟩ := exists_between ht
  have h := theorem_eq6_actual p p₀ lam hp hp₂ hl h₀ h₁ hg hI M hM
  have hpos : 0 < p := by linarith
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hf := f.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hpos).ne' volume
  have hfg : (f : Space d → ℂ) = g ∘ coords d := he
  have hgL : MemLp g (ENNReal.ofReal p) volume := by
    have hgf : g = (fun x => f x) ∘ (coords d).symm := by rw [he]; funext y; simp
    rw [hgf]
    exact hf.comp_measurePreserving hv.symm
  have hi : (∫⁻ x : Space d, ∫⁻ t in Set.Ioi (0 : ℝ),
      weightedEnergy (p/2) (F lam f t x) (Q lam f t x)) =
        (∫⁻ y, ∫⁻ t in Ioi (0 : ℝ), heatWeightedEn (p/2) lam t g y) := by
    rw [hv.lintegral_map_equiv (fun y => ∫⁻ t in Ioi (0 : ℝ), heatWeightedEn (p/2) lam t g y)]
    apply lintegral_congr
    intro x
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht'
    have ht0 : 0 < t := ht'
    change weightedEnergy (p/2) (F lam f t x) (Q lam f t x) =
      heatWeightedEn (p/2) lam t g (coords d x)
    rw [hfg,F_eq ht0 hl,Q_real_eq hp ht0 hl hgL,
      weighted_eq (by linarith : p/2 < 1) (heatF_nonneg _ _ _ _) (heatQReal_nonneg _ _ _ _),
      heatWeightedEn,heatFEn,heatQReal_eq_actualQ lam t hl ht0 hI hg.measurable]
  have heta : 0 < eta p lam := (eta_pos_iff hp hp₂).mpr hsub
  rw [hi,one_div,ENNReal.ofReal_inv_of_pos heta,he,
    eLpNorm_comp_measurePreserving hgL.aestronglyMeasurable hv,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top hgL.aestronglyMeasurable,ENNReal.toReal_ofReal hpos.le,
    one_div,ENNReal.rpow_inv_rpow hpos.ne']
  exact h

/-- Equation (7), the exact second Gaussian convolution for the lower-bound test. -/
theorem gaussian_formula (d : ℕ) (hd : 0 < d) (lam t : ℝ) (hl : 0 ≤ lam) (ht : 0 < t)
    (x : Space d) :
    let u := 1 + 2 * t
    let v := 1 + (2 + 4 * lam) * t
    let R := ‖x‖ ^ 2
    Q lam (gaussian d) t x / ‖gaussian d x‖ ^ 2 =
      Real.exp (-(d : ℝ) / 2 * (Real.log u + Real.log v) + R * (1 - 1 / v)) *
        (R / v ^ 2 + 2 * d * lam * t / (u * v)) := by
  have hG := gaussInput_memLp d (by norm_num : 0 < (2 : ℝ))
  have ht' := theorem_eq7_actual 2 lam t (coords d x) ht hl
  rw [← Q_eq (by norm_num : (1 : ℝ) < 2) ht hl hG,← gauss_eq,radial] at ht'
  have hq : 0 ≤ Q lam (gaussian d) t x := by
    rw [gauss_eq,Q_real_eq (by norm_num : (1 : ℝ) < 2) ht hl hG]
    exact heatQReal_nonneg _ _ _ _
  have h := congrArg ENNReal.toReal ht'
  rw [ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal (by unfold cParam; positivity)] at h
  dsimp only
  have he : ‖gaussian d x‖ ^ 2 = Real.exp (-(‖x‖ ^ 2)) := by
    rw [gaussian,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,← Real.exp_add]
    congr 1
    ring
  rw [h,he,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  simp only [exponent,cParam,neg_div]

end PTZ.R245

end

