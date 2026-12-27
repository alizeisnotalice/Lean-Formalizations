module

public import Mathlib
public import R356.ActualWeakOrdering


public import R356.ActualStrongEnergy
public import R356.ActualSphereNet
public import R356PVBound

/-! # Weak endpoint lower bounds for higher Riesz vectors
Statement targets for Hexagon 2612.07585v1. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff InnerProductSpace RealInnerProductSpace

namespace PalomarR356

set_option maxHeartbeats 2500000

/-- The physical Euclidean space, with its usual Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere with its induced Borel structure. -/
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- Surface measure divided by the total area of the sphere. -/
def ν (d : ℕ) : Measure (Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  (σ Set.univ)⁻¹ • σ

variable {d n : ℕ}

/-- A degree-k spherical harmonic represented by its homogeneous harmonic polynomial
on the whole ambient space. The values on the sphere determine this representative. -/
def Harmonic (k : ℕ) (P : Space d → ℝ) : Prop :=
  (∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧
     ∀ x : Space d, P x = MvPolynomial.eval (fun i => x i) Q) ∧
  InnerProductSpace.laplacianWithin P Set.univ = 0

/-- All list entries are real spherical harmonics of the same degree. -/
def HarmonicList (k : ℕ) (Y : Fin n → Space d → ℝ) : Prop :=
  ∀ j, Harmonic k (Y j)

/-- An orthogonal spanning family with squared norms 1/n for probability surface measure. -/
def NormalizedBasis (k : ℕ) (Y : Fin n → Space d → ℝ) : Prop :=
  0 < n ∧ HarmonicList k Y ∧
  (∀ i j, (∫ x : Sphere d, Y i x * Y j x ∂ν d) =
    if i = j then (n : ℝ)⁻¹ else 0) ∧
  ∀ P : Space d → ℝ, Harmonic k P →
    ∃ a : Fin n → ℝ, ∀ x : Sphere d, P x = ∑ j, a j * Y j x

/-- The dimension-dependent point-mass coefficient. -/
def D (d k : ℕ) : ℝ :=
  2 * Real.Gamma (((d : ℝ) + k) / 2) /
    ((d : ℝ) * Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))

/-- The real homogeneous convolution kernel away from its singularity. -/
def kernel (k : ℕ) (P : Space d → ℝ) (x : Space d) : ℝ :=
  Real.Gamma (((d : ℝ) + k) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
    (‖x‖ ^ d)⁻¹ * P (‖x‖⁻¹ • x)

/-- The higher Riesz transform with the closed ball of radius ε removed. -/
def truncation (k : ℕ) (P : Space d → ℝ) (f : Space d → ℂ) (x : Space d) (ε : ℝ) : ℂ :=
  ∫ z in {z : Space d | ε < ‖z‖}, (kernel k P z : ℂ) * f (x - z)

/-- The three conventions for taking the length of the vector transform. -/
inductive Mode
  /-- Principal values in each component. -/
  | pv
  /-- One truncation radius shared by all components. -/
  | common
  /-- Independent truncation radii in each component. -/
  | separate

/-- Euclidean length of nonnegative extended-real components. -/
def lengthE (a : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ j, a j ^ 2) ^ (1 / 2 : ℝ)

/-- Vector length for the chosen truncation convention, allowing infinite maximal values. -/
def transform (mode : Mode) (k : ℕ) (Y : Fin n → Space d → ℝ)
    (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  let R := fun j => truncation k (Y j) f x
  match mode with
  | .pv => lengthE (fun j => ‖limUnder (𝓝[>] (0 : ℝ)) (R j)‖ₑ)
  | .common => ⨆ ε : ℝ, ⨆ _ : 0 < ε, lengthE (fun j => ‖R j ε‖ₑ)
  | .separate => lengthE (fun j => ⨆ ε : ℝ, ⨆ _ : 0 < ε, ‖R j ε‖ₑ)

/-- The weak L¹ quasi-norm defined with strict superlevel sets. -/
def weak (g : Space d → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal t * volume {x | ENNReal.ofReal t < g x}

/-- The endpoint operator constant on smooth compactly supported inputs of unit L¹ norm. -/
def endpoint (mode : Mode) (k : ℕ) (Y : Fin n → Space d → ℝ) : ℝ≥0∞ :=
  ⨆ f : Space d → ℂ, ⨆ _ : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ eLpNorm f 1 volume = 1,
    weak (transform mode k Y f)

/-- The leading term in the large-dimension asymptotic for D. -/
def leadingTerm (k d : ℕ) : ℝ :=
  2 ^ (1 - (k : ℝ) / 2) * (d : ℝ) ^ ((k : ℝ) / 2 - 1) / Real.Gamma ((k : ℝ) / 2)

/-- The angular length of a finite list of harmonics. -/
def angular (Y : Fin n → Space d → ℝ) (x : Sphere d) : ℝ :=
  Real.sqrt (∑ j, (Y j x) ^ 2)

/-- The largest spherical L¹ norm among harmonics of spherical supremum norm one. -/
def scalarSup (d k : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ P : Space d → ℝ, Harmonic k P ∧
    (⨆ x : Sphere d, |P x|) = 1 ∧ z = ∫ x : Sphere d, |P x| ∂ν d}

open R248.Actual

/-- Fixed-degree asymptotics, the dimension-dependent clause of Theorem 1.1. -/
theorem endpoint_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d => D d k / leadingTerm k d) atTop (𝓝 1) :=
  R356.weakLowerBound_asymptotic k hk

/-- Common truncation is dominated by independent truncation before taking the
supremum over smooth test functions. -/
theorem common_le_separate (k : ℕ) (Y : Fin n → Space d → ℝ) :
    endpoint .common k Y ≤ endpoint .separate k Y := by
  unfold endpoint weak
  refine iSup_mono fun f => iSup_mono fun _ => iSup_mono fun t => iSup_mono fun _ => ?_
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  change ENNReal.ofReal t < transform .common k Y f x at hx
  change ENNReal.ofReal t < transform .separate k Y f x
  apply lt_of_lt_of_le hx
  simp only [transform]
  apply iSup_le
  intro ε
  apply iSup_le
  intro hε
  unfold lengthE
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have hεi : ‖truncation k (Y i) f x ε‖ₑ ≤
      ⨆ (_ : 0 < ε), ‖truncation k (Y i) f x ε‖ₑ :=
    le_iSup (fun _ : 0 < ε => ‖truncation k (Y i) f x ε‖ₑ) hε
  have he : (⨆ (_ : 0 < ε), ‖truncation k (Y i) f x ε‖ₑ) ≤
      ⨆ e : ℝ, ⨆ (_ : 0 < e), ‖truncation k (Y i) f x e‖ₑ :=
    le_iSup (fun e : ℝ => ⨆ (_ : 0 < e), ‖truncation k (Y i) f x e‖ₑ) ε
  exact pow_le_pow_left₀ (by positivity) (hεi.trans he) 2

/-- Every coordinate polynomial gives a smooth function in Euclidean coordinates. -/
private theorem smooth_eval (Q : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun x : Space d => MvPolynomial.eval (fun i => x i) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (sphere_coord_proj_contDiff i)

/-- Euler's identity recovers a homogeneous polynomial from the polynomials
representing its coordinate derivatives, starting with degree-zero constants. -/
private theorem polynomial_from_scaling {k : ℕ} {P : Space d → ℝ} (h : SphereHom k P) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧
      ∀ x : Space d, P x = MvPolynomial.eval (fun i => x i) Q := by
  induction k generalizing P with
  | zero =>
    refine ⟨MvPolynomial.C (P 0), MvPolynomial.isHomogeneous_C _ _, ?_⟩
    intro x
    rw [MvPolynomial.eval_C]
    exact sphereHom_degree_zero_const h x
  | succ k ih =>
    choose Q hQ eQ using fun i : Fin d => ih (sphereHom_partial h i)
    let a := ((k + 1 : ℕ) : ℝ)
    have ha : a ≠ 0 := by unfold a; positivity
    refine ⟨MvPolynomial.C a⁻¹ * ∑ i, Q i * MvPolynomial.X i, ?_, ?_⟩
    · apply MvPolynomial.IsHomogeneous.C_mul
      apply MvPolynomial.IsHomogeneous.sum
      exact fun i _ => (hQ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
    · intro x
      have H := sphereHom_Euler h x
      rw [← sphere_fderiv_inner, sphere_fderiv_sum] at H
      simp only [map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
      have t : (∑ i, MvPolynomial.eval (fun j => x j) (Q i) * x i) = a * P x := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) H
        rw [← eQ i x, mul_comm]
      rw [t, inv_mul_cancel_left₀ ha]

/-- The Euclidean Laplacian is the sum of derivatives of coordinate partials. -/
private theorem laplace_coordinates {P : Space d → ℝ} (h : ContDiff ℝ ⊤ P) :
    InnerProductSpace.laplacianWithin P Set.univ = sphereLaplacian P := by
  rw [InnerProductSpace.laplacianWithin_univ,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis P
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  funext x
  unfold sphereLaplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, EuclideanSpace.basisFun_apply]
  have hc : ContDiff ℝ 1 (fderiv ℝ P) := h.fderiv_right (by simp)
  have hd := hc.differentiable (by norm_num) x
  change fderiv ℝ (fderiv ℝ P) x (sphereAxis i) (sphereAxis i) =
    fderiv ℝ (fun y => fderiv ℝ P y (sphereAxis i)) x (sphereAxis i)
  rw [fderiv_clm_apply hd (differentiableAt_const (sphereAxis i))]
  simp

/-- Equivalence of the polynomial and smooth scaling definitions of a harmonic. -/
private theorem harmonic_iff {k : ℕ} {P : Space d → ℝ} :
    Harmonic k P ↔ SphereHarmonic k P := by
  constructor
  · rintro ⟨⟨Q,hQ,eQ⟩,hL⟩
    have hs : ContDiff ℝ ⊤ P := by rw [funext eQ]; exact smooth_eval Q
    rw [laplace_coordinates hs] at hL
    refine ⟨⟨hs, ?_⟩, fun x => congrFun hL x⟩
    intro r _ x
    rw [eQ, eQ x]
    exact hQ.eval_smul r (fun i => x i)
  · rintro ⟨hP,hL⟩
    refine ⟨polynomial_from_scaling hP, ?_⟩
    rw [laplace_coordinates hP.smooth]
    exact funext hL

/-- Proposition 4.1. The normalized scalar supremum has two-sided order d^(-1/2). -/
theorem scalar_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, max 2 k ≤ d →
      c / Real.sqrt d ≤ scalarSup d k ∧ scalarSup d k ≤ C / Real.sqrt d := by
  obtain ⟨c,C,hc,hC,H⟩ := R356.Actual.paper_proposition_4_1 k hk
  refine ⟨c,C,hc,hC,?_⟩
  intro d hd
  obtain ⟨upper,P,hP,hS,lower⟩ := H d hd
  let A := {z : ℝ | ∃ f : Space d → ℝ, Harmonic k f ∧
    (⨆ x : Sphere d, |f x|) = 1 ∧ z = ∫ x : Sphere d, |f x| ∂ν d}
  have hmax : C / Real.sqrt d ∈ upperBounds A := by
    rintro z ⟨f,hf,hfS,rfl⟩
    exact upper f (harmonic_iff.mp hf) hfS
  have hmem : (∫ x : Sphere d, |P x| ∂ν d) ∈ A :=
    ⟨P,harmonic_iff.mpr hP,hS,rfl⟩
  exact ⟨lower.trans (le_csSup ⟨_,hmax⟩ hmem),csSup_le ⟨_,hmem⟩ hmax⟩

/-- The strong Lᵖ operator norm on the whole unit sphere in Lᵖ. -/
def strong (mode : Mode) (p : ℝ) (k : ℕ) (Y : Fin n → Space d → ℝ) : ℝ≥0∞ :=
  ⨆ f : Space d → ℂ, ⨆ _ : MemLp f (ENNReal.ofReal p) volume ∧
      eLpNorm f (ENNReal.ofReal p) volume = 1,
    eLpNorm (transform mode k Y f) (ENNReal.ofReal p) volume

open R356.Actual
open scoped RealInnerProductSpace

/-- Recover an actual orthonormal basis in the Hilbert space of harmonics.
Spanning is tested on the sphere, which suffices by the inner product identity. -/
theorem normalized_basis_transfer {k : ℕ} [Fact (0 < d)]
    {Y : Fin n → Space d → ℝ} (hY : NormalizedBasis k Y) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k), harmY b = Y := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hY.1
  let s := Real.sqrt (n : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hy (i : Fin n) := harmonic_iff.mp (hY.2.1 i)
  let p (i : Fin n) : sphereHarmonicSubspace d k := ⟨⟨Y i, (hy i).1⟩, (hy i).2⟩
  let u (i : Fin n) := harmEquiv d k (p i)
  let v (i : Fin n) := s • u i
  have hu (i : Fin n) (x : Space d) : harmEval d k x (u i) = Y i x := by
    change ((harmEquiv d k).symm (harmEquiv d k (p i))).1.1 x = _
    rw [LinearEquiv.symm_apply_apply] <;> rfl
  have hv (i : Fin n) (x : Space d) : harmEval d k x (v i) = s * Y i x := by
    unfold v
    rw [map_smul, smul_eq_mul, hu]
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪v i, v j⟫_ℝ = if i = j then 1 else 0
    rw [harmEval_inner]
    simp_rw [hv]
    have he : (fun x : UnitSphere d => (s * Y i x.1) * (s * Y j x.1)) =
        (fun x : UnitSphere d => s^2 * (Y i x.1 * Y j x.1)) := by
      funext x
      ring
    have hY' : (∫ x : UnitSphere d, Y i x.1 * Y j x.1 ∂sphereProb d) =
        if i = j then (n : ℝ)⁻¹ else 0 := hY.2.2.1 i j
    rw [he, integral_const_mul, hY',
      show s ^ 2 = (n : ℝ) from Real.sq_sqrt hn.le]
    split <;> simp [hn.ne']
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    obtain ⟨a, ha⟩ := hY.2.2.2 _ (harmonic_iff.mpr (harmEval_harmonic w))
    let z := ∑ i, (a i / s) • v i
    have hz : z ∈ Submodule.span ℝ (Set.range v) := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hzero (x : UnitSphere d) : harmEval d k x.1 (w - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      refine (ha x).trans ?_
      unfold z
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, hv, ← mul_assoc, div_mul_cancel₀ _ hs]
    have hnorm : ‖w - z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, harmEval_inner]
      simp only [hzero, zero_mul, integral_zero]
    have hw : w = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    exact hw.symm ▸ hz
  refine ⟨OrthonormalBasis.mk ho hspan, ?_⟩
  funext i x
  rw [harmY, OrthonormalBasis.coe_mk, hv, Fintype.card_fin]
  exact inv_mul_cancel_left₀ hs _

lemma lengthE_real (v : EuclideanSpace ℝ (Fin n)) :
    lengthE (fun j => ‖v j‖ₑ) = ENNReal.ofReal ‖v‖ := by
  rw [lengthE, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma kernel_polar {k : ℕ} (hd : 0 < d) {P : Space d → ℝ} (hP : SphereHom k P)
    (z : Space d) : kernel k P z = R356.kernelConst d k * P z / ‖z‖ ^ (d + k) := by
  change R356.kernelConst d k * (‖z‖ ^ d)⁻¹ * P (‖z‖⁻¹ • z) = _
  by_cases hz : z = 0
  · subst z
    simp [hd.ne', show d + k ≠ 0 by omega]
  · rw [hP.scale _ (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_pow, pow_add,
      div_eq_mul_inv, mul_inv]
    ring

/-- Exact equality for every complex input, without a smoothness restriction. -/
lemma truncation_eq {k : ℕ} (hd : 0 < d) {P : Space d → ℝ} (hP : SphereHom k P)
    (f : Space d → ℂ) (x : Space d) (ε : ℝ) :
    truncation k P f x ε = physicalScalarTrunc k P f ε x := by
  unfold truncation physicalScalarTrunc
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  unfold truncKernelScalar
  by_cases hz : ε < ‖z‖ <;> simp [hz, kernel_polar hd hP, kernelScalar]

theorem smooth_pv_limit {k : ℕ} (hd : 0 < d) (hk : 0 < k) {P : Space d → ℝ}
    (hP : SphereHarmonic k P) {f : Space d → ℂ} (hf : ContDiff ℝ 1 f)
    (hI : Integrable f) (x : Space d) :
    Tendsto (truncation k P f x) (𝓝[>] (0 : ℝ)) (𝓝 (physicalScalarPV k P f x)) :=
  (physicalScalarPV_tendsto hd hk hP hf hI x).congr
    (fun ε => (truncation_eq hd hP.1 f x ε).symm)

/-- The integral at a fixed center ignores changes on a null set.
The resulting equality holds for every radius at that same center. -/
lemma truncation_congr_ae (k : ℕ) (P : Space d → ℝ) {f g : Space d → ℂ}
    (h : f =ᵐ[volume] g) (x : Space d) :
    truncation k P f x = truncation k P g x := by
  funext ε
  unfold truncation
  have hsub := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hsub] with z hz
  exact congrArg (fun b : ℂ => (kernel k P z : ℂ) * b) hz

lemma transform_congr_ae (mode : Mode) (k : ℕ) (Y : Fin n → Space d → ℝ)
    {f g : Space d → ℂ} (h : f =ᵐ[volume] g) :
    transform mode k Y f = transform mode k Y g := by
  funext x
  have he (i : Fin n) := truncation_congr_ae k (Y i) h x
  cases mode <;> simp only [transform, he]

lemma lengthE_complex (v : Fin n → ℂ) :
    lengthE (fun j => ‖v j‖ₑ) = ENNReal.ofReal ‖WithLp.toLp 2 v‖ := by
  rw [lengthE, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] <;> rfl

lemma pv_le_common {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {Y : Fin n → Space d → ℝ} (hY : HarmonicList k Y) :
    endpoint .pv k Y ≤ endpoint .common k Y := by
  unfold endpoint weak
  refine iSup_mono fun f => iSup_mono fun hf => iSup_mono fun t => iSup_mono fun _ => ?_
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  change ENNReal.ofReal t < transform .pv k Y f x at hx
  change ENNReal.ofReal t < transform .common k Y f x
  apply lt_of_lt_of_le hx
  let R (ε : ℝ) (i : Fin n) := truncation k (Y i) f x ε
  let V (i : Fin n) := limUnder (𝓝[>] (0 : ℝ)) (truncation k (Y i) f x)
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hi := smooth_pv_limit hd hk (harmonic_iff.mp (hY i))
      (hf.1.of_le (by simp)) (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1) x
    unfold V
    rw [hi.limUnder_eq]
    exact hi
  have hv := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.continuous.continuousAt.tendsto.comp hlim
  have hn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv.norm
  change lengthE (fun i => ‖V i‖ₑ) ≤ _
  rw [lengthE_complex]
  apply le_of_tendsto hn
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change ENNReal.ofReal ‖WithLp.toLp 2 (R ε)‖ ≤ _
  rw [← lengthE_complex]
  simp only [transform]
  exact le_iSup_of_le ε (le_iSup_of_le (show 0 < ε from hε) le_rfl)

lemma angular_poly (Y : Fin n → Space d → ℝ) (u : Sphere d) :
    angular Y u = ‖polyVector Y u.1‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [angular, polyVector_apply, Real.norm_eq_abs, sq_abs]

lemma test_complex_normalized (f : WeakTest d) :
    ContDiff ℝ ∞ (fun y => (f.f y : ℂ)) ∧ HasCompactSupport (fun y => (f.f y : ℂ)) ∧
      eLpNorm (fun y => (f.f y : ℂ)) 1 volume = 1 := by
  have hs : ContDiff ℝ ∞ (fun y => (f.f y : ℂ)) := Complex.ofRealCLM.contDiff.comp f.smooth
  refine ⟨hs, f.compact.comp_left (g := fun a : ℝ => (a : ℂ)) (by simp), ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hs.continuous.aestronglyMeasurable]
  simp_rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f.smooth.continuous.integrable_of_hasCompactSupport f.compact).abs
    (Eventually.of_forall fun _ => abs_nonneg _), f.mass, ENNReal.ofReal_one]

theorem physical_weak_le_endpoint {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {Y : Fin n → Space d → ℝ} (hY : HarmonicList k Y) :
    weakNorm (higherV k Y) ≤ endpoint .pv k Y := by
  unfold weakNorm
  refine iSup_le fun f => iSup_le fun t => ?_
  let g := fun y => (f.f y : ℂ)
  unfold endpoint
  refine le_iSup_of_le g (le_iSup_of_le (test_complex_normalized f) ?_)
  unfold weak
  refine le_iSup_of_le t.1 (le_iSup_of_le t.2 ?_)
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  change ENNReal.ofReal t.1 < higherV k Y f.f x at hx
  change ENNReal.ofReal t.1 < transform .pv k Y g x
  apply lt_of_lt_of_le hx
  have hy (i : Fin n) := harmonic_iff.mp (hY i)
  rw [higherV, higherPV_eq_true hd hk hy, ← lengthE_real]
  simp only [transform, lengthE]
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  have hi := smooth_pv_limit hd hk (hy i) (realTest_complex_smooth f) (realTest_complex_integrable f) x
  change ‖(physicalScalarPV k (Y i) g x).re‖ₑ ≤
    ‖limUnder (𝓝[>] (0 : ℝ)) (truncation k (Y i) g x)‖ₑ
  unfold g
  rw [hi.limUnder_eq, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

theorem weak_kernel_identity {k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {Y : Fin n → Space d → ℝ} (hY : HarmonicList k Y) :
    weak (fun x => lengthE (fun j => ‖kernel k (Y j) x‖ₑ)) =
      ENNReal.ofReal (D d k * ∫ x, angular Y x ∂ν d) := by
  have hy (i : Fin n) := (harmonic_iff.mp (hY i)).1
  have hlen (x : Space d) : lengthE (fun j => ‖kernel k (Y j) x‖ₑ) =
      ENNReal.ofReal ‖higherKernel k Y x‖ := by
    rw [← lengthE_real]
    simp_rw [higherKernel_apply, kernel_polar hd (hy _)]
  have hlev (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < lengthE (fun j => ‖kernel k (Y j) x‖ₑ)} =
        ENNReal.ofReal (D d k * ∫ x, angular Y x ∂ν d) := by
    have he : {x | ENNReal.ofReal t < lengthE (fun j => ‖kernel k (Y j) x‖ₑ)} =
        {x | t < ‖higherKernel k Y x‖} := by
      ext x
      simp only [Set.mem_setOf_eq, hlen, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [he, higherKernel_level_measure hd hk hy ht, ← ENNReal.ofReal_mul ht.le,
      ← mul_assoc, mul_div_cancel₀ _ ht.ne']
    simp_rw [angular_poly] <;> rfl
  unfold weak
  exact le_antisymm (iSup_le fun t => iSup_le fun ht => (hlev t ht).le)
    (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one (hlev 1 zero_lt_one).ge))

/-- Lemma 2.1. The exact weak norm of the vector kernel length is a lower
bound for each of the three operator constants. -/
theorem point_mass (k : ℕ) (hk : 1 ≤ k) (hd : max 2 k ≤ d)
    (Y : Fin n → Space d → ℝ) (hY : HarmonicList k Y) :
    let bound := ENNReal.ofReal (D d k * ∫ x, angular Y x ∂ν d)
    weak (fun x => lengthE (fun j => ‖kernel k (Y j) x‖ₑ)) = bound ∧
      ∀ mode, bound ≤ endpoint mode k Y := by
  have hd' : 0 < d := by omega
  refine ⟨weak_kernel_identity hd' hk hY, ?_⟩
  have hpv : ENNReal.ofReal (D d k * ∫ x, angular Y x ∂ν d) ≤ endpoint .pv k Y := by
    simp_rw [angular_poly]
    exact (paper_lemma_2_1_weak hd' hk (fun i => harmonic_iff.mp (hY i))).1.trans
      (physical_weak_le_endpoint hd' hk hY)
  have hc := hpv.trans (pv_le_common hd' hk hY)
  intro mode
  cases mode with
  | pv => exact hpv
  | common => exact hc
  | separate => exact hc.trans (common_le_separate k Y)


open Metric

/-- An exterior point sees the full ball integral as soon as the omitted
ball is smaller than its distance from the support of the input. -/
lemma exterior_ball_trunc {k : ℕ} (hd : 0 < d) {Y : Fin n → Space d → ℝ}
    (hY : HarmonicList k Y) (a : ℂ) (i : Fin n) (x : Space d)
    (hx : 1 < ‖x‖) (ε : ℝ) (hε : ε + 1 < ‖x‖) :
    truncation k (Y i) ((closedBall (0 : Space d) 1).indicator fun _ => a) x ε =
      (ballConv k Y x i : ℂ) * a := by
  let B := closedBall (0 : Space d) 1
  let K := fun y => higherKernel k Y (x - y)
  have hK : IntegrableOn K B :=
    ballConv_integrable k (fun j => (harmonic_iff.mp (hY j)).1.smooth.continuous) hx
  have hcoord : ballConv k Y x i = ∫ y in B, K y i := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y in B, K y) = _
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hK).symm
  rw [hcoord, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_indicator (show MeasurableSet B from measurableSet_closedBall)]
  rw [truncation_eq hd (harmonic_iff.mp (hY i)).1]
  unfold physicalScalarTrunc
  rw [← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [sub_sub_cancel]
  by_cases hy : y ∈ B
  · have hy' : ‖y‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hy
    have he : ε < ‖x - y‖ := by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      linarith
    have hi : x - y ∈ {z : Space d | ε < ‖z‖} := he
    change truncKernelScalar k (Y i) ε (x - y) * B.indicator (fun _ => a) y =
      B.indicator (fun y => (K y i : ℂ) * a) y
    rw [truncKernelScalar, Set.indicator_of_mem hi, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    unfold K
    rw [higherKernel_apply] <;> rfl
  · change _ * B.indicator (fun _ => a) y = B.indicator _ y
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

lemma lengthE_scale (v : EuclideanSpace ℝ (Fin n)) (a : ℂ) :
    lengthE (fun j => ‖(v j : ℂ) * a‖ₑ) = ‖a‖ₑ * ENNReal.ofReal ‖v‖ := by
  rw [← lengthE_real]
  have he (j : Fin n) : ‖(v j : ℂ) * a‖ₑ = ‖a‖ₑ * ‖v j‖ₑ := by
    rw [eNorm_mul, ← ofReal_norm (v j : ℂ), Complex.norm_real, ofReal_norm, mul_comm]
  simp_rw [lengthE, he, mul_pow]
  rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one]

lemma exterior_ball_lower {k : ℕ} (hd : 0 < d) {Y : Fin n → Space d → ℝ}
    (hY : HarmonicList k Y) (mode : Mode) (a : ℂ) (x : Space d) (hx : 1 < ‖x‖) :
    ‖a‖ₑ * ENNReal.ofReal ‖ballConv k Y x‖ ≤
      transform mode k Y ((closedBall (0 : Space d) 1).indicator fun _ => a) x := by
  rw [← lengthE_scale]
  let f := (closedBall (0 : Space d) 1).indicator fun _ => a
  let ε := (‖x‖ - 1) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hε' : ε + 1 < ‖x‖ := by unfold ε; linarith
  have he (j : Fin n) : truncation k (Y j) f x ε = (ballConv k Y x j : ℂ) * a :=
    exterior_ball_trunc hd hY a j x hx ε hε'
  cases mode with
  | pv =>
    have hl (j : Fin n) : limUnder (𝓝[>] (0 : ℝ)) (truncation k (Y j) f x) =
        (ballConv k Y x j : ℂ) * a := by
      have ht : Tendsto (truncation k (Y j) f x) (𝓝[>] (0 : ℝ))
          (𝓝 ((ballConv k Y x j : ℂ) * a)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx))]
          with t ht
        exact (exterior_ball_trunc hd hY a j x hx t
          (by have h : t < ‖x‖ - 1 := ht; linarith)).symm
      exact ht.limUnder_eq
    change _ ≤ lengthE (fun j => ‖limUnder (𝓝[>] (0 : ℝ)) (truncation k (Y j) f x)‖ₑ)
    simp only [hl, le_refl]
  | common =>
    simp only [transform]
    refine le_iSup_of_le ε (le_iSup_of_le hε ?_)
    change _ ≤ lengthE (fun j => ‖truncation k (Y j) f x ε‖ₑ)
    simp only [he, le_refl]
  | separate =>
    simp only [transform, lengthE]
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact le_iSup_of_le ε (le_iSup_of_le hε (le_of_eq (congrArg (fun z : ℂ => ‖z‖ₑ) (he j).symm)))

lemma lintegral_root_le_eLpNorm (g : Space d → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, g x ^ p) ^ (1 / p : ℝ) ≤ eLpNorm g (ENNReal.ofReal p) volume := by
  by_cases hm : AEStronglyMeasurable g volume
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
    exact le_rfl
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top

/-- Proposition 5.1. The supremum over dimensions for every choice of normalized
bases grows at least as (p−1)^(-k/2), uniformly throughout the stated interval. -/
theorem strong_growth (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (mode : Mode) (p : ℝ), 1 < p →
      p ≤ 1 + 1 / ((max 2 k : ℕ) : ℝ) →
      ∀ (n : ℕ → ℕ) (Y : ∀ d, Fin (n d) → Space d → ℝ),
      (∀ d, max 2 k ≤ d → NormalizedBasis k (Y d)) →
      ENNReal.ofReal (c * (p - 1) ^ (-(k : ℝ) / 2)) ≤
        ⨆ d : ℕ, ⨆ _ : max 2 k ≤ d, strong mode p k (Y d) := by
  obtain ⟨c, hc, hchoice⟩ := R356.strong_scalar_dimension_choice k hk (Rk := strongRadius k)
    ((by norm_num : (2 : ℝ) < 3).trans_le (strongRadius_ge_three k))
  refine ⟨c, hc, ?_⟩
  intro mode p hp hpU n Y hY
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE := ENNReal.ofReal_pos.mpr hp0
  obtain ⟨d, hdk, hd, hD⟩ := hchoice p hp (by simpa only [Nat.cast_max, Nat.cast_ofNat] using hpU)
  letI : Fact (0 < d) := ⟨by omega⟩
  obtain ⟨b, hb⟩ := normalized_basis_transfer (hY d hdk)
  refine le_iSup_of_le d (le_iSup_of_le hdk ?_)
  let B := closedBall (0 : Space d) 1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBV : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hB0 : 0 < volume B := Metric.measure_closedBall_pos volume _ one_pos
  let q := volume B ^ (1 / p : ℝ)
  have hq : q ≠ 0 := (ENNReal.rpow_pos hB0 hBV).ne'
  have hqt : q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hBV
  let a : ℂ := ((q⁻¹).toReal : ℝ)
  have ha : ‖a‖ₑ = q⁻¹ := by
    unfold a
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq)]
  let f := B.indicator fun _ => a
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    memLp_indicator_const _ hB.nullMeasurableSet a (.inr hBV)
  have hnorm : eLpNorm f (ENNReal.ofReal p) volume = 1 := by
    unfold f
    rw [eLpNorm_indicator_const hB.nullMeasurableSet hpE.ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ha]
    exact ENNReal.inv_mul_cancel hq hqt
  unfold strong
  refine le_iSup_of_le f (le_iSup_of_le ⟨hf, hnorm⟩ ?_)
  let g := transform mode k (Y d) f
  let T := fun (_ : Space d → ℝ) (x : Space d) => q * g x
  have hT : ∀ x, strongRadius k ≤ ‖x‖ →
      ENNReal.ofReal ‖ballConv k (harmY b) x‖ ≤ T (ballTest d) x := by
    intro x hx
    have hx' : 1 < ‖x‖ :=
      (by norm_num : (1 : ℝ) < 3).trans_le ((strongRadius_ge_three k).trans hx)
    have hl := exterior_ball_lower Fact.out (hY d hdk).2.1 mode a x hx'
    rw [ha] at hl
    rw [hb]
    have hm := mul_le_mul_right hl q
    rw [ENNReal.mul_inv_cancel_left hq hqt] at hm
    exact hm
  have hE := ENNReal.rpow_le_rpow (fixedDim_strong_energy hd hk b hp T hT)
    (by positivity : (0 : ℝ) ≤ 1 / p)
  have hvol : ENNReal.ofReal (volume.real B) = volume B := ENNReal.ofReal_toReal hBV
  rw [fixedDim_strong_root p _ _ _ _ hp (R356.weakLowerBound_pos (by omega : 1 ≤ d) hk)
    (strongRadius_pos k) (by positivity), hvol] at hE
  have hroot := lintegral_root_le_eLpNorm (fun x => q * g x) hp0
  rw [eLpNorm_const_mul_ennreal_of_pos hpE] at hroot
  apply (ENNReal.mul_le_mul_iff_left hq hqt).mp
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hD) q).trans
    (hE.trans (hroot.trans_eq (mul_comm q _)))


/-- All endpoint comparisons and the lower bound, with the original
quantification over normalized bases. -/
theorem vector_endpoint_weak (k : ℕ) (hk : 1 ≤ k)
    (d n : ℕ) (Y : Fin n → Space d → ℝ) (hd : max 2 k ≤ d) (hY : NormalizedBasis k Y) :
    endpoint .common k Y ≤ endpoint .separate k Y ∧
    endpoint .pv k Y ≤ endpoint .common k Y ∧
    ENNReal.ofReal (D d k) ≤ endpoint .pv k Y := by
  have hd0 : 0 < d := by omega
  letI : Fact (0 < d) := ⟨hd0⟩
  obtain ⟨b, hb⟩ := normalized_basis_transfer hY
  refine ⟨common_le_separate k Y, pv_le_common hd0 hk hY.2.1, ?_⟩
  have h := (paper_theorem_1_1_weak (by omega : 2 ≤ d) hk b).1
  rw [hb] at h
  exact h.trans (physical_weak_le_endpoint hd0 hk hY.2.1)

/-- The norm of a finite vector of scalar L² representatives is independent
of the representatives. This computes it as an extended real. -/
lemma vector_energy (u : Fin n → L2Space d) :
    eLpNorm (fun x => lengthE (fun i => ‖u i x‖ₑ)) 2 volume =
      ENNReal.ofReal (Real.sqrt (∑ i, ‖u i‖ ^ 2)) := by
  let S (x : Space d) := ∑ i, ‖u i x‖ ^ 2
  let G (x : Space d) := Real.sqrt (S x)
  have hS : Integrable S volume :=
    integrable_finsetSum _ (fun i _ => l2_norm_sq_integrable (u i))
  have hm : AEStronglyMeasurable G volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hS.aestronglyMeasurable
  have hsq (x : Space d) : ‖G x‖ ^ 2 = S x := by
    rw [Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hG : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp_rw [hsq]
    exact hS
  have hlen (x : Space d) : lengthE (fun i => ‖u i x‖ₑ) = ‖G x‖ₑ := by
    rw [lengthE_complex, EuclideanSpace.norm_eq, ← ofReal_norm (G x),
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G x from Real.sqrt_nonneg _)]
  simp_rw [hlen]
  rw [eLpNorm_eNorm G hm, hG.eLpNorm_eq_integral_rpow_norm (by norm_num)
    ENNReal.ofNat_ne_top, finite_l2_vector_energy]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hsq, Real.sqrt_eq_rpow, one_div, S]

/-- This reduction isolates the identification of the physical limits
with the Fourier multipliers, without any measurability premise on limUnder. -/
theorem l2_from_components {k : ℕ} [Fact (0 < d)] (hd : 2 ≤ d) (hk : 0 < k)
    (b : OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (f : Space d → ℂ) (hf : MemLp f 2 volume)
    (hcomp : ∀ i, (higherBasisOperator hd hk b i (hf.toLp f) : Space d → ℂ) =ᵐ[volume]
      (fun x => limUnder (𝓝[>] (0 : ℝ)) (truncation k (harmY b i) f x))) :
    eLpNorm (transform .pv k (harmY b) f) 2 volume = eLpNorm f 2 volume := by
  let u (i : Fin n) := higherBasisOperator hd hk b i (hf.toLp f)
  have heq : transform .pv k (harmY b) f =ᵐ[volume]
      (fun x => lengthE (fun i => ‖u i x‖ₑ)) := by
    have hall : ∀ᵐ x ∂(volume : Measure (Space d)), ∀ i,
        u i x = limUnder (𝓝[>] (0 : ℝ)) (truncation k (harmY b i) f x) :=
      ae_all_iff.mpr hcomp
    filter_upwards [hall] with x hx
    simp only [transform, hx]
  have henergy : ∑ i, ‖u i‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := paper_l2_isometry hd hk b _
  rw [eLpNorm_congr_ae heq, vector_energy u, henergy, Real.sqrt_sq (norm_nonneg _),
    ofReal_norm, Lp.eNorm_toLp]

/-- The physical isometry on the class where the old pointwise principal
value theorem applies. The separate weak endpoint conclusions hold for
all of the prescribed tests. -/
theorem vector_endpoint_smooth_l2 {k : ℕ} (hk : 1 ≤ k)
    (hd : max 2 k ≤ d) {Y : Fin n → Space d → ℝ} (hY : NormalizedBasis k Y)
    (f : Space d → ℂ) (hf : MemLp f 2 volume) (hs : ContDiff ℝ 1 f)
    (hI : Integrable f) (hb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    eLpNorm (transform .pv k Y f) 2 volume = eLpNorm f 2 volume := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  letI : Fact (0 < d) := ⟨hd0⟩
  obtain ⟨b, hy⟩ := normalized_basis_transfer hY
  rw [← hy]
  apply l2_from_components hd2 hk b f hf
  intro i
  have h := physicalPV_eq_actualL2 hd0 hk (harmY_harmonic b i)
    (basis_multiplier_norm_le hd2 hk b i) hs hI hf hb
  filter_upwards [h] with x hx
  rw [(smooth_pv_limit hd0 hk (harmY_harmonic b i) hs hI x).limUnder_eq]
  exact hx

theorem vector_endpoint_compact_l2 {k : ℕ} (hk : 1 ≤ k)
    (hd : max 2 k ≤ d) {Y : Fin n → Space d → ℝ} (hY : NormalizedBasis k Y)
    (f : Space d → ℂ) (hs : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm (transform .pv k Y f) 2 volume = eLpNorm f 2 volume := by
  apply vector_endpoint_smooth_l2 hk hd hY f (hs.continuous.memLp_of_hasCompactSupport hc)
    hs (hs.continuous.integrable_of_hasCompactSupport hc)
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max C 0, fun y => ?_⟩
  by_cases h : f y = 0
  · rw [h, norm_zero]
    exact le_max_right _ _
  · exact (hC y (subset_closure (Function.mem_support.mpr h))).trans (le_max_left _ _)

/-- Theorem 1.1. Every normalized basis gives an L² isometry and the three weak
constants dominate D in order. The ratio to the displayed leading term tends to one. -/
theorem vector_endpoint (k : ℕ) (hk : 1 ≤ k) :
    (∀ (d n : ℕ) (Y : Fin n → Space d → ℝ), max 2 k ≤ d → NormalizedBasis k Y →
      (∀ f : Space d → ℂ, MemLp f 2 volume →
        eLpNorm (transform .pv k Y f) 2 volume = eLpNorm f 2 volume) ∧
      endpoint .common k Y ≤ endpoint .separate k Y ∧
      endpoint .pv k Y ≤ endpoint .common k Y ∧
      ENNReal.ofReal (D d k) ≤ endpoint .pv k Y) ∧
    Tendsto (fun d => D d k / leadingTerm k d) atTop (𝓝 1) := by
  refine ⟨?_, endpoint_asymptotic k hk⟩
  intro d n Y hd hY
  refine ⟨?_, vector_endpoint_weak k hk d n Y hd hY⟩
  intro f hf
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  letI : Fact (0 < d) := ⟨hd0⟩
  obtain ⟨b, hy⟩ := normalized_basis_transfer hY
  rw [← hy]
  apply l2_from_components hd2 hk b f hf
  intro i
  have hi := R356.Actual.PV.ae_trunc_tendsto hd0 hk (harmY_harmonic b i)
    (basis_multiplier_norm_le hd2 hk b i) hf
  filter_upwards [hi] with x hx
  have ht : Tendsto (truncation k (harmY b i) f x) (𝓝[>] (0 : ℝ))
      (𝓝 (higherBasisOperator hd2 hk b i (hf.toLp f) x)) :=
    hx.congr (fun r => (truncation_eq hd0 (harmY_harmonic b i).1 f x r).symm)
  exact ht.limUnder_eq.symm

end PalomarR356
