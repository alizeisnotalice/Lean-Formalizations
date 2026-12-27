module

public import Solution.PlancherelCalculus

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
namespace PalomarR407
attribute [local instance] slMeasurable
variable {d : ℕ}

namespace WeakIntegral

open Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P Y Z : Type} [MeasurableSpace P] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure P} {ν : Measure Y} {η : Measure Z}
variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η]

/-- Cauchy–Schwarz applied to the moduli of two square-integrable functions. -/
lemma abs_inner_integral (v w : Lp ℂ 2 ν) :
    (∫ y, ‖⟪v y,w y⟫_ℂ‖ ∂ν) ≤ ‖v‖ * ‖w‖ := by
  let a (u : Lp ℂ 2 ν) := (Lp.memLp u).norm.toLp (fun y => ‖u y‖)
  have ha (u : Lp ℂ 2 ν) : (a u : Y → ℝ) =ᵐ[ν] fun y => ‖u y‖ :=
    (Lp.memLp u).norm.coeFn_toLp
  have hn (u : Lp ℂ 2 ν) : ‖a u‖ = ‖u‖ := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [ha u] with y hy
    rw [hy,norm_norm]
  have h := real_inner_le_norm (a v) (a w)
  rw [hn,hn,L2.inner_def] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [ha v,ha w] with y hv hw
  simp [hv,hw,RCLike.inner_apply,mul_comm]

/-- The scalar pairing of a jointly measurable family with a square-integrable
test vector is integrable on the product under an integrable norm bound. -/
lemma pairing_integrable {R : P → Lp ℂ 2 ν} {G : P × Y → ℂ} {b : P → ℝ}
    (hb : Integrable b μ) (hr : ∀ p, ‖R p‖ ≤ b p)
    (hm : Measurable G) (he : ∀ p, ∀ᵐ y ∂ν, R p y = G (p,y)) (v : Lp ℂ 2 ν) :
    Integrable (fun z : P × Y => ⟪v z.2,G z⟫_ℂ) (μ.prod ν) := by
  have h : AEStronglyMeasurable (fun z : P × Y => ⟪v z.2,G z⟫_ℂ) (μ.prod ν) :=
    (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).inner hm).aestronglyMeasurable
  refine (integrable_prod_iff h).mpr ⟨Eventually.of_forall fun p => ?_,?_⟩
  · exact (L2.integrable_inner (𝕜 := ℂ) v (R p)).congr
      ((he p).mono fun y hy => congrArg (⟪v y,·⟫_ℂ) hy)
  · apply (hb.const_mul ‖v‖).mono' h.norm.integral_prod_right'
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr p) (norm_nonneg v))
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (abs_inner_integral v (R p))
    filter_upwards [he p] with y hy
    rw [hy]

/-- Fubini computes the pairing with the pointwise integral. This statement
also supplies local integrability by taking an indicator as the test vector. -/
lemma pairing {R : P → Lp ℂ 2 ν} {G : P × Y → ℂ} {b : P → ℝ}
    (hb : Integrable b μ) (hr : ∀ p, ‖R p‖ ≤ b p)
    (hm : Measurable G) (he : ∀ p, ∀ᵐ y ∂ν, R p y = G (p,y)) (v : Lp ℂ 2 ν) :
    Integrable (fun y => ⟪v y, ∫ p, G (p,y) ∂μ⟫_ℂ) ν ∧
    (∫ y, ⟪v y, ∫ p, G (p,y) ∂μ⟫_ℂ ∂ν) = ∫ p, ⟪v,R p⟫_ℂ ∂μ := by
  have hi := pairing_integrable hb hr hm he v
  have heq (y : Y) : ⟪v y, ∫ p, G (p,y) ∂μ⟫_ℂ = ∫ p, ⟪v y,G (p,y)⟫_ℂ ∂μ := by
    simp only [RCLike.inner_apply',integral_const_mul]
  simp_rw [heq]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (∫ y, ⟪v y,G (p,y)⟫_ℂ ∂ν) = ⟪v,R p⟫_ℂ
  rw [L2.inner_def]
  exact integral_congr_ae ((he p).mono fun y hy => congrArg (⟪v y,·⟫_ℂ) hy.symm)

/-- Detect the pointwise integral by all Hilbert-space pairings. No choice of
a jointly measurable family of representatives of arbitrary L² classes is needed. -/
theorem weak_iff {R : P → Lp ℂ 2 ν} {G : P × Y → ℂ} {b : P → ℝ}
    (hb : Integrable b μ) (hr : ∀ p, ‖R p‖ ≤ b p)
    (hm : Measurable G) (he : ∀ p, ∀ᵐ y ∂ν, R p y = G (p,y)) (w : Lp ℂ 2 ν) :
    (∀ᵐ y ∂ν, w y = ∫ p, G (p,y) ∂μ) ↔
      ∀ v : Lp ℂ 2 ν, ⟪v,w⟫_ℂ = ∫ p, ⟪v,R p⟫_ℂ ∂μ := by
  constructor
  · intro hw v
    rw [L2.inner_def,← (pairing hb hr hm he v).2]
    exact integral_congr_ae (hw.mono fun y hy => congrArg (⟪v y,·⟫_ℂ) hy)
  · intro hw
    let f := fun y => ∫ p, G (p,y) ∂μ
    have hs (s : Set Y) (h : MeasurableSet s) (hfin : ν s < (⊤ : ℝ≥0∞)) :
        IntegrableOn f s ν ∧ (∫ y in s, w y ∂ν) = ∫ y in s, f y ∂ν := by
      let v := indicatorConstLp 2 h.nullMeasurableSet hfin.ne (1 : ℂ)
      have hv : (v : Y → ℂ) =ᵐ[ν] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      have hi (g : Y → ℂ) : (fun y => ⟪v y,g y⟫_ℂ) =ᵐ[ν] s.indicator g := by
        filter_upwards [hv] with y hy
        by_cases hy' : y ∈ s <;> simp [RCLike.inner_apply,hy,hy']
      obtain ⟨h1,h2⟩ := pairing hb hr hm he v
      refine ⟨(integrable_indicator_iff h).mp (h1.congr (hi f)),?_⟩
      rw [← integral_indicator h,← integral_indicator h,← integral_congr_ae (hi w),
        ← integral_congr_ae (hi f),← L2.inner_def,hw]
      exact h2.symm
    exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ h => integrableOn_Lp_of_measure_ne_top w fact_one_le_two_ennreal.elim h.ne)
      (fun s h hfin => (hs s h hfin).1) (fun s h hfin => (hs s h hfin).2)

/-- Transport a pointwise integral across any unitary, even when the two
ambient measure spaces have completely different coordinates. -/
theorem transport (T : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 η)
    {R : P → Lp ℂ 2 ν} {G : P × Y → ℂ} {K : P × Z → ℂ} {b : P → ℝ}
    (hb : Integrable b μ) (hr : ∀ p, ‖R p‖ ≤ b p)
    (hm : Measurable G) (he : ∀ p, ∀ᵐ y ∂ν, R p y = G (p,y))
    (hk : Measurable K) (ht : ∀ p, ∀ᵐ z ∂η, T (R p) z = K (p,z)) (w : Lp ℂ 2 ν) :
    (∀ᵐ y ∂ν, w y = ∫ p, G (p,y) ∂μ) ↔
    (∀ᵐ z ∂η, T w z = ∫ p, K (p,z) ∂μ) := by
  have hT (p : P) : ‖T (R p)‖ ≤ b p := by rw [T.norm_map]; exact hr p
  rw [weak_iff hb hr hm he,weak_iff hb hT hk ht]
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := T.surjective v
    simp only [T.inner_map_map]
    exact h u
  · intro h v
    simpa only [T.inner_map_map] using h (T v)

/-- Almost every output coordinate admits the scalar integral absolutely. -/
lemma sections {R : P → Lp ℂ 2 ν} {G : P × Y → ℂ} {b : P → ℝ}
    (hb : Integrable b μ) (hr : ∀ p, ‖R p‖ ≤ b p)
    (hm : Measurable G) (he : ∀ p, ∀ᵐ y ∂ν, R p y = G (p,y)) :
    ∀ᵐ y ∂ν, Integrable (fun p => G (p,y)) μ := by
  have h (n : ℕ) : ∀ᵐ y ∂ν, y ∈ spanningSets ν n → Integrable (fun p => G (p,y)) μ := by
    let v := indicatorConstLp 2 (measurableSet_spanningSets ν n).nullMeasurableSet
      (measure_spanningSets_lt_top ν n).ne (1 : ℂ)
    have hv : (v : Y → ℂ) =ᵐ[ν] (spanningSets ν n).indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [(pairing_integrable hb hr hm he v).prod_left_ae,hv] with y hy h'
    intro hmem
    simpa only [h',Set.indicator_of_mem hmem,RCLike.inner_apply,starRingEnd_apply,
      star_one,mul_one] using hy
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact hy _ (mem_spanningSetsIndex ν y)

end WeakIntegral


/- Insert inside PalomarR407 after ModelBridge, PlancherelBridge,
   RepresentedCalculus and WeakIntegral. -/
namespace ConvolutionTransport

open Set R407 ModelBridge AmbientBridge PlancherelBridge
open scoped InnerProductSpace ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} {D : Set (V d)} {k : ℕ}
variable [Countable Γ] [DiscreteTopology Γ] [SigmaFinite (onSet D)]
variable {U : OrbitUnitary Γ D k} {A : Op (haar Γ) k} {B : D → FiberOp Γ k}
variable {f : Kernels (G Γ) k}

@[reducible] local instance weakMatrixEntryMeasure (n : ℕ) : MeasureSpace (V n) :=
  (MeasureSpace.pi : MeasureSpace (Fin n → Fin n → ℝ))
local instance weakMatrixEntrySigma (n : ℕ) : SigmaFinite (volume : Measure (V n)) :=
  (show SigmaFinite (volume : Measure (R407.RealMat n)) from inferInstance)
local instance haarSigma : SigmaFinite (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact (inferInstance : SigmaFinite ((volume : Measure (R407.RealMat d)).prod (Measure.count : Measure Γ)))

local instance ampSigma : SigmaFinite (ampMeasure (haar Γ) k) := by
  unfold ampMeasure
  infer_instance

local instance countLocal : IsLocallyFiniteMeasure (Measure.count : Measure Γ) :=
  ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩

local instance ampLocal : IsLocallyFiniteMeasure (ampMeasure (haar Γ) k) := by
  unfold ampMeasure haar
  rw [dx_eq]
  letI : IsLocallyFiniteMeasure (Measure.count : Measure (Fin k)) :=
    ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton_self x), by simp⟩⟩
  letI : IsLocallyFiniteMeasure (volume : Measure (R407.RealMat d)) := inferInstance
  exact (inferInstance : IsLocallyFiniteMeasure
      (((volume : Measure (R407.RealMat d)).prod (Measure.count : Measure Γ)).prod (Measure.count : Measure (Fin k))))

/-- Assemble the finite output entries of an L² column into one Hilbert vector. -/
lemma assemble_columns (hf : ∀ i j, MemLp (f i j) 2 (haar Γ)) :
    ∃ F : Fin k → Hilbert (haar Γ) k, ∀ j,
      (F j : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j := by
  let a (j : Fin k) : FiberFamily (I := Fin k) (haar Γ) :=
    ⟨fun i => (hf i j).toLp (f i j), Memℓp.all _⟩
  refine ⟨fun j => assembleCountL2 (haar Γ) (a j),fun j => ?_⟩
  refine (assembleCountL2_ae (haar Γ) (a j)).trans ?_
  have h : ∀ᵐ x ∂haar Γ, ∀ i, (hf i j).toLp (f i j) x = f i j x :=
    ae_all_iff.mpr fun i => (hf i j).coeFn_toLp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact hz z.2

/-- The integration parameter consists of the input point and its matrix label. -/
abbrev Input (Γ : Subgroup (SL d)) (k : ℕ) := G Γ × Fin k

/-- Coordinates of a spectral output, ordered as base, multiplicity and row. -/
abbrev Output (D : Set (V d)) (Γ : Subgroup (SL d)) (k : ℕ) := (D × Γ) × I Γ k

/-- Joint measurability of variable evaluation when the family is finite. -/
lemma choose_eval {Y : Type} [MeasurableSpace Y] {ν : Measure Y} (F : Fin k → Lp ℂ 2 ν) :
    Measurable (fun z : Y × Fin k => F z.2 z.1) :=
  measurable_from_prod_countable_left fun i => (Lp.stronglyMeasurable (F i)).measurable

/-- Joint measurability of the scalar matrix characters. -/
lemma joint_char : Measurable (fun p : RealMat d × RealMat d => matChar p.1 p.2) := by
  have hpair : Measurable (fun p : RealMat d × RealMat d => matPairing p.1 p.2) := by
    simp_rw [← matEuclidean_inner]
    exact continuous_inner.measurable.comp
      (((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_fst).prodMk
       ((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_snd))
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul hpair)).mul measurable_const)

/-- A compactly supported input weights the right translates of the physical columns. -/
def family (F : Fin k → Hilbert (haar Γ) k) (g : Input Γ k → ℂ) (p : Input Γ k) :
    Hilbert (haar Γ) k := g p • right k (invG p.1) (F p.2)

/-- A concrete jointly measurable representative in physical coordinates. -/
def integrand (F : Fin k → Hilbert (haar Γ) k) (g : Input Γ k → ℂ)
    (z : Input Γ k × Input Γ k) : ℂ :=
  g z.1 * F z.1.2 (mulG z.2.1 (invG z.1.1),z.2.2)

/-- A concrete jointly measurable representative in orbit coordinates. -/
def transformed (U : OrbitUnitary Γ D k) (F : Fin k → Hilbert (haar Γ) k)
    (g : Input Γ k → ℂ) (z : Input Γ k × Output D Γ k) : ℂ :=
  g z.1 * (matChar (-(invG z.1.1).1) (dual z.2.1) *
    W U (F z.1.2) (move (invG z.1.1).2 z.2.1,z.2.2))

/-- A uniform bound by the L¹ input density times the sum of the column norms. -/
lemma family_bound (F : Fin k → Hilbert (haar Γ) k) (g : Input Γ k → ℂ)
    (p : Input Γ k) :
    ‖family F g p‖ ≤ ‖g p‖ * ∑ j, ‖F j‖ := by
  have hn : ‖right k (invG p.1) (F p.2)‖ = ‖F p.2‖ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (TraceBridge.amp_right (k := k) (invG p.1))).norm_map _
  rw [family,norm_smul,hn]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖F j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ p.2))
    (norm_nonneg _)

/-- Measurability in the input and output variables before the Fourier transform. -/
lemma integrand_meas (F : Fin k → Hilbert (haar Γ) k) {g : Input Γ k → ℂ}
    (hg : Continuous g) : Measurable (integrand F g) :=
  (hg.measurable.comp measurable_fst).mul ((choose_eval F).comp
    (((mul_measurable.comp (measurable_snd.fst.prodMk
      (inv_measurable.comp measurable_fst.fst))).prodMk measurable_snd.snd).prodMk
      measurable_fst.snd))

/-- Measurability in the input and output variables after the Fourier transform. -/
lemma transformed_meas (hD : Domain Γ D) (U : OrbitUnitary Γ D k)
    (F : Fin k → Hilbert (haar Γ) k) {g : Input Γ k → ℂ}
    (hg : Continuous g) : Measurable (transformed U F g) := by
  have hm : Measurable (fun z : Γ × Γ => z.1 * z.2⁻¹) := measurable_of_countable _
  have hm' : Measurable (fun z : Input Γ k × Output D Γ k =>
      move (invG z.1.1).2 z.2.1) :=
    measurable_snd.fst.fst.prodMk (hm.comp
      (measurable_snd.fst.snd.prodMk measurable_fst.fst.snd))
  exact (hg.measurable.comp measurable_fst).mul
    ((joint_char.comp (((inv_measurable.comp measurable_fst.fst).fst.neg).prodMk
      ((dual_data hD).1.measurable.comp measurable_snd.fst))).mul
        ((choose_eval (fun j => W U (F j))).comp
          ((hm'.prodMk measurable_snd.snd).prodMk measurable_fst.snd)))

/-- The physical representatives agree for every translate parameter separately. -/
lemma integrand_eval (F : Fin k → Hilbert (haar Γ) k) (g : Input Γ k → ℂ) (p : Input Γ k) :
    ∀ᵐ z ∂ampMeasure (haar Γ) k, family F g p z = integrand F g (p,z) := by
  filter_upwards [Lp.coeFn_smul (g p) (right k (invG p.1) (F p.2)),
    right_eval (invG p.1) (F p.2)] with z h1 h2
  exact h1.trans (congrArg (g p * ·) h2)

/-- Right-translation covariance identifies the transformed representatives
without selecting an exceptional set independent of the group parameter. -/
lemma transformed_eval (hD : Domain Γ D) (hU : FourierCoordinates U)
    (F : Fin k → Hilbert (haar Γ) k) (g : Input Γ k → ℂ) (p : Input Γ k) :
    ∀ᵐ z ∂(base D Γ).prod (Measure.count : Measure (I Γ k)),
      W U (family F g p) z = transformed U F g (p,z) := by
  let v := W U (F p.2)
  let a := invG p.1
  have he : ∀ᵐ y ∂base D Γ, ∀ i : I Γ k, act hD k a v (y,i) =
      matChar (-a.1) (dual y) * v (move a.2 y,i) := by
    filter_upwards [act_eval hD a v,slice_eval (act hD k a v),
      (move_pres a.2).quasiMeasurePreserving.ae (slice_eval v)] with y h1 h2 h3
    intro i
    rw [← h2,h1,eval_smul,h3]
  rw [family,map_smul,covariance hD hU]
  filter_upwards [Lp.coeFn_smul (g p) (act hD k a v),Measure.quasiMeasurePreserving_fst.ae he]
    with z h1 h2
  exact h1.trans (congrArg (g p * ·) (h2 z.2))

/-- The physical integral equals the original convolution expression. The
Haar-preserving inverse substitution is y = x p⁻¹. -/
lemma physical_formula (F : Fin k → Hilbert (haar Γ) k)
    (hF : ∀ j, (F j : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j)
    (g : Input Γ k → ℂ) (z : Input Γ k)
    (hi : Integrable (fun p => integrand F g (p,z)) (ampMeasure (haar Γ) k)) :
    (∫ p, integrand F g (p,z) ∂ampMeasure (haar Γ) k) =
      ∑ j, ∫ y, f z.2 j y * g (mulG (invG y) z.1,j) ∂haar Γ := by
  change (∫ p, integrand F g (p,z) ∂((haar Γ).prod (Measure.count : Measure (Fin k)))) = _
  rw [integral_prod_symm _ hi,integral_count]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ∀ᵐ y ∂haar Γ, F j (y,z.2) = f z.2 j y :=
    (Measure.ae_ae_of_ae_prod (hF j)).mono fun _ hy => Measure.ae_count_iff.mp hy z.2
  rw [← (flip_preserving z.1).integral_comp' (fun p => integrand F g ((p,j),z))]
  refine integral_congr_ae (he.mono fun y hy => ?_)
  change g (flipAt z.1 y,j) * F j ((flipAt z.1).symm (flipAt z.1 y),z.2) =
    f z.2 j y * g (flipAt z.1 y,j)
  rw [MeasurableEquiv.symm_apply_apply,hy,mul_comm]

/-- The inverse right translation contributes the Fourier character at the
frequency indexed by the input group label divided by the multiplicity. -/
lemma phase (x : D) (r δ : Γ) (v : V d) :
    matChar (-(invG (v,δ)).1) (dual (x,r)) = character v (beta (δ * r⁻¹) x.val) := by
  have h := dual_char (-v) x (r⁻¹) (r * δ⁻¹)
  rw [neg_neg,← mul_assoc,inv_mul_cancel,one_mul] at h
  change matChar (matrixAction Γ.subtype δ⁻¹ v) (beta r⁻¹ x.val) =
    matChar v (beta (r * δ⁻¹)⁻¹ x.val) at h
  rw [mul_inv_rev,inv_inv] at h
  rw [scalar_transform]
  change matChar (-(-matrixAction Γ.subtype δ⁻¹ v)) (beta r⁻¹ x.val) = _
  rw [neg_neg]
  exact h

/-- Raw matrix entries of the transformed L² columns. They do not depend on
the multiplicity coordinate r. No operator norm bound is imposed here. -/
def coeff (U : OrbitUnitary Γ D k) (F : Fin k → Hilbert (haar Γ) k)
    (x : D) (i q : I Γ k) : ℂ :=
  W U (F q.2) ((x,q.1⁻¹),i)

/-- Integrate the transformed family one label at a time, then reindex the
absolutely convergent countable integral by δ = s r. -/
lemma spectral_formula (U : OrbitUnitary Γ D k) (F : Fin k → Hilbert (haar Γ) k)
    (g : Input Γ k → ℂ) (x : D) (r : Γ) (i : I Γ k)
    (hi : Integrable (fun p => transformed U F g (p,((x,r),i))) (ampMeasure (haar Γ) k)) :
    (∫ p, transformed U F g (p,((x,r),i)) ∂ampMeasure (haar Γ) k) =
      ∑' q : I Γ k, coeff U F x i q *
        ∫ v, character v (beta q.1 x.val) * g ((v,q.1 * r),q.2) ∂dx d := by
  let e := (MeasurableEquiv.prodAssoc : Input Γ k ≃ᵐ V d × I Γ k)
  have he : MeasurePreserving e (ampMeasure (haar Γ) k) (CoordinateBridge.labels Γ k) :=
    CoordinateBridge.associate
  let K (z : V d × I Γ k) := transformed U F g (e.symm z,((x,r),i))
  have hi' : Integrable K (CoordinateBridge.labels Γ k) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hi'' : (∫ p, transformed U F g (p,((x,r),i)) ∂ampMeasure (haar Γ) k) =
      ∫ z, K z ∂CoordinateBridge.labels Γ k :=
    ((he.symm e).integral_comp' (fun p => transformed U F g (p,((x,r),i)))).symm
  rw [hi'']
  letI : SFinite (volume : Measure (R407.RealMat d)) := inferInstance
  letI : SFinite (volume : Measure (V d)) :=
    (show SFinite (volume : Measure (R407.RealMat d)) from inferInstance)
  have hk : Integrable K ((volume : Measure (V d)).prod (Measure.count : Measure (I Γ k))) := hi'
  change (∫ z, K z ∂((volume : Measure (V d)).prod (Measure.count : Measure (I Γ k)))) = _
  rw [integral_prod_symm _ hk,integral_countable hk.integral_prod_right]
  let a : I Γ k ≃ I Γ k := (Equiv.mulRight r).prodCongr (Equiv.refl _)
  conv_lhs => rw [← a.tsum_eq]
  refine tsum_congr fun q => ?_
  have hm : (Measure.count : Measure (I Γ k)).real {a q} = 1 := by
    simp [measureReal_def]
  rw [hm,one_smul,dx_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  change g ((v,q.1 * r),q.2) * (matChar (-(invG (v,q.1 * r)).1) (dual (x,r)) *
      W U (F q.2) ((x,r * (q.1 * r)⁻¹),i)) =
    W U (F q.2) ((x,q.1⁻¹),i) * (character v (beta q.1 x.val) * g ((v,q.1 * r),q.2))
  rw [phase,mul_inv_cancel_right,mul_inv_rev,← mul_assoc r r⁻¹, mul_inv_cancel, one_mul]
  ring

/-- The physical formula for one compact input is equivalent to the pointwise
matrix formula for the Fourier transforms of the kernel columns. -/
theorem test_iff (hD : Domain Γ D) (hU : FourierCoordinates U)
    (F : Fin k → Hilbert (haar Γ) k)
    (hF : ∀ j, (F j : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j)
    (u w : Hilbert (haar Γ) k) (g : Input Γ k → ℂ)
    (hu : (u : Input Γ k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g)
    (hc : HasCompactSupport g) (hg : Continuous g) :
    (∀ᵐ z ∂ampMeasure (haar Γ) k, w z =
        ∑ j, ∫ y, f z.2 j y * g (mulG (invG y) z.1,j) ∂haar Γ) ↔
    (∀ᵐ y ∂base D Γ, ∀ i : I Γ k,
        ModelBridge.slice (W U w) y i =
          ∑' q : I Γ k, coeff U F y.1 i q * ModelBridge.slice (W U u) y q) := by
  have hb : Integrable (fun p => ‖g p‖ * ∑ j, ‖F j‖) (ampMeasure (haar Γ) k) :=
    (hg.integrable_of_hasCompactSupport hc).norm.mul_const _
  have hr := family_bound F g
  have hs (p : Input Γ k) : ‖W U (family F g p)‖ ≤ ‖g p‖ * ∑ j, ‖F j‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact hr p
  have h1 := WeakIntegral.sections hb hr (integrand_meas F hg) (integrand_eval F g)
  have h2 := WeakIntegral.sections hb hs (transformed_meas hD U F hg) (transformed_eval hD hU F g)
  have h3 := WeakIntegral.transport (W U) hb hr (integrand_meas F hg) (integrand_eval F g)
    (transformed_meas hD U F hg) (transformed_eval hD hU F g) w
  refine Iff.trans ?_ (h3.trans ?_)
  · constructor
    · intro h
      filter_upwards [h,h1] with z hz hi
      exact hz.trans (physical_formula F hF g z hi).symm
    · intro h
      filter_upwards [h,h1] with z hz hi
      exact hz.trans (physical_formula F hF g z hi)
  · have he : ∀ᵐ y ∂base D Γ, ∀ i : I Γ k,
        (∫ p, transformed U F g (p,(y,i)) ∂ampMeasure (haar Γ) k) =
        ∑' q : I Γ k, coeff U F y.1 i q * ModelBridge.slice (W U u) y q := by
      filter_upwards [sec_all h2, fourier_core hU u g hg hc hu] with y hi hcore
      intro i
      rw [spectral_formula U F g y.1 y.2 i (hi i)]
      exact tsum_congr fun q => by rw [hcore]
    constructor
    · intro h
      filter_upwards [sec_all h,he,slice_eval (W U w)] with y hy h' h''
      exact fun i => (h'' i).trans ((hy i).trans (h' i))
    · intro h
      have hall : ∀ᵐ y ∂base D Γ, ∀ i : I Γ k, W U w (y,i) =
          ∫ p, transformed U F g (p,(y,i)) ∂ampMeasure (haar Γ) k := by
        filter_upwards [h,he,slice_eval (W U w)] with y hy h' h''
        exact fun i => (h'' i).symm.trans ((hy i).trans (h' i).symm)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with z hz
      exact hz z.2

/-- On the regrouped coordinates the column condition means equality of
the raw coefficients with the bounded field entries. -/
lemma coeff_iff (U : OrbitUnitary Γ D k) (F : Fin k → Hilbert (haar Γ) k)
    (B : D → FiberOp Γ k) :
    (∀ j, (U (F j) : (D × Γ × Γ) × Fin k → ℂ) =ᵐ[ampMeasure (orbitMeasure Γ D) k]
      spectralColumn B j) ↔
    (∀ᵐ x ∂onSet D, ∀ i q : I Γ k, coeff U F x i q = entry (B x) i q) := by
  have h (j : Fin k) : ∀ᵐ x ∂onSet D, ∀ r : Γ, ∀ i : I Γ k,
      W U (F j) ((x,r),i) = U (F j) ((x,i.1,r),i.2) := by
    apply base_all (P := fun y => ∀ i : I Γ k, W U (F j) (y,i) = U (F j) ((y.1,i.1,y.2),i.2))
    filter_upwards [slice_eval (W U (F j)),W_eval U (F j)] with y hy h'
    exact fun i => (hy i).symm.trans (h' i)
  constructor
  · intro hc
    filter_upwards [ae_all_iff.mpr h,ae_all_iff.mpr (fun j => TraceBridge.orbit_all (hc j))]
      with x hx hx'
    intro i q
    unfold coeff
    rw [hx q.2 q.1⁻¹ i,hx' q.2 i.1 q.1⁻¹ i.2]
    simp [spectralColumn]
  · intro hc j
    apply orbit_of_all
    filter_upwards [hc,h j] with x hx h'
    intro t r i
    have he := hx (t,i) (r⁻¹,j)
    simpa only [coeff,inv_inv,h',spectralColumn] using he

/-- Restrict a compact test to one group and matrix label. At multiplicity
one its Fourier vector is supported on just the corresponding input row. -/
lemma isolate (hU : FourierCoordinates U) (u : Hilbert (haar Γ) k)
    (g : Input Γ k → ℂ) (hu : (u : Input Γ k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g)
    (hc : HasCompactSupport g) (hg : Continuous g) (q : I Γ k) :
    ∃ (v : Hilbert (haar Γ) k) (a : Input Γ k → ℂ),
      (v : Input Γ k → ℂ) =ᵐ[ampMeasure (haar Γ) k] a ∧
      HasCompactSupport a ∧ Continuous a ∧
      ∀ᵐ x ∂onSet D, ∀ l : I Γ k, ModelBridge.slice (W U v) (x,1) l =
        if l = q then U u ((x,q.1,1),q.2) else 0 := by
  let b : I Γ k → ℂ := fun l => if l = q then 1 else 0
  let a : Input Γ k → ℂ := fun z => g z * b (z.1.2,z.2)
  have hac : HasCompactSupport a :=
    hc.mul_right (f' := fun z => b (z.1.2,z.2))
  have ha : Continuous a := hg.mul ((continuous_of_discreteTopology (f := b)).comp
    (continuous_fst.snd.prodMk continuous_snd))
  have hm : MemLp a 2 (ampMeasure (haar Γ) k) := ha.memLp_of_hasCompactSupport hac
  let v := hm.toLp a
  have hv : (v : Input Γ k → ℂ) =ᵐ[ampMeasure (haar Γ) k] a := hm.coeFn_toLp
  refine ⟨v,a,hv,hac,ha,?_⟩
  filter_upwards [base_all (fourier_core hU v a ha hac hv),
    TraceBridge.orbit_all (hU u g hg hc hu)] with x hx hx'
  intro l
  rw [hx 1 l]
  by_cases hl : l = q
  · subst l
    rw [if_pos rfl,hx' q.1 1 q.2]
    simp [a,b]
  · rw [if_neg hl]
    simp [a,b,hl]

/-- Compare the two action formulas on single-label compact inputs before
taking any limit. No convergence assumption on the raw coefficient series
for general input vectors is used. -/
lemma compact_agreement (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hf : ∀ i j, MemLp (f i j) 2 (haar Γ))
    (hconv : Convolution (ambient Γ) f A)
    (F : Fin k → Hilbert (haar Γ) k)
    (hF : ∀ j, (F j : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j)
    (u : Hilbert (haar Γ) k) (g : Input Γ k → ℂ)
    (hu : (u : Input Γ k → ℂ) =ᵐ[ampMeasure (haar Γ) k] g)
    (hc : HasCompactSupport g) (hg : Continuous g) (i q : I Γ k) :
    ∀ᵐ x ∂onSet D, coeff U F x i q * U u ((x,q.1,1),q.2) =
      entry (B x) i q * U u ((x,q.1,1),q.2) := by
  obtain ⟨v,a,hv,hac,ha',his⟩ := isolate hU u g hu hc hg q
  have ht := (test_iff hD hU F hF v (A v) a hv hac ha').mp
    ((convolution_iff_compact hf A).mp hconv v a hv hac ha')
  have hr := RepresentedCalculus.action_iff.mp ha v
  filter_upwards [base_all ht,base_all hr,his] with x hx hx' hq
  have h (r : I Γ k → ℂ) :
      (∑' l : I Γ k, r l * ModelBridge.slice (W U v) (x,1) l) =
        r q * U u ((x,q.1,1),q.2) := by
    rw [tsum_eq_single q]
    · rw [hq,if_pos rfl]
    · intro l hl
      rw [hq,if_neg hl,mul_zero]
  have he := hx 1 i
  rw [hx' 1,row] at he
  have hleft := h (fun l => entry (B x) i l)
  have hright := h (coeff U F x i)
  rw [hleft,hright] at he
  exact he.symm

/-- Compact tests recover all entries by approximation of localized basis
vectors. Only scalar coordinates are passed to an almost-everywhere limit. -/
lemma recover_coeff (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hf : ∀ i j, MemLp (f i j) 2 (haar Γ))
    (hconv : Convolution (ambient Γ) f A)
    (F : Fin k → Hilbert (haar Γ) k)
    (hF : ∀ j, (F j : G Γ × Fin k → ℂ) =ᵐ[ampMeasure (haar Γ) k] physicalColumn f j) :
    ∀ᵐ x ∂onSet D, ∀ i q : I Γ k, coeff U F x i q = entry (B x) i q := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => ?_
  have h (n : ℕ) : ∀ᵐ x ∂onSet D, x ∈ spanningSets (onSet D) n →
      coeff U F x i q = entry (B x) i q := by
    obtain ⟨u,hu⟩ := TraceBridge.localized_vector U q n
    obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (dense_compact u)
    have he (m : ℕ) : ∀ᵐ x ∂onSet D, coeff U F x i q * U (v m) ((x,q.1,1),q.2) =
        entry (B x) i q * U (v m) ((x,q.1,1),q.2) := by
      obtain ⟨g,hg,hc,hg'⟩ := hv m
      exact compact_agreement hD hU ha hf hconv F hF _ g hg hc hg' i q
    have ht : Tendsto (fun m => U (v m)) atTop (𝓝 (U u)) := (U.continuous.tendsto u).comp hlim
    obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    filter_upwards [TraceBridge.orbit_all hφ,hu,ae_all_iff.mpr he] with x hx hxu hxe
    intro hxmem
    have hl := hx q.1 1 q.2
    rw [hxu hxmem q,if_pos rfl] at hl
    have h₁ := hl.const_mul (coeff U F x i q)
    have h₂ := hl.const_mul (entry (B x) i q)
    simpa only [mul_one] using
      tendsto_nhds_unique_of_forall h₁ h₂ (fun m => hxe (φ m))
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx _ (mem_spanningSetsIndex (onSet D) x)

/-- The physical L² convolution predicate and the Fourier column predicate
are equivalent for the very same represented bounded operator. -/
theorem convolution_iff_columns (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (f : Kernels (G Γ) k) :
    ((∀ i j, MemLp (f i j) 2 (haar Γ)) ∧ Convolution (ambient Γ) f A) ↔
      ColumnTransform U f B := by
  constructor
  · rintro ⟨hf,hconv⟩
    obtain ⟨F,hF⟩ := assemble_columns hf
    have hc := (coeff_iff U F B).mpr (recover_coeff hD hU ha hf hconv F hF)
    exact fun j => ⟨F j,hF j,hc j⟩
  · intro hc
    refine ⟨hc.memLp,(convolution_iff_compact hc.memLp A).mpr ?_⟩
    unfold ColumnTransform at hc
    choose F hF hF' using hc
    have he := (coeff_iff U F B).mp hF'
    intro u g hu hs hg
    apply (test_iff hD hU F hF u (A u) g hu hs hg).mpr
    filter_upwards [RepresentedCalculus.action_iff.mp ha u,Measure.quasiMeasurePreserving_fst.ae he]
      with y hy hx
    intro i
    rw [hy,row]
    exact tsum_congr fun q => by rw [hx i q]

/-- A represented bounded operator has an L² convolution kernel exactly when
its field has finite integrated Hilbert–Schmidt energy. -/
theorem has_kernel_iff (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hb : BoundedField D B) :
    (∃ f : Kernels (G Γ) k, (∀ i j, MemLp (f i j) 2 (haar Γ)) ∧
      Convolution (ambient Γ) f A) ↔ hsEnergy B < ⊤ := by
  rw [← columns_iff U hb]
  exact exists_congr (convolution_iff_columns hD hU ha)

/-- Every admissible physical kernel realizes the exact Hilbert–Schmidt
energy of its represented field. The equality uses unnormalized counting measure. -/
theorem kernel_energy (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hb : BoundedField D B)
    (hf : ∀ i j, MemLp (f i j) 2 (haar Γ)) (hc : Convolution (ambient Γ) f A) :
    (∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2) = hsEnergy B :=
  ((convolution_iff_columns hD hU ha f).mp ⟨hf,hc⟩).energy hb

/-- The full Plancherel weight equals the integral of the field trace.
Equality of the admissible kernel sets also handles an empty infimum. -/
theorem trace_eq (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hb : BoundedField D B) (hp : A.IsPositive) :
    plancherel (ambient Γ) A = ∫⁻ x, traceFiber (B x) ∂onSet D := by
  rw [← RepresentedCalculus.positive_coordinate_weight ha hb hp]
  unfold plancherel
  apply iInf_congr
  intro g
  have he := convolution_iff_columns hD hU (RepresentedCalculus.root ha hb hp) g
  exact congrArg (fun P : Prop => ⨅ _ : P, ∑ i, ∑ j, (eLpNorm (g i j) 2 (haar Γ)) ^ 2)
    (propext he)

/-- The infinite value is attained on both sides precisely when the positive
square root has no L² convolution kernel. -/
theorem trace_top (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hb : BoundedField D B) (hp : A.IsPositive) :
    (∫⁻ x, traceFiber (B x) ∂onSet D) = ⊤ ↔
      ¬ ∃ g : Kernels (G Γ) k, (∀ i j, MemLp (g i j) 2 (haar Γ)) ∧
        Convolution (ambient Γ) g (positiveRoot A) := by
  rw [← trace_eq hD hU ha hb hp,weight_top_iff]

/-- The tracial and integrated Schatten norms agree without a finiteness assumption. -/
theorem norm_eq (hD : Domain Γ D) (hU : FourierCoordinates U)
    (ha : Represents U A B) (hb : BoundedField D B) (p : ℝ) (hp : 1 ≤ p) :
    lp (ambient Γ) p A = fieldNorm D p B := by
  have hp' := zero_lt_one.trans_le hp
  have hpos : (modulusPower A p).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  unfold PalomarR407.lp fieldNorm
  rw [trace_eq hD hU (RepresentedCalculus.power ha hb hp') (field_power hb hp') hpos] <;> rfl

/-- The bounded correspondence and the extended trace identities hold for
any one unitary satisfying the prescribed Fourier integral on the compact core. -/
theorem model (hD : Domain Γ D) (hU : FourierCoordinates U) : TraceModel U := by
  obtain ⟨h₁,h₂⟩ := bounded_correspondence (inferInstance : DiscreteTopology Γ) hD hU
  refine ⟨hU,h₁,h₂,?_⟩
  intro A F _ hF ha
  exact ⟨trace_eq hD hU ha hF,norm_eq hD hU ha hF⟩

end ConvolutionTransport

/-- Proposition 3.1. Every positive matrix amplification of the orbit isomorphism
preserves the Plancherel trace and identifies the complete Lᵖ spaces isometrically
for each finite real p at least one. -/
theorem trace_identification (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (D : Set (V d)) (hD : Domain Γ D) (k : ℕ) (hk : 1 ≤ k) :
    ∃ U : OrbitUnitary Γ D k, TraceModel U ∧ ∀ p : ℝ, 1 ≤ p → CompleteIsometry U p := by
  letI : DiscreteTopology Γ := hdisc
  letI : BorelSpace (SL d) := ⟨rfl⟩
  letI : Countable Γ := subgroupCountable_of_discrete Γ
  letI : SigmaFinite (onSet D) := hD.2.2.2.1
  obtain ⟨U,hU⟩ := fourier_coordinates_exists hdisc hD k hk
  have hm := ConvolutionTransport.model hD hU
  exact ⟨U,hm,TraceBridge.complete hm⟩


/- Insert after GraphKernels and ModelBridge in PalomarR407. -/

end PalomarR407
