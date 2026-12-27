module

public import Solution.Model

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

namespace JointScalar
open R407 R493 Set
open scoped SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

variable {n : ℕ} {q r : ℝ≥0∞}

abbrev L (n : ℕ) (q : ℝ≥0∞) := Lp ℂ q (volume : Measure (DVec n))
abbrev S (n : ℕ) := 𝓢(DVec n, ℂ)

def cutoff (n m : ℕ) : ContDiffBump (0 : DVec n) :=
  ⟨(m:ℝ)+1, (m:ℝ)+2, by positivity, by linarith⟩

lemma cutoff_eventually (x : DVec n) : ∀ᶠ m in atTop, cutoff n m x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with m hm
  apply (cutoff n m).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ≤ (m : ℝ) + 1
  linarith [show (N : ℝ) ≤ m by exact_mod_cast hm]

def gap (q r : ℝ≥0∞) : ℝ≥0∞ := (q⁻¹ - r⁻¹)⁻¹

lemma gap_ge_one (q r : ℝ≥0∞) [Fact (1 ≤ q)] : 1 ≤ gap q r := by
  rw [gap, ← ENNReal.inv_le_inv, inv_inv]
  exact tsub_le_self.trans (ENNReal.inv_le_inv.mpr (Fact.out : 1 ≤ q))

lemma gap_holder (h : q ≤ r) : ENNReal.HolderTriple (gap q r) r q :=
  ⟨by rw [gap, inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr h)]⟩

variable [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- Multiplication by any one fixed cutoff is continuous from the larger
exponent into the smaller, also when both exponents are equal. -/
def crop (h : q ≤ r) (n m : ℕ) : L n r →L[ℝ] L n q := by
  letI := gap_holder h
  letI : Fact (1 ≤ gap q r) := ⟨gap_ge_one q r⟩
  let b := cutoff n m
  let B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hb : MemLp b (gap q r) volume := b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  exact B.holderL volume (gap q r) r q (hb.toLp b)

lemma crop_ae (h : q ≤ r) (m : ℕ) (u : L n r) :
    (crop h n m u : DInput n) =ᵐ[volume] fun x => cutoff n m x • u x := by
  letI := gap_holder h
  letI : Fact (1 ≤ gap q r) := ⟨gap_ge_one q r⟩
  let b := cutoff n m
  let B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hb : MemLp b (gap q r) volume := b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have he := B.coeFn_holder (r := q) (hb.toLp b) u
  refine he.trans ?_
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx]
  rfl

def cropSchwartz (m : ℕ) (g : S n) : S n :=
  ((cutoff n m).hasCompactSupport.smul_right (f' := (g : DInput n))).toSchwartzMap
    ((cutoff n m).contDiff.smul g.smooth')

lemma crop_schwartz (h : q ≤ r) (m : ℕ) (g : S n) :
    crop h n m (g.toLp r volume) =
      (cropSchwartz m g).toLp q volume := by
  have hq : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hr : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  let F : S n := cropSchwartz m g
  apply Lp.ext
  refine (crop_ae h m _).trans (EventuallyEq.trans ?_ (F.coeFn_toLp hq volume).symm)
  filter_upwards [g.coeFn_toLp hr volume] with x hx
  change cutoff n m x • g.toLp r volume x = _
  rw [hx]
  rfl

lemma crop_tendsto (h : q ≤ r) (hq : q ≠ ⊤) (u : L n r)
    (v : L n q) (he : (u : DInput n) =ᵐ[volume] v) :
    Tendsto (fun m => crop h n m u) atTop (𝓝 v) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hp := ENNReal.toReal_pos hq0 hq
  let a (m : ℕ) (x : DVec n) := cutoff n m x • v x - v x
  have hm (m) : Measurable (a m) :=
    ((cutoff n m).continuous.measurable.smul (Lp.stronglyMeasurable v).measurable).sub
      (Lp.stronglyMeasurable v).measurable
  have ha (m) : (⇑(crop h n m u) - ⇑v : DInput n) =ᵐ[volume] a m := by
    filter_upwards [crop_ae h m u, he] with x hx hx'
    simp only [Pi.sub_apply, hx, hx', a]
  have hb (m) : (fun x => ‖a m x‖ₑ ^ q.toReal) ≤ᵐ[volume] (fun x => ‖v x‖ₑ ^ q.toReal) := by
    apply Eventually.of_forall
    intro x
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have ht : a m x = (cutoff n m x - 1) • v x := by rw [sub_smul, one_smul] <;> rfl
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (cutoff n m).le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(cutoff n m).nonneg' x])
  have hl : ∀ᵐ x ∂(volume : Measure (DVec n)),
      Tendsto (fun m => ‖a m x‖ₑ ^ q.toReal) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually x] with m hm'
    simp [a, hm', ENNReal.zero_rpow_of_pos hp]
  have hI : Tendsto (fun m => ∫⁻ x, ‖a m x‖ₑ ^ q.toReal) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence _
      (fun m => (hm m).enorm.pow_const q.toReal) hb
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq (Lp.eLpNorm_lt_top v)).ne hl
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hnorm (m) : eLpNorm (⇑(crop h n m u) - ⇑v) q volume =
      (∫⁻ x, ‖a m x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
    rw [eLpNorm_congr_ae (ha m), eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq
      (hm m).aestronglyMeasurable]
  simp_rw [hnorm]
  have ht := (ENNReal.continuous_rpow_const (y := 1/q.toReal)).continuousAt.tendsto.comp hI
  rw [ENNReal.zero_rpow_of_pos (show 0 < 1 / q.toReal by positivity)] at ht
  exact ht

def frequencyPair (q : ℝ≥0∞) (g : S n) : L n 2 × L n q :=
  ((𝓕 g : S n).toLp 2 volume, (𝓕 g : S n).toLp q volume)

def physicalTests (n : ℕ) (q : ℝ≥0∞) : Set (L n 2 × L n q) :=
  frequencyPair q '' {g : S n | HasCompactSupport (g : DInput n)}

lemma schwartz_pair (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : S n) :
    (g.toLp 2 volume, g.toLp q volume) ∈ closure (physicalTests n q) := by
  have hc : Continuous (frequencyPair (n := n) q) :=
    (SchwartzMap.continuous_toLp.prodMk SchwartzMap.continuous_toLp).comp
      (SchwartzMap.fourierTransformCLM ℂ (V := DVec n) (E := ℂ)).continuous
  have h := mem_closure_image hc.continuousAt (SchwartzMap.dense_hasCompactSupport (𝓕⁻ g))
  change frequencyPair q (𝓕⁻ g) ∈ closure (physicalTests n q) at h
  simpa only [frequencyPair, FourierTransform.fourier_fourierInv_eq] using h

/-- A single sequence of compactly supported smooth physical inputs suffices
for both frequency norms. No compact support of the target is required. -/
lemma joint (hq : q ≠ ⊤) (u : L n 2) (v : L n q)
    (he : (u : DInput n) =ᵐ[volume] v) :
    (u,v) ∈ closure (physicalTests n q) := by
  let r := max 2 q
  have h₂ : 2 ≤ r := le_max_left _ _
  have hq' : q ≤ r := le_max_right _ _
  have hr : r ≠ ⊤ := (max_lt (by norm_num) (lt_top_iff_ne_top.mpr hq)).ne
  letI : Fact (1 ≤ r) := ⟨(Fact.out : 1 ≤ q).trans hq'⟩
  have hu : MemLp (u : DInput n) r volume := by
    rcases le_total (2 : ℝ≥0∞) q with h | h
    · simp only [r, max_eq_right h]
      exact (Lp.memLp v).ae_eq he.symm
    · simp only [r, max_eq_left h]
      exact Lp.memLp u
  let w := hu.toLp (u : DInput n)
  have hlim := (crop_tendsto h₂ (by norm_num) w u hu.coeFn_toLp).prodMk_nhds
    (crop_tendsto hq' hq w v (hu.coeFn_toLp.trans he))
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun m => ?_)
  let A := (crop h₂ n m).prod (crop hq' n m)
  have hD : DenseRange (SchwartzMap.toLpCLM ℝ ℂ r (volume : Measure (DVec n))) :=
    SchwartzMap.denseRange_toLpCLM hr
  refine hD.induction_on (p := fun z => A z ∈ closure (physicalTests n q)) w
    (isClosed_closure.preimage A.continuous) ?_
  intro g
  change (crop h₂ n m (g.toLp r volume), crop hq' n m (g.toLp r volume)) ∈ _
  rw [crop_schwartz, crop_schwartz]
  exact schwartz_pair q _

abbrev MatLp (d : ℕ) (q : ℝ≥0∞) := Lp ℂ q (volume : Measure (RealMat d))

/-- The first component is physical and the second is its Fourier transform.
These are actual representatives in the two specified Lp spaces. -/
def matrixTests (d : ℕ) (q : ℝ≥0∞) : Set (MatL2 d × MatLp d q) :=
  {z | (∃ g : RealMat d → ℂ, Continuous g ∧ HasCompactSupport g ∧
     (z.1 : RealMat d → ℂ) =ᵐ[volume] g) ∧
     (matFourierL2 d z.1 : RealMat d → ℂ) =ᵐ[volume] z.2}

lemma matrix_joint (hq : q ≠ ⊤) (u : MatL2 d) (v : MatLp d q)
    (he : (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] v) :
    (u,v) ∈ closure (matrixTests d q) := by
  let e := matEuclideanMeas d
  have hp : MeasurePreserving e volume volume := matEuclidean_measurePreserving d
  let E := Lp.compMeasurePreservingₗᵢ ℂ e hp (E := ℂ) (p := q)
  let v' := Lp.compMeasurePreserving e.symm (hp.symm e) v
  have hv : (v' : DInput (d*d)) =ᵐ[volume] v ∘ e.symm :=
    Lp.coeFn_compMeasurePreserving v (hp.symm e)
  have hv' : E v' = v := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v' hp).trans ?_
    filter_upwards [hp.quasiMeasurePreserving.ae hv] with x hx
    change v' (e x) = v (e.symm (e x)) at hx
    simpa using hx
  let w := (matPullbackL2 d).symm (matFourierL2 d u)
  have hw : (w : DInput (d*d)) =ᵐ[volume] v' := by
    have h := lpPullbackEquiv_ae e hp w
    change (matPullbackL2 d w : RealMat d → ℂ) =ᵐ[volume] _ at h
    have heq : matPullbackL2 d w = matFourierL2 d u :=
      (matPullbackL2 d).apply_symm_apply _
    rw [heq] at h
    refine EventuallyEq.trans ?_ hv.symm
    filter_upwards [(hp.symm e).quasiMeasurePreserving.ae (h.symm.trans he)] with y hy
    change w (e (e.symm y)) = v (e.symm y) at hy
    simpa using hy
  let A : L (d*d) 2 × L (d*d) q → MatL2 d × MatLp d q :=
    fun z => ((matFourierL2 d).symm (matPullbackL2 d z.1), E z.2)
  have hA : Continuous A :=
    ((matFourierL2 d).symm.continuous.comp
      ((matPullbackL2 d).continuous.comp continuous_fst)).prodMk (E.continuous.comp continuous_snd)
  have hsub : A '' physicalTests (d*d) q ⊆ matrixTests d q := by
    rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
    let f := (𝓕 g : S (d*d))
    let H := (matEuclidean d).toContinuousLinearEquiv.toHomeomorph
    have hf : (matFourierL2 d).symm (matPullbackL2 d (f.toLp 2 volume)) =
        matSchwartzEmbed g := by
      apply (matFourierL2 d).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      unfold matFourierL2 matSchwartzEmbed
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
        actualFourierL2_on_schwartz] <;> rfl
    constructor
    · refine ⟨(g : DInput (d*d)) ∘ H, g.continuous.comp H.continuous,
        hg.comp_homeomorph H, ?_⟩
      change ((matFourierL2 d).symm (matPullbackL2 d (f.toLp 2 volume)) :
        RealMat d → ℂ) =ᵐ[volume] _
      rw [hf]
      exact (lpPullbackEquiv_ae e hp (g.toLp 2 volume)).trans
        (hp.quasiMeasurePreserving.ae (g.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume))
    · change (matFourierL2 d ((matFourierL2 d).symm (matPullbackL2 d (f.toLp 2 volume))) :
        RealMat d → ℂ) =ᵐ[volume] E (f.toLp q volume)
      rw [LinearIsometryEquiv.apply_symm_apply]
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
      have h2 := f.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume
      refine (lpPullbackEquiv_ae e hp (f.toLp 2 volume)).trans ?_
      have heq : ((f.toLp 2 volume : L (d*d) 2) : DVec (d*d) → ℂ) =ᵐ[volume]
          ((f.toLp q volume : L (d*d) q) : DVec (d*d) → ℂ) :=
        h2.trans (f.coeFn_toLp hq0 volume).symm
      have hPull := hp.quasiMeasurePreserving.ae heq
      have hLast := Lp.coeFn_compMeasurePreserving (f.toLp q volume) hp
      filter_upwards [hPull,hLast] with x hx hx'
      exact hx.trans hx'.symm
  have h := closure_mono hsub (mem_closure_image hA.continuousAt (joint hq w v' hw))
  simpa only [A, w, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
    hv'] using h

end JointScalar

/- Only needs the imports of Bridge.lean. -/
namespace GraphBudget
open Set R407
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

section Graph
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def Functional (R : Submodule ℂ (H × E)) : Prop :=
  ∀ f x y, (f,x) ∈ R → (f,y) ∈ R → x = y

/-- The output is required to lie in the original closed graph R. The set
of inputs K can be smaller, for example those with continuous compact support. -/
def Budget (R K : Submodule ℂ (H × E)) (M : H →L[ℂ] H) (B : ℝ) : Prop :=
  ∀ z ∈ K, ∃ y, (M z.1, y) ∈ R ∧ ‖y‖ ≤ B * ‖z.2‖

variable {R K : Submodule ℂ (H × E)} {M : H →L[ℂ] H} {B : ℝ}

lemma restrict (h : Budget R K M B) {J : Submodule ℂ (H × E)} (hJ : J ≤ K) :
    Budget R J M B := fun z hz => h z (hJ hz)

/-- Joint approximation transfers every finite budget without a loss. The
output Cauchy estimate uses tests on differences. Closedness of R identifies
the limit with the physical product. -/
lemma close (hR : IsClosed (R : Set (H × E))) (hF : Functional R) (hB : 0 ≤ B)
    (h : Budget R K M B) : Budget R K.topologicalClosure M B := by
  intro z hz
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (show z ∈ closure (K : Set (H × E)) from hz)
  choose v hv hb using fun n => h (a n) (ha n)
  have hd (m n : ℕ) : dist (v m) (v n) ≤ B * dist (a m).2 (a n).2 := by
    obtain ⟨w,hw,hb'⟩ := h (a m - a n) (K.sub_mem (ha m) (ha n))
    have he : (M (a m - a n).1, v m - v n) ∈ R := by
      change (M ((a m).1 - (a n).1), v m - v n) ∈ R
      rw [map_sub]
      exact R.sub_mem (hv m) (hv n)
    rw [dist_eq_norm,dist_eq_norm,hF _ _ _ he hw]
    exact hb'
  have hc : CauchySeq v := by
    obtain ⟨b,hn,hb',hl⟩ := cauchySeq_iff_le_tendsto_0.mp ((continuous_snd.tendsto _).comp ht).cauchySeq
    refine cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun n => B * b n, fun n => mul_nonneg hB (hn n), ?_, ?_⟩
    · intro m n N hm hn'
      exact (hd m n).trans (mul_le_mul_of_nonneg_left (hb' m n N hm hn') hB)
    · simpa using hl.const_mul B
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨w,hR.mem_of_tendsto (((M.continuous.tendsto _).comp ((continuous_fst.tendsto _).comp ht)).prodMk_nhds hw)
    (Eventually.of_forall hv),le_of_tendsto_of_tendsto hw.norm (((continuous_snd.tendsto _).comp ht).norm.const_mul B)
      (Eventually.of_forall hb)⟩

/-- The bound on the full graph induces a unique continuous map on the
trace completion, using just the density of the second projection. -/
lemma extend (hF : Functional R) (hB : 0 ≤ B) (h : Budget R R M B)
    (hd : DenseRange (fun z : R => z.val.2)) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ B ∧ ∀ z ∈ R, (M z.1, T z.2) ∈ R := by
  choose v hv hb using fun z : R => h z.val z.property
  let L : R →ₗ[ℂ] E := {
    toFun := v
    map_add' := by
      intro x y
      apply hF _ _ _ (hv (x+y))
      change (M (x.val.1 + y.val.1), v x + v y) ∈ R
      rw [map_add]
      exact R.add_mem (hv x) (hv y)
    map_smul' := by
      intro c x
      apply hF _ _ _ (hv (c • x))
      change (M (c • x.val.1), c • v x) ∈ R
      rw [map_smul]
      exact R.smul_mem c (hv x) }
  let e : R →ₗ[ℂ] E := (LinearMap.snd ℂ H E).comp R.subtype
  have hD : DenseRange e := hd
  have hL : ∀ x, ‖L x‖ ≤ B * ‖e x‖ := hb
  refine ⟨L.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hD hB hL, ?_⟩
  intro z hz
  let x : R := ⟨z,hz⟩
  change (M x.val.1, L.extendOfNorm e (e x)) ∈ R
  rw [LinearMap.extendOfNorm_eq hD ⟨B,hL⟩]
  exact hv x

variable {Q : Type*} [AddCommGroup Q] [Module ℂ Q]

/-- The graph of the old simple core is defined by simultaneous closure.
No extra extension or closability assumption is needed. -/
lemma closure_budget_iff (P : Q →ₗ[ℂ] H × E)
    (hF : Functional (LinearMap.range P).topologicalClosure)
    (hd : DenseRange (fun a => (P a).2)) (hB : 0 ≤ B) :
    Budget (LinearMap.range P).topologicalClosure (LinearMap.range P).topologicalClosure M B ↔
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ B ∧ ∀ a, (M (P a).1, T (P a).2) ∈
      (LinearMap.range P).topologicalClosure := by
  let G := (LinearMap.range P).topologicalClosure
  have hp (a : Q) : P a ∈ G := Submodule.le_topologicalClosure _ ⟨a,rfl⟩
  constructor
  · intro h
    have hD : DenseRange (fun z : G => z.val.2) := by
      intro x
      exact closure_mono (show range (fun a => (P a).2) ⊆ range (fun z : G => z.val.2) from
        by rintro _ ⟨a,rfl⟩; exact ⟨⟨P a,hp a⟩,rfl⟩) (hd x)
    obtain ⟨T,hT,hmap⟩ := extend hF hB h hD
    exact ⟨T,hT,fun a => hmap _ (hp a)⟩
  · rintro ⟨T,hT,hmap⟩
    apply close (K := LinearMap.range P) (Submodule.isClosed_topologicalClosure _) hF hB
    rintro _ ⟨a,rfl⟩
    exact ⟨_,hmap a,(T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))⟩

end Graph

section Physical
variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  {K : Type*} [Group K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [TopologicalSpace K] [DiscreteTopology K] [BorelSpace K]
  (ρ : Γ →* SL d) (D : Set (RealMat d)) (hD : MeasurableSet D)
  (hDX : D ⊆ nonsingular d)
  (hU : ∀ x ∈ nonsingular d, ∃! z : D × Γ, realDualAct ρ z.2 z.1.val = x)
  (hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
    ∫⁻ ξ, h ξ ∂volume = ∫⁻ x in D, ∑' g : Γ, h (realDualAct ρ g x) ∂volume)
  (e : D × Γ ≃ᵐ nonsingular d) (he : ∀ z : D × Γ, (e z).val = realDualAct ρ z.2 z.1.val)
  (p : ℝ) [Fact (1 ≤ p)]
  (M : RealMat d × Γ → ℂ) (hM : Measurable M) {C : ℝ} (hC : ∀ z, ‖M z‖ ≤ C)

section PhysicalBudgetTransport
attribute [local irreducible] actualHaarCoreMap actualTraceSimpleCompletionMap haarGeneralMul ampHaarCoreMap ampPhysicalMul finiteSimpleSubmodule
set_option diagnostics true in
include hDX hU in
lemma ordinary (B : ℝ) (hB : 0 ≤ B) :
    let R := actualCommonHaarTrace D hD ρ e he hdis p
    Budget R R (haarGeneralMul ρ M hM hC) B ↔
      ∃ T : ActualTraceLpCompletion (Γ := Γ) D hD p →L[ℂ] ActualTraceLpCompletion (Γ := Γ) D hD p,
        ‖T‖ ≤ B ∧ IsActualFourierExtension D hD ρ hdis e he p M hM hC T := by
  trace "ordinary: unfold"
  dsimp only
  unfold actualCommonHaarTrace IsActualFourierExtension
  let P := actualHaarTraceSimplePair D hD ρ e he hdis p
  trace "budget: functional"
  have hF : Functional (LinearMap.range P).topologicalClosure :=
    actualCommonHaarTrace_functional D hD p ρ hDX hU hdis e he
  trace "budget: dense"
  have hd : DenseRange (fun q => (P q).2) :=
    actualTraceSimpleCompletionMap_denseRange (Γ := Γ) D hD p
  trace "budget: abstract transport"
  have h := closure_budget_iff
    (H := HaarHilbert (actualHaar ρ))
    (E := ActualTraceLpCompletion (Γ := Γ) D hD p)
    (Q := FiniteCoreSimple (Γ := Γ) D)
    (M := haarGeneralMul ρ M hM hC) (B := B) P hF hd hB
  trace "budget: final"
  simpa only [P, actualCommonHaarTrace, actualHaarTraceSimplePair, LinearMap.prod_apply, Function.prod_apply] using h

set_option diagnostics true in
include hDX hU in
lemma amplified (B : ℝ) (hB : 0 ≤ B) :
    let R := ampActualCommonGraph (K := K) D hD ρ hdis e he p
    Budget R R (ampPhysicalMul ρ M hM hC) B ↔
      ∃ T : ActualTraceLpCompletion (Γ := Γ × K) D hD p →L[ℂ]
          ActualTraceLpCompletion (Γ := Γ × K) D hD p,
        ‖T‖ ≤ B ∧ IsAmpActualFourierExtension (K := K) D hD ρ hdis e he p M hM hC T := by
  trace "amplified: unfold"
  dsimp only
  unfold ampActualCommonGraph IsAmpActualFourierExtension
  let P := ampActualHaarTracePair (K := K) D hD ρ hdis e he p
  trace "budget: functional"
  have hF : Functional (LinearMap.range P).topologicalClosure :=
    ampCommonGraph_functional (K := K) D hD p ρ hDX hU hdis e he
  trace "budget: dense"
  have hd : DenseRange (fun q => (P q).2) :=
    actualTraceSimpleCompletionMap_denseRange (Γ := Γ × K) D hD p
  trace "budget: abstract transport"
  have h := closure_budget_iff
    (H := AmpPhysicalHaar ρ K)
    (E := ActualTraceLpCompletion (Γ := Γ × K) D hD p)
    (Q := FiniteCoreSimple (Γ := Γ × K) D)
    (M := ampPhysicalMul ρ M hM hC) (B := B) P hF hd hB
  trace "budget: final"
  simpa only [P, ampActualCommonGraph, ampActualHaarTracePair, LinearMap.prod_apply, Function.prod_apply] using h

end PhysicalBudgetTransport

/-- Physical continuity and support are properties of an L² representative,
not of the arbitrary function selected by Lp.coeFn. -/
def compactHaar : Submodule ℂ (HaarHilbert (actualHaar ρ)) where
  carrier := {f | ∃ a : RealMat d × Γ → ℂ, Continuous a ∧ HasCompactSupport a ∧
    (actualHaarToProduct ρ f : RealMat d × Γ → ℂ) =ᵐ[volume.prod Measure.count] a}
  zero_mem' := by
    refine ⟨0,continuous_const,HasCompactSupport.zero,?_⟩
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 _
  add_mem' := by
    rintro x y ⟨f,hf,hcf,he⟩ ⟨g,hg,hcg,he'⟩
    refine ⟨f+g,hf.add hg,hcf.add hcg,?_⟩
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (he.add he')
  smul_mem' := by
    rintro c x ⟨f,hf,hcf,he⟩
    refine ⟨c • f,continuous_const.smul hf,hcf.smul_left (f := fun _ => c),?_⟩
    rw [map_smul]
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [he] with z hz
    exact congrArg (c • ·) hz

def compactAmp : Submodule ℂ (AmpPhysicalHaar ρ K) where
  carrier := {f | ∀ i j, f i j ∈ compactHaar ρ}
  zero_mem' := fun _ _ => (compactHaar ρ).zero_mem
  add_mem' := fun hx hy i j => (compactHaar ρ).add_mem (hx i j) (hy i j)
  smul_mem' := fun c _ hx i j => (compactHaar ρ).smul_mem c (hx i j)

def compactOrdinaryGraph :=
  (actualCommonHaarTrace D hD ρ e he hdis p) ⊓
    (compactHaar ρ).comap (LinearMap.fst ℂ _ _)

def compactAmpGraph :=
  (ampActualCommonGraph (K := K) D hD ρ hdis e he p) ⊓
    (compactAmp (K := K) ρ).comap (LinearMap.fst ℂ _ _)

include hDX hU in
lemma ordinary_tests_close (B : ℝ) (hB : 0 ≤ B) :
    let R := actualCommonHaarTrace D hD ρ e he hdis p
    let S := compactOrdinaryGraph ρ D hD hdis e he p
    Budget R S (haarGeneralMul ρ M hM hC) B ↔
    Budget R S.topologicalClosure (haarGeneralMul ρ M hM hC) B := by
  exact ⟨close (Submodule.isClosed_topologicalClosure _)
    (actualCommonHaarTrace_functional D hD p ρ hDX hU hdis e he) hB,
    fun h => restrict h (Submodule.le_topologicalClosure _)⟩

include hDX hU in
lemma amplified_tests_close (B : ℝ) (hB : 0 ≤ B) :
    let R := ampActualCommonGraph (K := K) D hD ρ hdis e he p
    let S := compactAmpGraph (K := K) ρ D hD hdis e he p
    Budget R S (ampPhysicalMul ρ M hM hC) B ↔
    Budget R S.topologicalClosure (ampPhysicalMul ρ M hM hC) B := by
  exact ⟨close (Submodule.isClosed_topologicalClosure _)
    (ampCommonGraph_functional (K := K) D hD p ρ hDX hU hdis e he) hB,
    fun h => restrict h (Submodule.le_topologicalClosure _)⟩

end Physical
end GraphBudget

/- Needs R407.GPPWPolar, R407.ActualPaperImage and JointScalar. -/
namespace OrbitBand
open R407 JointScalar Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 330000

section PartialPermutation
open scoped Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
variable {I : Type*} [Fintype I]

/-- A weighted partial permutation has exactly its nonzero entry moduli as
nonzero singular values, with multiplicity. -/
lemma finite_moment (A : Matrix I I ℂ)
    (hr : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k)
    (hc : ∀ i j k, A j i ≠ 0 → A k i ≠ 0 → j = k)
    {p : ℝ} (hp : 0 < p) :
    (finiteSchatten p A) ^ p = ∑ i, ∑ j, ‖A i j‖ ^ p := by
  let a (i : I) := ∑ j, ‖A j i‖ ^ 2
  have hA : star A * A = Matrix.diagonal (fun i => (a i : ℂ)) := by
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst j
      unfold a
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.conjTranspose_apply]
      by_cases hki : A k i = 0
      · simp [hki]
      · rw [show A k j = 0 from Classical.byContradiction fun hkj => h (hr k i j hki hkj), mul_zero]
  rw [finiteSchatten_pow_trace A hp, hA,
    gppw_cfc_diagonal _ _ (Real.continuous_rpow_const (by positivity)),
    Matrix.trace_diagonal, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]
  by_cases h : ∃ j, A j i ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hz (k : I) (hk : k ≠ j) : A k i = 0 := Classical.byContradiction fun hh => hk (hc i k j hh hj)
    have h₁ : a i = ‖A j i‖ ^ 2 :=
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by simp [hz k hk])
    have h₂ : (∑ k, ‖A k i‖ ^ p) = ‖A j i‖ ^ p :=
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun k _ hk => by simp [hz k hk,Real.zero_rpow hp.ne'])
    rw [h₁,h₂,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  · have hz (j : I) : A j i = 0 := Classical.byContradiction fun hj => h ⟨j,hj⟩
    simp [a,hz,Real.zero_rpow hp.ne',Real.zero_rpow (show p / 2 ≠ 0 by positivity)]

end PartialPermutation

variable {Γ Λ : Type*}

/-- One group label and one matrix entry select a sequence of distinct rows
and distinct columns. The two injections need not have the same range. -/
structure Band (Γ Λ : Type*) where
  row : Γ ↪ Λ
  col : Γ ↪ Λ

def Band.loc (b : Band Γ Λ) (t : Γ) := (b.row t,b.col t)

lemma Band.inj (b : Band Γ Λ) : Function.Injective b.loc :=
  fun _ _ h => b.row.injective (congrArg Prod.fst h)

def Supported (b : Band Γ Λ) (a : Λ × Λ →₀ ℂ) : Prop :=
  ∀ z, a z ≠ 0 → z ∈ range b.loc

lemma band_moment (b : Band Γ Λ) (a : Λ × Λ →₀ ℂ) (ha : Supported b a)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((finitelySupportedSchattenPNorm p a) ^ p) =
      ∑' t, ‖a (b.loc t)‖ₑ ^ p := by
  let F := matrixCoreLabels a
  let A := matrixOnLabels a F
  have hloc (i j : F) (h : A i j ≠ 0) : ∃ t, b.row t = i.val ∧ b.col t = j.val := by
    obtain ⟨t, ht⟩ := ha (i.val,j.val) h
    exact ⟨t,congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  have hr (i j k : F) (h : A i j ≠ 0) (h' : A i k ≠ 0) : j = k := by
    obtain ⟨t,ht,hu⟩ := hloc i j h
    obtain ⟨s,hs,hv⟩ := hloc i k h'
    obtain rfl := b.row.injective (ht.trans hs.symm)
    exact Subtype.ext (hu.symm.trans hv)
  have hc (i j k : F) (h : A j i ≠ 0) (h' : A k i ≠ 0) : j = k := by
    obtain ⟨t,ht,hu⟩ := hloc j i h
    obtain ⟨s,hs,hv⟩ := hloc k i h'
    obtain rfl := b.col.injective (hu.trans hv.symm)
    exact Subtype.ext (ht.symm.trans hs)
  let v (z : Λ × Λ) := ‖a z‖ₑ ^ p
  have hv (z) (hz : z ∈ Function.support v) : a z ≠ 0 := by
    intro h
    exact hz (by simp [v,h,ENNReal.zero_rpow_of_pos hp])
  let j : F × F → Λ × Λ := fun z => (z.1.val,z.2.val)
  have hj : Function.Injective j := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hs : Function.support v ⊆ range j := by
    rintro ⟨x,y⟩ h
    have hx := matrixCoreLabels_mem a x y (hv _ h)
    exact ⟨(⟨x,hx.1⟩,⟨y,hx.2⟩),rfl⟩
  change ENNReal.ofReal ((finiteSchatten p A)^p) = ∑' t, v (b.loc t)
  rw [b.inj.tsum_eq (f := v) (fun z h => ha z (hv z h)), ← hj.tsum_eq hs]
  refine (congrArg ENNReal.ofReal (finite_moment A hr hc hp)).trans ?_
  rw [tsum_fintype, Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => Real.rpow_nonneg (norm_nonneg _) _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ENNReal.ofReal (‖a (i.val,k.val)‖ ^ p) = ‖a (i.val,k.val)‖ₑ ^ p
  exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (a (i.val,k.val))) hp.le).symm.trans
    (congrArg (fun z : ℝ≥0∞ => z ^ p) (ofReal_norm (a (i.val,k.val))))

variable {D : Set (RealMat d)} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
  (e : D × Γ ≃ᵐ nonsingular d) (b : Band Γ Λ)

abbrev Simple (D : Set (RealMat d)) (Λ : Type*) := FiniteCoreSimple (Γ := Λ) D

def On (b : Band Γ Λ) (q : Simple D Λ) := ∀ x, Supported b (q.val x)

def coeff (q : Simple D Λ) (ξ : RealMat d) : ℂ :=
  if h : ξ ∈ nonsingular d then
    let z := e.symm ⟨ξ,h⟩
    q.val z.1 (b.loc z.2)
  else 0

lemma coeff_measurable (q : Simple D Λ) : Measurable (coeff e b q) := by
  have h : Measurable (fun z : D × Γ => q.val z.1 (b.loc z.2)) := by
    apply measurable_from_prod_countable_left
    intro t
    exact (q.val.map (fun a => a (b.loc t))).measurable
  exact Measurable.dite (h.comp e.symm.measurable) measurable_const (measurableSet_det_ne d)

lemma coeff_read (q : Simple D Λ) (x : D) (t : Γ) :
    coeff e b q (e (x,t)).val = q.val x (b.loc t) := by
  simp [coeff,(e (x,t)).property]

lemma coeff_sub (q r : Simple D Λ) : coeff e b (q-r) = coeff e b q - coeff e b r := by
  funext ξ
  by_cases h : ξ ∈ nonsingular d
  · simp only [coeff,dif_pos h,Pi.sub_apply] <;> rfl
  · simp [coeff,h]

lemma on_sub {b : Band Γ Λ} {q r : Simple D Λ} (h : On b q) (k : On b r) :
    On b (q-r) := by
  intro x z hz
  by_contra hn
  have hq : q.val x z = 0 := Classical.byContradiction fun he => hn (h x z he)
  have hr : r.val x z = 0 := Classical.byContradiction fun he => hn (k x z he)
  apply hz
  change q.val x z - r.val x z = 0
  rw [hq,hr,sub_zero]

section Moment
variable [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
  [TopologicalSpace Λ] [DiscreteTopology Λ] [BorelSpace Λ]
  (hD : MeasurableSet D) (ρ : Γ →* SL d)
  (he : ∀ z : D × Γ, (e z).val = realDualAct ρ z.2 z.1.val)
  (hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
    ∫⁻ ξ, h ξ ∂volume = ∫⁻ x in D, ∑' g : Γ, h (realDualAct ρ g x) ∂volume)

include he hdis in
lemma coeff_moment (q : Simple D Λ) (hq : On b q) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ξ, ‖coeff e b q ξ‖ₑ ^ p ∂volume) =
      actualTraceMoment D hD p (coreSimpleOp D hD q.val) := by
  rw [hdis _ ((coeff_measurable e b q).enorm.pow_const p),
    coreSimpleOp_moment_eq D hD q.val q.property hp,
    ← lintegral_subtype_comap (μ := volume) hD]
  apply lintegral_congr
  intro x
  rw [band_moment b _ (hq x) hp]
  refine tsum_congr fun t => ?_
  rw [← he (x,t),coeff_read]

include hD he hdis in
lemma coeff_mem (q : Simple D Λ) (hq : On b q) {r : ℝ≥0∞} (hr : r ≠ 0) (ht : r ≠ ⊤) :
    MemLp (coeff e b q) r volume := by
  have hm : AEStronglyMeasurable (coeff e b q) volume := (coeff_measurable e b q).aestronglyMeasurable
  have hp := ENNReal.toReal_pos hr ht
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hr ht hm,
    coeff_moment e b hD ρ he hdis q hq hp]
  exact lt_top_iff_ne_top.mpr (coreSimpleOp_moment_finite D hD q.val q.property hp)

include he hdis in
lemma trace_norm (p : ℝ) [Fact (1 ≤ p)] (q : Simple D Λ) (hq : On b q) :
    ‖actualTraceSimpleCompletionMap D hD p q‖ =
      (eLpNorm (coeff e b q) (schattenLpExponent p) volume).toReal := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  change ‖(↑(coreSimpleTraceMap D hD p q) : ActualTraceLpCompletion (Γ := Λ) D hD p)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  change actualTracePNorm D hD p (coreSimpleOp D hD q.val) = _
  unfold schattenLpExponent actualTracePNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top (coeff_measurable e b q).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, coeff_moment e b hD ρ he hdis q hq hp,
    ENNReal.toReal_rpow]

end Moment

section Approximation
variable [Group Γ]

def atEntry (x : D) (z : Λ × Λ) : Simple D Λ →+ ℂ where
  toFun q := q.val x z
  map_zero' := rfl
  map_add' _ _ := rfl

def cell (hD : MeasurableSet D) (g : SimpleFunc (RealMat d) ℂ) (m : ℕ) (t : Γ) :
    Simple D Λ := by
  let E := ((↑) : D → RealMat d) ⁻¹' spanningSets volume m
  have hE : MeasurableSet E := measurable_subtype_coe (measurableSet_spanningSets _ _)
  let θ : D → RealMat d := fun x => (e (x,t)).val
  have hθ : Measurable θ :=
    measurable_subtype_coe.comp (e.measurable.comp (measurable_id.prodMk measurable_const))
  let a := ((g.comp θ hθ).map (Finsupp.single (b.loc t))).restrict E
  refine ⟨a, ?_⟩
  have hsub : {x : D | a x ≠ 0} ⊆ E := by
    intro x hx
    by_contra hn
    exact hx (by simp [a,hE,hn])
  apply (measure_mono hsub).trans_lt
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top _ _)

def truncate (hD : MeasurableSet D) (g : SimpleFunc (RealMat d) ℂ) (m : ℕ) : Simple D Λ :=
  ∑ t ∈ orbitExhaustionLabels m, cell e b hD g m t

lemma cell_off (hD : MeasurableSet D) (g : SimpleFunc (RealMat d) ℂ)
    (m : ℕ) (t : Γ) (x : D) (z : Λ × Λ) (h : z ≠ b.loc t) :
    (cell e b hD g m t).val x z = 0 := by
  have hE : MeasurableSet (((↑) : D → RealMat d) ⁻¹' spanningSets volume m) :=
    measurable_subtype_coe (measurableSet_spanningSets _ _)
  by_cases hx : x.val ∈ spanningSets volume m <;>
    simp [cell,hE,Set.indicator,hx,Finsupp.single_apply,h,h.symm]

lemma truncate_on (hD : MeasurableSet D) (g : SimpleFunc (RealMat d) ℂ)
    (m : ℕ) : On b (truncate e b hD g m) := by
  intro x z hz
  by_contra hn
  apply hz
  change atEntry x z (∑ t ∈ orbitExhaustionLabels m, cell e b hD g m t) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun t _ => cell_off e b hD g m t x z
    (fun ht => hn ⟨t,ht.symm⟩)

lemma truncate_read (hD : MeasurableSet D) (g : SimpleFunc (RealMat d) ℂ)
    (m : ℕ) (x : D) (t : Γ) :
    (truncate e b hD g m).val x (b.loc t) =
      if t ∈ orbitExhaustionLabels m ∧ x.val ∈ spanningSets volume m
      then g (e (x,t)).val else 0 := by
  change atEntry x (b.loc t) (∑ u ∈ orbitExhaustionLabels m, cell e b hD g m u) = _
  rw [map_sum]
  have hoff (u) (hu : u ≠ t) : atEntry x (b.loc t) (cell e b hD g m u) = 0 :=
    cell_off e b hD g m u x _ (fun h => hu (b.inj h.symm))
  by_cases ht : t ∈ orbitExhaustionLabels m
  · rw [Finset.sum_eq_single_of_mem t ht (fun u _ hu => hoff u hu)]
    have hE : MeasurableSet (((↑) : D → RealMat d) ⁻¹' spanningSets volume m) :=
      measurable_subtype_coe (measurableSet_spanningSets _ _)
    by_cases hx : x.val ∈ spanningSets volume m <;>
      simp [atEntry,cell,hE,ht,hx,Set.indicator]
  · rw [Finset.sum_eq_zero (fun u hu => hoff u (by rintro rfl; contradiction))]
    simp [ht]

end Approximation

section Approximants
variable [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  (hD : MeasurableSet D) (f : RealMat d → ℂ) (hf : Measurable f)

def approx (m : ℕ) : Simple D Λ :=
  truncate e b hD (SimpleFunc.approxOn f hf univ 0 (mem_univ _) m) m

lemma approx_on (m : ℕ) : On b (approx e b hD f hf m) :=
  truncate_on e b hD _ _

lemma approx_limit : ∀ᵐ ξ ∂volume, Tendsto
    (fun m => coeff e b (approx e b hD f hf m) ξ) atTop (𝓝 (f ξ)) := by
  filter_upwards [ae_det_ne_zero d] with ξ hξ
  obtain ⟨⟨x,t⟩,hz⟩ := e.surjective ⟨ξ,hξ⟩
  rw [← show (e (x,t)).val = ξ from congrArg Subtype.val hz]
  refine (SimpleFunc.tendsto_approxOn hf (mem_univ (0 : ℂ))
    (show f (e (x,t)).val ∈ closure univ by simp)).congr' ?_
  filter_upwards [eventually_mem_spanningSets volume x.val,
    eventually_mem_orbitExhaustionLabels t] with m hm ht
  rw [coeff_read,approx,truncate_read,if_pos ⟨ht,hm⟩]

lemma approx_bound (m : ℕ) : ∀ᵐ ξ ∂volume,
    ‖coeff e b (approx e b hD f hf m) ξ - f ξ‖ₑ ≤ ‖f ξ‖ₑ := by
  filter_upwards [ae_det_ne_zero d] with ξ hξ
  obtain ⟨⟨x,t⟩,hz⟩ := e.surjective ⟨ξ,hξ⟩
  rw [← show (e (x,t)).val = ξ from congrArg Subtype.val hz,
    coeff_read,approx,truncate_read]
  split_ifs
  · have h := SimpleFunc.nnNorm_approxOn_le hf (mem_univ (0 : ℂ)) (e (x,t)).val m
    rw [sub_zero] at h
    exact ENNReal.coe_mono h
  · simp

lemma approx_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)] (ht : r ≠ ⊤)
    (hm : ∀ m, MemLp (coeff e b (approx e b hD f hf m)) r volume)
    (h : MemLp f r volume) :
    Tendsto (fun m => (hm m).toLp _) atTop (𝓝 (h.toLp f)) := by
  let g (m : ℕ) := coeff e b (approx e b hD f hf m)
  have hr := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp := ENNReal.toReal_pos hr ht
  have hmeas (m : ℕ) : Measurable (g m - f) :=
    (coeff_measurable e b _).sub hf
  have hb (m : ℕ) : (fun ξ => ‖(g m - f) ξ‖ₑ ^ r.toReal) ≤ᵐ[volume]
      (fun ξ => ‖f ξ‖ₑ ^ r.toReal) :=
    (approx_bound e b hD f hf m).mono fun _ hx => ENNReal.rpow_le_rpow hx hp.le
  have hl : ∀ᵐ ξ ∂volume, Tendsto (fun m => ‖(g m - f) ξ‖ₑ ^ r.toReal) atTop (𝓝 0) := by
    filter_upwards [approx_limit e b hD f hf] with ξ hξ
    have hsub : Tendsto (fun m => g m ξ - f ξ) atTop (𝓝 (f ξ - f ξ)) :=
      hξ.sub tendsto_const_nhds
    convert! ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (ENNReal.tendsto_coe.mpr hsub.nnNorm)
    simp [ENNReal.zero_rpow_of_pos hp]
  have hI : Tendsto (fun m => ∫⁻ ξ, ‖(g m - f) ξ‖ₑ ^ r.toReal) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence _
      (fun m => (hmeas m).enorm.pow_const r.toReal) hb
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hr ht h.eLpNorm_lt_top).ne hl
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hm f h).mpr ?_
  have hnorm (m) : eLpNorm (g m - f) r volume =
      (∫⁻ ξ, ‖(g m - f) ξ‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr ht (hmeas m).aestronglyMeasurable]
  simp_rw [hnorm]
  have ht := (ENNReal.continuous_rpow_const (y := 1/r.toReal)).continuousAt.tendsto.comp hI
  rw [ENNReal.zero_rpow_of_pos (show 0 < 1 / r.toReal by positivity)] at ht
  exact ht

end Approximants

section Lift
variable [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
  [Group Λ] [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
  [TopologicalSpace Λ] [DiscreteTopology Λ] [BorelSpace Λ]
  (hD : MeasurableSet D) (ρ : Γ →* SL d)
  (he : ∀ z : D × Γ, (e z).val = realDualAct ρ z.2 z.1.val)
  (hdis : ∀ h : RealMat d → ℝ≥0∞, Measurable h →
    ∫⁻ ξ, h ξ ∂volume = ∫⁻ x in D, ∑' g : Γ, h (realDualAct ρ g x) ∂volume)
  (p : ℝ) [Fact (1 ≤ p)]

include he hdis in
lemma trace_dist {q r : Simple D Λ} (hq : On b q) (hr : On b r)
    {u v : MatLp d (schattenLpExponent p)}
    (hu : (u : RealMat d → ℂ) =ᵐ[volume] coeff e b q)
    (hv : (v : RealMat d → ℂ) =ᵐ[volume] coeff e b r) :
    dist (actualTraceSimpleCompletionMap D hD p q) (actualTraceSimpleCompletionMap D hD p r) =
      dist u v := by
  rw [dist_eq_norm, ← map_sub, trace_norm e b hD ρ he hdis p _ (on_sub hq hr),
    coeff_sub, Lp.dist_def, eLpNorm_congr_ae (hu.sub hv)]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (P : Simple D Λ →ₗ[ℂ] H) (C : Submodule ℂ H)
  (J : MatL2 d → H) (hJ : Continuous J)
  (hP : ∀ q : Simple D Λ, On b q → ∀ u : MatL2 d,
    (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] coeff e b q → P q = J u)
  (hC : ∀ u : MatL2 d, (∃ g : RealMat d → ℂ, Continuous g ∧ HasCompactSupport g ∧
    (u : RealMat d → ℂ) =ᵐ[volume] g) → J u ∈ C)

def graph := (LinearMap.range (P.prod (actualTraceSimpleCompletionMap D hD p))).topologicalClosure

def tests := graph hD p P ⊓ C.comap (LinearMap.fst ℂ _ _)

include he hdis hJ hP in
lemma lift_test {q : Simple D Λ} (hq : On b q)
    {w : MatLp d (schattenLpExponent p)} (hw : (w : RealMat d → ℂ) =ᵐ[volume] coeff e b q)
    {u : MatL2 d} {v : MatLp d (schattenLpExponent p)}
    (huv : (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] v) :
    ∃ X : ActualTraceLpCompletion (Γ := Λ) D hD p,
      (J u,X) ∈ graph hD p P ∧ dist X (actualTraceSimpleCompletionMap D hD p q) = dist v w := by
  let f := (matFourierL2 d u : RealMat d → ℂ)
  have hf : Measurable f := (Lp.stronglyMeasurable _).measurable
  let a := approx e b hD f hf
  have ha (m) : On b (a m) := approx_on e b hD f hf m
  let g (m) := coeff e b (a m)
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have h2 (m) : MemLp (g m) 2 volume :=
    coeff_mem e b hD ρ he hdis _ (ha m) (by norm_num) (by norm_num)
  have hr (m) : MemLp (g m) (schattenLpExponent p) volume :=
    coeff_mem e b hD ρ he hdis _ (ha m) (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  let U (m) := (h2 m).toLp (g m)
  let Vp (m) := (hr m).toLp (g m)
  have hu : Tendsto U atTop (𝓝 (matFourierL2 d u)) := by
    have hm := Lp.memLp (matFourierL2 d u)
    have hlim : hm.toLp f = matFourierL2 d u := Lp.ext hm.coeFn_toLp
    rw [← hlim]
    exact approx_tendsto e b hD f hf (by norm_num) h2 hm
  have hv : Tendsto Vp atTop (𝓝 v) := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using (Fact.out : 1 ≤ p)⟩
    have hm : MemLp f (schattenLpExponent p) volume := (Lp.memLp v).ae_eq huv.symm
    have hlim : hm.toLp f = v := Lp.ext (hm.coeFn_toLp.trans huv)
    rw [← hlim]
    exact approx_tendsto e b hD f hf ENNReal.ofReal_ne_top hr hm
  have hphys : Tendsto (fun m => P (a m)) atTop (𝓝 (J u)) := by
    have h : Tendsto (fun m => J ((matFourierL2 d).symm (U m))) atTop
        (𝓝 (J ((matFourierL2 d).symm (matFourierL2 d u)))) :=
      (hJ.comp (matFourierL2 d).symm.continuous).continuousAt.tendsto.comp hu
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    refine h.congr' (Eventually.of_forall fun m => ?_)
    symm
    apply hP _ (ha m)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (h2 m).coeFn_toLp
  let T := actualTraceSimpleCompletionMap (Γ := Λ) D hD p
  have hc : CauchySeq (fun m => T (a m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    have hdist : dist (T (a i)) (T (a j)) = dist (Vp i) (Vp j) :=
      trace_dist e b hD ρ he hdis p (ha i) (ha j) (hr i).coeFn_toLp (hr j).coeFn_toLp
    exact hdist.trans_lt (hN i hi j hj)
  obtain ⟨X,hX⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨X,mem_closure_of_tendsto (hphys.prodMk_nhds hX)
    (Eventually.of_forall fun m => ⟨a m,rfl⟩),?_⟩
  refine tendsto_nhds_unique (hX.dist tendsto_const_nhds) ?_
  refine (hv.dist (tendsto_const_nhds (x := w))).congr' (Eventually.of_forall fun m => ?_)
  exact (trace_dist e b hD ρ he hdis p (ha m) hq (hr m).coeFn_toLp hw).symm

include he hdis hJ hP hC in
lemma band_dense (q : Simple D Λ) (hq : On b q) :
    (P q, actualTraceSimpleCompletionMap D hD p q) ∈ (tests hD p P C).topologicalClosure := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have h2 : MemLp (coeff e b q) 2 volume :=
    coeff_mem e b hD ρ he hdis q hq (by norm_num) (by norm_num)
  have hr : MemLp (coeff e b q) (schattenLpExponent p) volume :=
    coeff_mem e b hD ρ he hdis q hq (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  let u := (matFourierL2 d).symm (h2.toLp _)
  let v := hr.toLp _
  have hu : (matFourierL2 d u : RealMat d → ℂ) =ᵐ[volume] coeff e b q := by
    simp only [u, LinearIsometryEquiv.apply_symm_apply]
    exact h2.coeFn_toLp
  have hv : (v : RealMat d → ℂ) =ᵐ[volume] coeff e b q := hr.coeFn_toLp
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp
    (matrix_joint (q := schattenLpExponent p) ENNReal.ofReal_ne_top u v (hu.trans hv.symm))
  choose X hX hd using fun m =>
    lift_test e b hD ρ he hdis p P J hJ hP hq hv (u := (z m).1) (v := (z m).2) (hz m).2
  have hdist : Tendsto X atTop (𝓝 (actualTraceSimpleCompletionMap D hD p q)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [hd]
    exact tendsto_iff_dist_tendsto_zero.mp ((continuous_snd.tendsto _).comp ht)
  rw [hP q hq u hu]
  exact mem_closure_of_tendsto (((hJ.tendsto u).comp ((continuous_fst.tendsto _).comp ht)).prodMk_nhds hdist)
    (Eventually.of_forall fun m => ⟨hX m,hC _ (hz m).1⟩)

end Lift

section Sum
variable [Group Λ] [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
  [TopologicalSpace Λ] [DiscreteTopology Λ] [BorelSpace Λ]

def point (q : Simple D Λ) (z : Λ × Λ) : Simple D Λ := by
  refine ⟨q.val.map (fun a => Finsupp.single z (a z)),?_⟩
  apply (measure_mono _).trans_lt q.property
  intro x hx hz
  apply hx
  change Finsupp.single z (q.val x z) = 0
  rw [hz, Finsupp.zero_apply, Finsupp.single_zero]

lemma point_on (q : Simple D Λ) (z : Λ × Λ) (hz : z ∈ range b.loc) : On b (point q z) := by
  intro x w hw
  by_cases h : w = z
  · subst w; exact hz
  · apply False.elim
    apply hw
    change Finsupp.single z (q.val x z) w = 0
    exact Finsupp.single_eq_of_ne h

lemma sum_point (q : Simple D Λ) : ∑ z ∈ simpleCoeffLabels D q.val, point q z = q := by
  apply Subtype.ext
  ext x w
  change atEntry x w (∑ z ∈ simpleCoeffLabels D q.val, point q z) = q.val x w
  rw [map_sum,Finset.sum_eq_single w]
  · change Finsupp.single w (q.val x w) w = q.val x w
    exact Finsupp.single_eq_same
  · intro z _ hz
    change Finsupp.single z (q.val x z) w = 0
    exact Finsupp.single_eq_of_ne hz.symm
  · intro hw
    have h : q.val x w = 0 := Classical.byContradiction fun h' =>
      hw (simpleCoeffLabels_mem D q.val x w h')
    change Finsupp.single w (q.val x w) w = 0
    rw [Finsupp.single_eq_same,h]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (hD : MeasurableSet D) (p : ℝ) [Fact (1 ≤ p)]
  (P : Simple D Λ →ₗ[ℂ] H) (C : Submodule ℂ H)

lemma all_dense
    (h : ∀ (q : Simple D Λ) (z : Λ × Λ),
      (P (point q z),actualTraceSimpleCompletionMap D hD p (point q z)) ∈
        (tests hD p P C).topologicalClosure) :
    (tests hD p P C).topologicalClosure = graph hD p P := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ inf_le_left
      (Submodule.isClosed_topologicalClosure _)
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨q,rfl⟩
    rw [← sum_point q,map_sum]
    exact Submodule.sum_mem _ (fun z _ => h q z)

end Sum
end OrbitBand

/- Uses GraphBudget and OrbitBand. -/

end PalomarR407
