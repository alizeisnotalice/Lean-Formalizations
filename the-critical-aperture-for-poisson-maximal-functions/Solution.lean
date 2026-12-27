module

public import Mathlib
public import R263.PaperTheorem
public import R263.ActualLpEndpoint
public import SharpHeat

@[expose] public section

/-!
# The Critical Aperture for Poisson Maximal Functions

Peng, Tang and Zheng, Hexagon 2612.07291v2. All norms use Lebesgue measure.
The aperture sequence is indexed by the natural numbers and only positive
dimensions enter the supremum. All the suprema defining norms are extended.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace PTZ.R263

/-- Euclidean space in dimension d with its canonical Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Poisson kernel of height t at displacement z, normalized to have mass one for t > 0. -/
def kernel {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  let h := ((d : ℝ) + 1) / 2
  Real.Gamma h / Real.pi ^ h * t / (t ^ 2 + ‖z‖ ^ 2) ^ h

/-- Poisson extension of a complex function evaluated at (y,t). -/
def poisson {d : ℕ} (f : Space d → ℂ) (t : ℝ) (y : Space d) : ℂ :=
  ∫ z : Space d, kernel t (y - z) • f z ∂volume

/-- N_α uses every positive height and the closed horizontal ball of radius αt at that height. -/
def maximal {d : ℕ} (α : ℝ) (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t) (y : Space d) (_ : ‖y - x‖ ≤ α * t),
    ENNReal.ofReal ‖poisson f t y‖

/-- Strong Lᵖ operator norm, taking all complex Lᵖ inputs with positive norm. -/
def operatorNorm (p : ℝ) (d : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Space d → ℂ) (_ : MemLp f (ENNReal.ofReal p) volume)
    (_ : 0 < eLpNorm f (ENNReal.ofReal p) volume),
      eLpNorm (maximal α f) (ENNReal.ofReal p) volume /
        eLpNorm f (ENNReal.ofReal p) volume

/-- The scale T. At zero gap, the minimum with the infinite reciprocal is exactly √d. -/
def transitionScale (p : ℝ) (d : ℕ) (α : ℝ) : ℝ :=
  let δ := |p - 1 - α ^ 2|
  if δ = 0 then Real.sqrt d else min (Real.sqrt d) (1 / δ)

open _root_.R263
open scoped Topology
set_option maxHeartbeats 1500000

private abbrev coords (d : ℕ) := (MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm

private lemma poisson_eq {d : ℕ} (f : _root_.R263.Space d → ℂ) (t : ℝ) (y : Space d) :
    poisson (f ∘ coords d) t y = poissonP t f (coords d y) := by
  unfold poisson poissonP
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  have hsq : R245.radiusSq (coords d y - coords d z) = ‖y-z‖ ^ 2 :=
    (radius_sq (coords d (y-z))).symm.trans (congrArg (fun a : ℝ => a ^ 2)
      (radius_eq_euclidean (y-z)))
  change kernel t (y-z) • f (coords d z) = (_root_.R263.poissonKernel d t (coords d y) (coords d z) : ℂ) * _
  rw [Complex.real_smul,_root_.R263.poissonKernel,hsq] <;> rfl

private lemma maximal_eq {d : ℕ} (f : _root_.R263.Space d → ℂ) (α : ℝ) :
    maximal α (f ∘ coords d) = coneMax α f ∘ coords d := by
  funext x
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => iSup_le fun y => iSup_le fun hy => ?_
    rw [poisson_eq,ofReal_norm]
    apply coneMax_lower _ _ _ _ ht
    exact (radius_eq_euclidean (y-x)).trans_le hy
  · apply coneMax_le
    intro t ht z hz
    obtain ⟨y,rfl⟩ := (coords d).surjective z
    have hy : ‖y-x‖ ≤ α*t := (radius_eq_euclidean (y-x)).symm.trans_le hz
    unfold maximal
    refine le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le y (le_iSup_of_le hy ?_)))
    rw [poisson_eq,ofReal_norm]

private lemma energy_iff {d : ℕ} {p α : ℝ} (hp : 1 < p) (hα : 0 ≤ α)
    {f : _root_.R263.Space d → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (B : ℝ≥0∞) :
    coneEnergy p α f ≤ B ^ p * inputEnergy p f ↔
    eLpNorm (coneMax α f) (ENNReal.ofReal p) volume ≤ B * eLpNorm f (ENNReal.ofReal p) volume := by
  have h : 0 < p := by linarith
  have he := (ENNReal.ofReal_pos.mpr h).ne'
  have hm := (coneMax_measurable hp hα hf).aestronglyMeasurable (μ := volume)
  rw [← (ENNReal.strictMono_rpow_of_pos h).le_iff_le (a := eLpNorm (coneMax α f) (ENNReal.ofReal p) volume)
      (b := B * eLpNorm f (ENNReal.ofReal p) volume),
    ENNReal.mul_rpow_of_nonneg _ _ h.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal he ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal he ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal h.le,one_div, ENNReal.rpow_inv_rpow h.ne', ENNReal.rpow_inv_rpow h.ne']
  simp only [coneEnergy,inputEnergy,eNorm_eq_self]

private lemma norm_eq (d : ℕ) {p α : ℝ} (hp : 1 < p) (hα : 0 ≤ α) :
    operatorNorm p d α = poissonNorm d p α := by
  have hvol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have he (f : _root_.R263.Space d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
      eLpNorm (maximal α (f ∘ coords d)) (ENNReal.ofReal p) volume =
        eLpNorm (coneMax α f) (ENNReal.ofReal p) volume := by
    rw [maximal_eq]
    exact eLpNorm_comp_measurePreserving (coneMax_measurable hp hα hf).aestronglyMeasurable hvol
  apply le_antisymm
  · apply le_sInf
    intro B hB
    refine iSup_le fun g => iSup_le fun hg => iSup_le fun hpos => ?_
    let f := g ∘ (coords d).symm
    have hf : MemLp f (ENNReal.ofReal p) volume := hg.comp_measurePreserving hvol.symm
    have hcomp : f ∘ coords d = g := by funext x; simp [f]
    have hn : eLpNorm g (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume := by
      rw [← hcomp]
      exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hvol
    have hmax := he f hf
    rw [hcomp] at hmax
    rw [ENNReal.div_le_iff hpos.ne' hg.eLpNorm_lt_top.ne,hmax,hn]
    exact (energy_iff hp hα hf B).mp (hB f hf)
  · apply sInf_le
    intro f hf
    apply (energy_iff hp hα hf _).mpr
    by_cases h0 : eLpNorm f (ENNReal.ofReal p) volume = 0
    · have hz := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne').mp h0
      rw [coneMax_congr_ae hz]
      have hem : coneMax α (0 : _root_.R263.Space d → ℂ) = 0 := by
        funext x
        apply le_antisymm
        · apply coneMax_le
          intro t ht y hy
          simp [poissonP]
        · exact bot_le
      rw [hem,eLpNorm_zero]
      exact bot_le
    have hin : eLpNorm (f ∘ coords d) (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hvol
    rw [← ENNReal.div_le_iff h0 hf.eLpNorm_lt_top.ne]
    unfold operatorNorm
    refine le_iSup_of_le (f ∘ coords d) (le_iSup_of_le (hf.comp_measurePreserving hvol)
      (le_iSup_of_le (show 0 < eLpNorm (f ∘ coords d) (ENNReal.ofReal p) volume by
        rw [hin];exact pos_iff_ne_zero.mpr h0) ?_))
    rw [he f hf,hin]

private lemma scale_eq (p : ℝ) (d : ℕ) (α : ℝ) :
    transitionScale p d α = criticalT d p α := by
  by_cases h : α ^ 2 = p - 1
  · have hzero : |p - 1 - α ^ 2| = 0 := abs_eq_zero.mpr (by linarith)
    simp [transitionScale, criticalT, h]
  · have hzero : |p - 1 - α ^ 2| ≠ 0 := by
      intro he
      apply h
      have h' := abs_eq_zero.mp he
      linarith
    simp only [transitionScale, criticalT, h, hzero, if_false, one_div]

open Set

/-- The positive Poisson operator is an average of heat operators with mass one. -/
private lemma vertical_dominated {d : ℕ} {t : ℝ} (ht : 0 < t)
    {g : _root_.R263.Space d → ℝ≥0∞} (hg : Measurable g) (x : _root_.R263.Space d) :
    poissonPos t g x ≤ R245.actualHeatMax g x := by
  rw [poissonPos_subordination ht hg]
  calc
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (k t s) * R245.actualHeatMax g x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_le_mul_right (R245.heatPos_le_actualHeatMax s (le_of_lt hs) hg x) _
    _ = R245.actualHeatMax g x := by
      rw [lintegral_mul_const _ (k_measurable t).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_k ht)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => k_nonneg ht.le hs),
        integral_k ht, ENNReal.ofReal_one, one_mul]

/-- Joint Hölder followed by the sharp heat maximal bound in exponent p/a. -/
private lemma sharp_bound {d : ℕ} {p α α₀ a c : ℝ} (hp : 1 < p)
    (hα₀ : 0 ≤ α₀) (hmono : α₀ ≤ α) (ha : 1 < a) (hap : a < p) (hc : 0 < c)
    (hD : 0 < discriminant a c α) (f : _root_.R263.Space d → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (coneMax α₀ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((c ^ (1 - conjExp a) / Real.sqrt (discriminant a c α)) ^ (1 / conjExp a) *
        (2 * (p / a) / (p / a - 1)) ^ (1 / a)) * eLpNorm f (ENNReal.ofReal p) volume := by
  apply (energy_iff hp hα₀ hf _).mp
  let b := p / a
  let K := c ^ (1 - conjExp a) / Real.sqrt (discriminant a c α)
  have hp₀ : 0 < p := by linarith
  have ha₀ : 0 < a := by linarith
  have hb : 1 < b := (one_lt_div ha₀).mpr hap
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < b - 1 := by linarith
  have hq := conjExp_pos ha
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨g,hg,he⟩ := measurable_norm_rep hf
  let G := fun z => g z ^ a
  have hm : Measurable G := hg.pow_const a
  have hI : (∫⁻ x, G x ^ b) = inputEnergy p f := by
    unfold inputEnergy G
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, ← ENNReal.rpow_mul, show a*b = p by unfold b; field_simp]
  have hfin : (∫⁻ x, G x ^ b) ≠ ∞ := by
    rw [hI]
    have H := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    simpa only [inputEnergy, ENNReal.toReal_ofReal hp₀.le] using H.ne
  have hpt (x : _root_.R263.Space d) : coneMax α₀ f x ^ p ≤
      ENNReal.ofReal K ^ (p / conjExp a) * R245.actualHeatMax G x ^ b := by
    have h : coneMax α₀ f x ≤ R245.actualHeatMax G x ^ (1 / a) *
        (ENNReal.ofReal K) ^ (1 / conjExp a) := by
      apply (coneMax_mono hmono f x).trans
      apply coneMax_le
      intro t ht y hy
      calc
        _ ≤ poissonPos t (fun z => ‖f z‖ₑ) y := poissonP_norm_le ht f y
        _ = poissonPos t g y := (poissonPos_ae_congr _ _ he).symm
        _ ≤ _ := (actual_joint_holder ha hc ht hD x y hy hg).trans
          (mul_le_mul_left (ENNReal.rpow_le_rpow (vertical_dominated (mul_pos hc ht) hm x)
            (by positivity : 0 ≤ 1/a)) _)
    have H := ENNReal.rpow_le_rpow h hp₀.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1 / a * p = b by unfold b; ring, show 1 / conjExp a * p = p / conjExp a by ring,
      mul_comm] at H
    exact H
  have hcoef : ENNReal.ofReal (K ^ (1 / conjExp a) * (2*b/(b-1)) ^ (1 / a)) ^ p =
      ENNReal.ofReal K ^ (p / conjExp a) * ENNReal.ofReal (2*b/(b-1)) ^ b := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hK (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2*b/(b-1)) (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1 / conjExp a * p = p / conjExp a by ring, show 1 / a * p = b by unfold b; ring]
  have hconst : b/(b-1) ≤ 2*b/(b-1) :=
    div_le_div_of_nonneg_right (by linarith) hb₁.le
  unfold coneEnergy
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal K ^ (p / conjExp a) * R245.actualHeatMax G x ^ b :=
      lintegral_mono hpt
    _ = ENNReal.ofReal K ^ (p / conjExp a) * (∫⁻ x, R245.actualHeatMax G x ^ b) := by
      rw [lintegral_const_mul _ ((R245.actualHeatMax_measurable hm).pow_const b)]
    _ ≤ ENNReal.ofReal K ^ (p / conjExp a) * (ENNReal.ofReal (b/(b-1)) ^ b * (∫⁻ x, G x ^ b)) :=
      mul_le_mul_right (R245.actualHeatMax_energy b hb hm hfin) _
    _ ≤ ENNReal.ofReal (K ^ (1 / conjExp a) * (2*b/(b-1)) ^ (1 / a)) ^ p * inputEnergy p f := by
      rw [hcoef, hI, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal hconst) hb₀.le) _) _

/-- Theorem 1.1, sequence criterion. The right side is strict limsup separation expressed
by an eventual uniform upper bound, valid even for unbounded sequences. -/
theorem theorem_1_1_sequence (p : ℝ) (hp : 1 < p) (α : ℕ → ℝ)
    (hα : ∀ d : ℕ, 0 < d → 0 ≤ α d) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d (α d)) < ∞ ↔
      ∃ b : ℝ, b < Real.sqrt (p - 1) ∧ ∀ᶠ d in atTop, α d ≤ b := by
  let β : ℕ → ℝ := fun d => if d = 0 then 0 else α d
  have he (d : ℕ) (hd : 0 < d) : β d = α d := if_neg hd.ne'
  have hb (d : ℕ) : 0 ≤ β d := by
    by_cases hd : d = 0
    · simp [β,hd]
    · rw [he d (Nat.pos_of_ne_zero hd)]
      exact hα d (Nat.pos_of_ne_zero hd)
  have hmain := (paper_main_theorem hp β hb).trans (limsup_lt_iff_eventually hp β hb)
  constructor
  · intro h
    let A := ⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d (α d)
    have hfin : A ≠ ∞ := h.ne
    have hz := finite_dim_bound_actual 0 hp (hb 0)
    have hu : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ d, poissonNorm d p (β d) ≤ B := by
      refine ⟨max A (poissonNorm 0 p (β 0)), (max_lt (lt_top_iff_ne_top.mpr hfin)
        (lt_top_iff_ne_top.mpr hz)).ne, ?_⟩
      intro d
      by_cases hd : d = 0
      · subst d
        exact le_max_right _ _
      have hpos := Nat.pos_of_ne_zero hd
      rw [he d hpos,← norm_eq d hp (hα d hpos)]
      exact (le_iSup_of_le d (le_iSup_of_le hpos le_rfl) : operatorNorm p d (α d) ≤ A).trans
        (le_max_left _ _)
    obtain ⟨b,hb',ht⟩ := hmain.mp hu
    refine ⟨b,hb',?_⟩
    filter_upwards [ht,eventually_gt_atTop (0 : ℕ)] with d hd hd'
    rwa [he d hd'] at hd
  · rintro ⟨b,hb',ht⟩
    have ht' : ∀ᶠ d in atTop, β d ≤ b := by
      filter_upwards [ht,eventually_gt_atTop (0 : ℕ)] with d hd hd'
      rwa [he d hd']
    obtain ⟨B,hB,hu⟩ := hmain.mpr ⟨b,hb',ht'⟩
    refine lt_of_le_of_lt (iSup_le fun d => iSup_le fun hd => ?_) (lt_top_iff_ne_top.mpr hB)
    rw [norm_eq d hp (hα d hd),← he d hd]
    exact hu d

/-- Theorem 1.1, quantitative transition estimate with one pair of constants for all
positive dimensions and all nonnegative apertures on both sides of the boundary. -/
theorem theorem_1_1_transition (p : ℝ) (hp : 1 < p) :
    ∃ T₀ c : ℝ, 1 ≤ T₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (α : ℝ), 0 < d → 0 ≤ α → T₀ ≤ transitionScale p d α →
        ENNReal.ofReal (c * transitionScale p d α ^ (1 / (2 * p))) ≤ operatorNorm p d α := by
  obtain ⟨T,c,hT,hc,hb⟩ := paper_quantitative_critical hp
  refine ⟨T,c,hT,hc,?_⟩
  intro d α _ hα h
  rw [scale_eq] at h
  rw [scale_eq,norm_eq d hp hα]
  exact hb d α hα h

/-- Theorem 1.1, exponential lower bound at every fixed supercritical aperture. -/
theorem theorem_1_1_supercritical (p α : ℝ) (hp : 1 < p) (hα : 0 ≤ α)
    (hgap : p - 1 < α ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (Real.exp (c * d)) ≤ operatorNorm p d α := by
  obtain ⟨c,hc,hb⟩ := paper_supercritical hp hα hgap
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with d hd
  rwa [norm_eq d hp hα]

/-- Fixed-aperture consequence of Theorem 1.1, including the vertical aperture zero. -/
theorem fixed_aperture (p α : ℝ) (hp : 1 < p) (hα : 0 ≤ α) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d α) < ∞ ↔ α ^ 2 < p - 1 := by
  rw [theorem_1_1_sequence p hp (fun _ => α) (fun _ _ => hα)]
  have he := Real.sq_sqrt (by linarith : 0 ≤ p - 1)
  have hs := Real.sqrt_nonneg (p - 1)
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨_,ha⟩ := h.exists
    have hlt : α < Real.sqrt (p-1) := lt_of_le_of_lt ha hb
    nlinarith
  · intro h
    exact ⟨α,by nlinarith,Eventually.of_forall fun _ => le_rfl⟩

/-- Critical case of the theorem at α = √(p−1), with growth d^(1/(4p)). -/
theorem critical_growth (p : ℝ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * (d : ℝ) ^ (1 / (4 * p))) ≤ operatorNorm p d (Real.sqrt (p - 1)) := by
  have hα := Real.sqrt_nonneg (p-1)
  have ht : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨criticalC p,criticalC_pos hp,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (criticalT0 p))] with d hd
  rw [norm_eq d hp hα]
  have he := Real.sq_sqrt (by linarith : 0 ≤ p - 1)
  have hb := critical_lower_actual d hp hα (by rw [criticalT_at_eq d he]; exact hd)
  rwa [criticalT_at_eq d he,critical_aperture_exponent (by linarith : 0 < p)] at hb

/-- The explicit dimension-free upper estimate from Section 2 for every admissible a,c
and all smaller apertures α'. The parameters a' and b denote a/(a−1) and p/a. -/
theorem subcritical_upper (p α a c : ℝ) (hp : 1 < p) (hα : 0 ≤ α)
    (ha : 1 + α ^ 2 < a) (hap : a < p) (hc : 0 < c) :
    let a' := a / (a - 1)
    let b := p / a
    let D := a' - (a' - 1) * c ^ 2 - a' * (a' - 1) * α ^ 2
    0 < D → ∀ (d : ℕ) (α' : ℝ), 0 < d → 0 ≤ α' → α' ≤ α →
      ∀ f : Space d → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (maximal α' f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal ((c ^ (1 - a') / Real.sqrt D) ^ (1 / a') *
            (2 * b / (b - 1)) ^ (1 / a)) * eLpNorm f (ENNReal.ofReal p) volume := by
  intro a' b D hD d α' _ hα' hmono f hf
  have ha₁ : 1 < a := by nlinarith [sq_nonneg α]
  have hvol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g := f ∘ (coords d).symm
  have hg : MemLp g (ENNReal.ofReal p) volume := hf.comp_measurePreserving hvol.symm
  have hcomp : g ∘ coords d = f := by funext x; simp [g]
  rw [← hcomp, maximal_eq,
    eLpNorm_comp_measurePreserving (coneMax_measurable hp hα' hg).aestronglyMeasurable hvol,
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hvol]
  exact sharp_bound hp hα' hmono ha₁ hap hc hD g hg

end PTZ.R263

end

