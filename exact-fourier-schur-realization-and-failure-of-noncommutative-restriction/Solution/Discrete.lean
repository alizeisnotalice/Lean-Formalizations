module

public import Solution.CoordinateTrace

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

namespace DiscreteBridge
open R407
open scoped InnerProductSpace ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

attribute [local instance] slBorelTwo freeDisc freeCount wordCount

abbrev W := FreeRankTwo
abbrev E := GroupHilbert W
abbrev L := Hilbert (Measure.count : Measure FreeSub) 1
abbrev T := E →L[ℂ] E
abbrev μ := ampMeasure (Measure.count : Measure FreeSub) 1

lemma ae_to_all {P : FreeSub × Fin 1 → Prop} (h : ∀ᵐ z ∂μ, P z) (z : FreeSub × Fin 1) :
    P z := by
  have h' : ∀ᵐ x ∂(Measure.count : Measure FreeSub), ∀ᵐ i ∂(Measure.count : Measure (Fin 1)),
      P (x,i) := Measure.ae_ae_of_ae_prod h
  exact Measure.ae_count_iff.mp (Measure.ae_count_iff.mp h' z.1) z.2

lemma energy (u : L) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u))]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.stronglyMeasurable u).aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

lemma reindex (u : FreeSub × Fin 1 → ℂ) :
    (∫⁻ z, ‖u z‖ₑ ^ 2 ∂μ) =
      ∑' w : W, ENNReal.ofReal (‖u (freeEquiv w, 0)‖ ^ 2) := by
  have hm : Measurable u := measurable_of_countable _
  unfold μ ampMeasure
  rw [lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable, lintegral_count,
    ← freeEquiv.toEquiv.tsum_eq]
  simp [lintegral_count, tsum_fintype, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

def coordinates (u : L) : E :=
  ⟨fun w => u (freeEquiv w,0), memℓp_gen (by
    have h := ENNReal.summable_toReal
      (f := fun w : W => ENNReal.ofReal (‖u (freeEquiv w,0)‖ ^ 2))
      (by rw [← reindex u, ← energy]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two] using h)⟩

lemma norm_sq (x : E) : ‖x‖ ^ 2 = ∑' w, ‖x w‖ ^ 2 := by
  rw [_root_.lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]

lemma energy_words (x : E) :
    ∑' w, ENNReal.ofReal (‖x w‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [norm_sq, ENNReal.ofReal_tsum_of_nonneg]
  · intro i; positivity
  · simpa using (_root_.lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

def toWords : L →ₗᵢ[ℂ] E where
  toFun := coordinates
  map_add' := by
    intro u v
    apply _root_.lp.ext
    funext w
    exact ae_to_all (P := fun z => (u + v) z = u z + v z) (Lp.coeFn_add u v) (freeEquiv w,0)
  map_smul' := by
    intro c u
    apply _root_.lp.ext
    funext w
    exact ae_to_all (P := fun z => (c • u) z = c • u z) (Lp.coeFn_smul c u) (freeEquiv w,0)
  norm_map' := by
    intro u
    have h : ENNReal.ofReal (‖coordinates u‖ ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
      rw [energy u, reindex]
      exact (energy_words (coordinates u)).symm
    have he := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at he
    change ‖coordinates u‖ = ‖u‖
    nlinarith [norm_nonneg (coordinates u), norm_nonneg u]

lemma onto : Function.Surjective toWords := by
  intro x
  let g : FreeSub × Fin 1 → ℂ := fun z => x (freeEquiv.symm z.1)
  have he : (∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ) < ⊤ := by
    rw [reindex]
    simpa only [g, MulEquiv.symm_apply_apply, energy_words] using
      (show (∑' i, ENNReal.ofReal (‖x i‖ ^ 2)) < ⊤ by rw [energy_words]; exact ENNReal.ofReal_lt_top)
  have hm : MemLp g 2 μ := by
    apply (memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).mpr
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (measurable_of_countable g).aestronglyMeasurable]
    simp only [eLpNorm', ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) he.ne
  refine ⟨hm.toLp g, ?_⟩
  apply _root_.lp.ext
  funext w
  change hm.toLp g (freeEquiv w,0) = x w
  rw [ae_to_all (P := fun z => hm.toLp g z = g z) hm.coeFn_toLp]
  simp [g]

def U : E ≃ₗᵢ[ℂ] L := (LinearIsometryEquiv.ofSurjective toWords onto).symm

lemma U_apply (x : E) (w : W) : U x (freeEquiv w,0) = x w :=
  congrArg (fun v : E => v w) (U.symm_apply_apply x)

lemma U_symm_apply (u : L) (w : W) : U.symm u w = u (freeEquiv w,0) := rfl

def scalar (f : W → ℂ) : Kernels FreeSub 1 := fun _ _ g => f (freeEquiv.symm g)

/-- Counting measure becomes an absolutely summable series, with no
averaging factor at matrix level one. -/
lemma integral_words (a : W → ℂ) (ha : Summable a) :
    (∫ g : FreeSub, a (freeEquiv.symm g) ∂Measure.count) = ∑' w, a w := by
  have hi : Integrable (fun g : FreeSub => a (freeEquiv.symm g)) Measure.count :=
    integrable_count_iff.mpr (freeEquiv.symm.toEquiv.summable_iff.mpr ha.norm)
  rw [integral_countable hi]
  simpa using freeEquiv.symm.toEquiv.tsum_eq a

lemma convolution_words {f : W → ℂ} {B : T}
    (hs : ∀ (u : E) (w : W), Summable (fun a => f a * u (a⁻¹ * w)))
    (hb : ∀ (u : E) (w : W), B u w = ∑' a, f a * u (a⁻¹ * w)) :
    Convolution (discrete FreeSub) (scalar f) (U.conjStarAlgEquiv B) := by
  intro u
  apply Eventually.of_forall
  rintro ⟨g,i⟩
  obtain ⟨w,rfl⟩ := freeEquiv.surjective g
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change U (B (U.symm u)) (freeEquiv w,0) =
    ∑ j : Fin 1, ∫ a : FreeSub, f (freeEquiv.symm a) * u (a⁻¹ * freeEquiv w,j) ∂Measure.count
  rw [U_apply, hb, ← integral_words _ (hs (U.symm u) w), Fin.sum_univ_one]
  simp only [U_symm_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

lemma polynomial (f : W →₀ ℂ) :
    Convolution (discrete FreeSub) (scalar f) (U.conjStarAlgEquiv (groupAlgebraOp f)) := by
  apply convolution_words
  · intro u w
    exact summable_of_ne_finset_zero (s := f.support)
      fun a ha => by rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
  · intro u w
    rw [groupAlgebraOp_apply, tsum_eq_sum (s := f.support)]
    intro a ha
    rw [Finsupp.notMem_support_iff.mp ha, zero_mul]

def rightShift (a : W) : E →ₗᵢ[ℂ] E where
  toFun x := ⟨fun w => x (w * a⁻¹), memℓp_gen (by
    exact (Equiv.mulRight a⁻¹).summable_iff.mpr
      ((_root_.lp.memℓp x).summable (by norm_num)))⟩
  map_add' := by intro x y; apply _root_.lp.ext; rfl
  map_smul' := by intro c x; apply _root_.lp.ext; rfl
  norm_map' := by
    intro x
    rw [_root_.lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      _root_.lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact (Equiv.mulRight a⁻¹).tsum_eq (fun t : W => ‖x t‖ ^ (2 : ℝ≥0∞).toReal)

def point (a : W) : E := _root_.lp.single 2 a (1 : ℂ)

lemma right_delta (a : W) : rightShift a deltaIdentity = point a := by
  apply _root_.lp.ext
  funext w
  change (deltaIdentity : E) (w * a⁻¹) = point a w
  by_cases hw : w = a
  · subst w
    simp [deltaIdentity, point]
  · rw [point, _root_.lp.single_apply_ne _ _ _ hw, deltaIdentity,
      _root_.lp.single_apply_ne _ _ _ (mt mul_inv_eq_one.mp hw)]

lemma right_commute (A : T) (ha : A ∈ groupVN W) (a : W) :
    Commute A (rightShift a).toContinuousLinearMap := by
  have h : (rightShift a).toContinuousLinearMap ∈
      Set.centralizer (Set.range (leftRegular (Γ := W))) := by
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    apply ContinuousLinearMap.ext
    intro x
    apply _root_.lp.ext
    funext w
    change x (g⁻¹ * w * a⁻¹) = x (g⁻¹ * (w * a⁻¹))
    rw [mul_assoc]
  change A ∈ (groupVN W : Set T) at ha
  rw [groupVN_carrier] at ha
  exact (Set.mem_centralizer_iff.mp ha _ h).symm

lemma point_eval (x : E) (w : W) : ⟪point w, x⟫_ℂ = x w := by
  rw [point, _root_.lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- A commuting operator is convolution by its first column. Absolute
summability of each row against a vector follows from the Hilbert sum. -/
lemma row_sum (B : T) (hc : ∀ a, Commute B (rightShift a).toContinuousLinearMap)
    (u : E) (w : W) :
    HasSum (fun a => B deltaIdentity a * u (a⁻¹ * w)) (B u w) := by
  let e := (Equiv.inv W).trans (Equiv.mulRight w)
  have h := _root_.lp.hasSum_inner (𝕜 := ℂ) (ContinuousLinearMap.adjoint B (point w)) u
  rw [ContinuousLinearMap.adjoint_inner_left, point_eval] at h
  have he := e.hasSum_iff.mpr h
  refine he.congr_fun ?_
  intro a
  let t := a⁻¹ * w
  have heval : ⟪(ContinuousLinearMap.adjoint B (point w)) t, (1 : ℂ)⟫_ℂ =
      B deltaIdentity a := by
    rw [← _root_.lp.inner_single_right]
    change ⟪ContinuousLinearMap.adjoint B (point w), point t⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left, point_eval, ← right_delta]
    have ht := congrArg (fun S : T => S deltaIdentity w) (hc t).eq
    change B (rightShift t deltaIdentity) w = B deltaIdentity (w * t⁻¹) at ht
    simpa [t, mul_assoc] using ht
  change B deltaIdentity a * u t =
    ⟪(ContinuousLinearMap.adjoint B (point w)) t, u t⟫_ℂ
  rw [← heval]
  simp [RCLike.inner_apply, mul_comm]

lemma scalar_mem (x : E) :
    MemLp (fun g : FreeSub => x (freeEquiv.symm g)) 2 Measure.count ∧
    eLpNorm (fun g : FreeSub => x (freeEquiv.symm g)) 2 Measure.count ^ 2 =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  let f : FreeSub → ℂ := fun g => x (freeEquiv.symm g)
  have he : (eLpNorm f 2 Measure.count) ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (measurable_of_countable f).aestronglyMeasurable]
    simp only [eLpNorm', ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
    rw [lintegral_count, ← freeEquiv.toEquiv.tsum_eq]
    simp only [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),f,MulEquiv.symm_apply_apply]
    have hf (w : W) : freeEquiv.symm (freeEquiv.toEquiv w) = w := freeEquiv.symm_apply_apply w
    simp_rw [hf] <;> exact energy_words x
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).mpr ?_, he⟩
  apply lt_top_iff_ne_top.mpr
  intro h
  rw [h, ENNReal.top_pow (by norm_num : 2 ≠ 0)] at he
  exact ENNReal.ofReal_ne_top he.symm

lemma delta_value (a : FreeSub) :
    U deltaIdentity (a,0) = if a = 1 then 1 else 0 := by
  obtain ⟨w,rfl⟩ := freeEquiv.surjective a
  rw [U_apply]
  by_cases hw : w = 1
  · simp [hw, deltaIdentity]
  · rw [deltaIdentity, _root_.lp.single_apply_ne _ _ _ hw]
    simp [hw]

lemma first_column {f : Kernels FreeSub 1} {B : T}
    (h : Convolution (discrete FreeSub) f (U.conjStarAlgEquiv B)) (g : FreeSub) :
    f 0 0 g = B deltaIdentity (freeEquiv.symm g) := by
  have he := ae_to_all (h (U deltaIdentity)) (g,0)
  change U (B (U.symm (U deltaIdentity))) (g,0) =
    ∑ j : Fin 1, ∫ a : FreeSub, f 0 j a * U deltaIdentity (a⁻¹ * g,j) ∂Measure.count at he
  rw [U.symm_apply_apply, Fin.sum_univ_one] at he
  have hfun : (fun a : FreeSub => f 0 0 a * U deltaIdentity (a⁻¹ * g,0)) =
      ({g} : Set FreeSub).indicator (f 0 0) := by
    funext a
    rw [delta_value]
    simp [Set.indicator, eq_comm, inv_mul_eq_one]
  rw [hfun, integral_indicator (measurableSet_singleton g), integral_singleton,
    count_real_singleton, one_smul] at he
  rw [← he, ← U_apply (B deltaIdentity) (freeEquiv.symm g), MulEquiv.apply_symm_apply]

lemma weight (A B : T) (hroot : positiveRoot (U.conjStarAlgEquiv A) = U.conjStarAlgEquiv B)
    (hB : ∀ a, Commute B (rightShift a).toContinuousLinearMap) :
    plancherel (discrete FreeSub) (U.conjStarAlgEquiv A) =
      ENNReal.ofReal (‖B deltaIdentity‖ ^ 2) := by
  have hm := scalar_mem (B deltaIdentity)
  unfold plancherel
  rw [hroot]
  apply le_antisymm
  · have hc := convolution_words (f := B deltaIdentity) (B := B)
      (fun u w => (row_sum B hB u w).summable) (fun u w => (row_sum B hB u w).tsum_eq.symm)
    refine iInf_le_of_le (scalar (B deltaIdentity)) (iInf_le_of_le ⟨fun _ _ => hm.1, hc⟩ ?_)
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    exact hm.2.le
  · refine le_iInf fun f => le_iInf fun hf => ?_
    rw [Fin.sum_univ_one, Fin.sum_univ_one, funext (first_column hf.2)]
    exact hm.2.ge

/-- The operator modulus in the challenge has the same functional calculus
as the adjoint-product convention on the finite group algebra. -/
lemma power_formula {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (A : Y →L[ℂ] Y) {p : ℝ} (hp : 0 < p) :
    modulusPower A p = cfc (fun t : ℝ => t ^ (p / 2)) (star A * A) := by
  change (CFC.sqrt (star A * A)) ^ p = _
  rw [CFC.sqrt_eq_rpow, CFC.rpow_rpow_of_exponent_nonneg _ _ _
    (by norm_num) hp.le (star_mul_self_nonneg A),
    show (1 / 2 : ℝ) * p = p / 2 by ring, CFC.rpow_eq_cfc_real (star_mul_self_nonneg A)]

lemma map_cfc (A : T) (ha : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Continuous f) :
    U.conjStarAlgEquiv (cfc f A) = cfc f (U.conjStarAlgEquiv A) :=
  StarAlgHomClass.map_cfc (S := ℂ) U.conjStarAlgEquiv f A hf.continuousOn
    (StarAlgEquiv.isometry U.conjStarAlgEquiv).continuous ha (ha.map U.conjStarAlgEquiv)

lemma map_power (A : T) {p : ℝ} (hp : 0 < p) :
    modulusPower (U.conjStarAlgEquiv A) p = U.conjStarAlgEquiv (modulusPower A p) := by
  rw [power_formula _ hp, power_formula _ hp, map_cfc _ (IsSelfAdjoint.star_mul_self A) _
    (Real.continuous_rpow_const (by positivity)), map_mul, map_star]

lemma map_root (A : T) (ha : 0 ≤ A) :
    positiveRoot (U.conjStarAlgEquiv A) = U.conjStarAlgEquiv (positiveRoot A) := by
  have ha' : 0 ≤ U.conjStarAlgEquiv A := by
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [map_mul, map_star]
    exact star_mul_self_nonneg _
  unfold positiveRoot
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real ha',
    CFC.rpow_eq_cfc_real ha]
  exact (map_cfc _ (IsSelfAdjoint.of_nonneg ha) _ (Real.continuous_rpow_const (by norm_num))).symm

lemma trace_square (A : T) (ha : 0 ≤ A) :
    (groupVectorTrace A).re = ‖positiveRoot A deltaIdentity‖ ^ 2 := by
  let B := positiveRoot A
  have hb : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have he : star B * B = A := by rw [hb.star_eq]; exact CFC.sqrt_mul_sqrt_self _ ha
  calc
    _ = (groupVectorTrace (star B * B)).re := by rw [he]
    _ = _ := by
      change (⟪(deltaIdentity : E), ContinuousLinearMap.adjoint B (B deltaIdentity)⟫_ℂ).re =
        ‖B deltaIdentity‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      change ((↑‖B deltaIdentity‖ : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma root_commute (f : W →₀ ℂ) {p : ℝ} (hp : 0 < p) (a : W) :
    Commute (positiveRoot (modulusPower (groupAlgebraOp f) p))
      (rightShift a).toContinuousLinearMap := by
  let A := groupAlgebraOp f
  have h : star A * A ∈ groupVN W :=
    mul_mem (star_mem (groupAlgebraOp_mem_groupVN f)) (groupAlgebraOp_mem_groupVN f)
  have hc := (right_commute _ h a).cfc_real (fun t : ℝ => t ^ (p / 2))
  have hn : 0 ≤ modulusPower A p := CFC.rpow_nonneg
  unfold positiveRoot
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hn, power_formula _ hp]
  exact hc.cfc_real _

theorem kernelNorm_polynomial (f : W →₀ ℂ) {p : ℝ} (hp : 0 < p) :
    kernelNorm (discrete FreeSub) p (scalar f) = ENNReal.ofReal (groupCoreLp p f) := by
  let A := groupAlgebraOp f
  let H := modulusPower A p
  have hn : 0 ≤ H := CFC.rpow_nonneg
  have he : groupCoreLp p f = (‖positiveRoot H deltaIdentity‖ ^ 2) ^ (1 / p : ℝ) := by
    change (groupVectorTrace (cfc (fun t : ℝ => t ^ (p / 2)) (star A * A))).re ^ (1 / p) =
      (‖positiveRoot H deltaIdentity‖ ^ 2) ^ (1 / p : ℝ)
    rw [← power_formula A hp, trace_square H hn]
  rw [kernelNorm_eq (polynomial f), lp, map_power _ hp,
    weight H (positiveRoot H) (map_root H hn) (root_commute f hp), he,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]

lemma core_nonneg (f : W →₀ ℂ) {p : ℝ} (hp : 0 < p) : 0 ≤ groupCoreLp p f := by
  unfold groupCoreLp
  change 0 ≤ (groupVectorTrace (cfc (fun t : ℝ => t ^ (p/2)) (star (groupAlgebraOp f) * groupAlgebraOp f))).re ^ (1/p)
  rw [← power_formula _ hp]
  have hm : 0 ≤ modulusPower (groupAlgebraOp f) p := CFC.rpow_nonneg
  rw [trace_square _ hm]
  positivity

lemma scalar_continuous (f : W →₀ ℂ) (i j : Fin 1) :
    Continuous (scalar f i j) ∧ HasCompactSupport (scalar f i j) := by
  refine ⟨continuous_of_discreteTopology,
    HasCompactSupport.of_support_subset_isCompact
      (f.support.finite_toSet.image freeEquiv).isCompact ?_⟩
  intro g hg
  exact ⟨freeEquiv.symm g, Finsupp.mem_support_iff.mpr (Function.mem_support.mp hg),
    freeEquiv.apply_symm_apply g⟩

end DiscreteBridge

section
open DiscreteBridge R407

/-- The subgroup conclusion of Corollary 1.2, with the counting-measure
convolution norm and the infimum over all L² square-root kernels. -/
theorem phase_discrete_unbounded (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    fourier (discrete FreeSub) p (restrictSymbol phase) 1 = ⊤ := by
  by_contra hn
  have ht := lt_top_iff_ne_top.mpr hn
  unfold fourier at ht
  obtain ⟨C, hC⟩ := iInf_lt_iff.mp ht
  obtain ⟨hb, hfin⟩ := iInf_lt_iff.mp hC
  have hp' : 0 < p := zero_lt_one.trans hp
  obtain ⟨f, hf⟩ := phase_core_unbounded p hp hp2 C.toReal ENNReal.toReal_nonneg
  let g := fourierCoefficients (fun w => restrictSymbol phase (freeEquiv w)) f
  have he : (fun i j a => restrictSymbol phase a * scalar f i j a) = scalar g := by
    funext i j a
    simp only [g, scalar, fourierCoefficients_apply, MulEquiv.apply_symm_apply]
  have h := hb (scalar f) (scalar_continuous f)
    (by rw [kernelNorm_polynomial f hp']; exact ENNReal.ofReal_lt_top)
  rw [he, kernelNorm_polynomial f hp', kernelNorm_polynomial g hp'] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top).ne h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (core_nonneg f hp'),
    ENNReal.toReal_ofReal (core_nonneg g hp')] at hr
  exact (not_lt_of_ge hr) hf

end

/- This fragment additionally imports R407.ActualPaperImage. Insert after
the original finite Schatten identity inside PalomarR407. -/

end PalomarR407
