module

public import R411
public import Solution.Objects

@[expose] public section

namespace PalomarR411

open Filter MeasureTheory R411
open scoped Classical ENNReal NNReal Topology

noncomputable section

variable {n m k N : ℕ} {p : ℝ}

namespace LineTransfer

/-- The two functionals in the raw estimates, before taking a unit ball. -/
private def value (p : ℝ) (u : E n → ℝ≥0∞) :=
  if p = 1 then actualWeakL1 u else actualOutputLp p u

private lemma input_eq (hp : 0 < p) {f : DInput n} (hf : Measurable f) :
    actualInputLp p f = eLpNorm f (ENNReal.ofReal p) volume := by
  rw [actualInputLp, actualOutputLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]

private lemma output_eq (hp : 0 < p) {u : E n → ℝ≥0∞} (hu : AEMeasurable u volume) :
    actualOutputLp p u = eLpNorm u (ENNReal.ofReal p) volume := by
  rw [actualOutputLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] <;> rfl

private lemma output_congr (hp : 0 < p) {u w : E n → ℝ≥0∞}
    (hu : AEMeasurable u volume) (hw : w =ᵐ[volume] u) :
    outputSize p w = value p u := by
  rw [outputSize, if_pos (hu.congr hw.symm), value]
  by_cases h : p = 1
  · rw [if_pos h, if_pos h, actualWeakL1]
    apply iSup_congr
    intro s
    congr 1
    apply measure_congr
    filter_upwards [hw] with x hx
    change (ENNReal.ofReal s.val < w x) ↔ (ENNReal.ofReal s.val < u x)
    rw [hx]
  · rw [if_neg h, if_neg h, output_eq hp hu, eLpNorm_congr_ae hw]

private lemma scale_le (hp : 0 < p) {u : E n → ℝ≥0∞} (hu : AEMeasurable u volume)
    {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal d * value p u ≤ value p (fun x => ENNReal.ofReal d * u x) := by
  unfold value
  by_cases h : p = 1
  · rw [if_pos h, if_pos h, actualWeakL1, actualWeakL1, ENNReal.mul_iSup]
    apply iSup_le
    intro s
    refine le_iSup_of_le ⟨d * s.val, mul_pos hd s.property⟩ ?_
    rw [← mul_assoc, ENNReal.ofReal_mul hd.le]
    apply mul_le_mul_right
    apply measure_mono
    intro x hx
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne'
      ENNReal.ofReal_ne_top).mpr hx
  · rw [if_neg h, if_neg h, output_eq hp hu, output_eq hp (hu.const_mul _),
      eLpNorm_const_mul_ennreal hu.aestronglyMeasurable]

private lemma scalar_norm {d : ℝ} (hd : 0 < d) : ‖(d : ℂ)‖ₑ = ENNReal.ofReal d := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]

/-- Pass from estimates on representatives to a supremum over the closed unit ball.
The same a.e. identity covers changing representatives and rescaling the lower witness. -/
private lemma unit_bounds {ι : Type*} (P : ι → Prop)
    (U T : ι → DInput n → E n → ℝ≥0∞) (hp : 0 < p)
    {c C a : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hrep : ∀ i, P i → ∀ f : DInput n, Measurable f → actualInputLp p f < ⊤ →
      AEMeasurable (U i f) volume ∧
      ∀ d : ℝ, 0 < d → ∀ g : DInput n, Measurable g → g =ᵐ[volume] (d : ℂ) • f →
        T i g =ᵐ[volume] fun x => ENNReal.ofReal d * U i f x)
    (hb : (∀ i, P i → ∀ f : DInput n, Measurable f → actualInputLp p f < ⊤ →
          value p (U i f) ≤ ENNReal.ofReal (C * a) * actualInputLp p f) ∧
      (∃ i, P i ∧ ∃ f : DInput n, Measurable f ∧ 0 < actualInputLp p f ∧
        actualInputLp p f < ⊤ ∧
        ENNReal.ofReal (c * a) * actualInputLp p f ≤ value p (U i f))) :
    comparable c C (⨆ i : {i // P i}, opSize p (T i.val)) (ENNReal.ofReal a) := by
  constructor
  · obtain ⟨i, hi, f, hf, hpos, hfin, hlo⟩ := hb.2
    obtain ⟨hM, hrep'⟩ := hrep i hi f hf hfin
    let d := (actualInputLp p f).toReal⁻¹
    have hreal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hd : 0 < d := inv_pos.mpr hreal
    have hunit : ENNReal.ofReal d * actualInputLp p f = 1 := by
      unfold d
      rw [ENNReal.ofReal_inv_of_pos hreal,
        ENNReal.ofReal_toReal hfin.ne, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
    let g := (d : ℂ) • f
    have hnorm : eLpNorm g (ENNReal.ofReal p) volume = 1 := by
      unfold g
      rw [eLpNorm_const_smul, scalar_norm hd, ← input_eq hp hf, hunit]
    have hg : MemLp g (ENNReal.ofReal p) volume :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).mpr (hnorm.trans_lt ENNReal.one_lt_top)
    have hball : ‖hg.toLp g‖ ≤ 1 := by rw [Lp.norm_toLp, hnorm, ENNReal.toReal_one]
    have hrel := hrep' d hd _ (Lp.stronglyMeasurable (hg.toLp g)).measurable hg.coeFn_toLp
    refine le_iSup_of_le ⟨i, hi⟩ ?_
    unfold opSize
    refine le_iSup_of_le (hg.toLp g) (le_iSup_of_le hball ?_)
    rw [output_congr hp (hM.const_mul _) hrel, ← ENNReal.ofReal_mul hc.le]
    calc
      ENNReal.ofReal (c * a) =
          ENNReal.ofReal d * (ENNReal.ofReal (c * a) * actualInputLp p f) := by
            rw [mul_left_comm, hunit, mul_one]
      _ ≤ ENNReal.ofReal d * value p (U i f) := mul_le_mul_right hlo _
      _ ≤ _ := scale_le hp hM hd
  · apply iSup_le
    intro i
    unfold opSize
    refine iSup_le fun f => iSup_le fun hball => ?_
    have hf := (Lp.stronglyMeasurable f).measurable
    have hfin : actualInputLp p f < ⊤ := by
      rw [input_eq hp hf]
      exact (Lp.memLp f).eLpNorm_lt_top
    have hunit : actualInputLp p f ≤ 1 := by
      rw [input_eq hp hf, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
      rw [Lp.norm_def] at hball
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hball
    obtain ⟨hM, hrep'⟩ := hrep i.val i.property f hf hfin
    have hrel : T i.val f =ᵐ[volume] U i.val f := by
      simpa using hrep' 1 one_pos f hf (by simp)
    rw [output_congr hp hM hrel, ← ENNReal.ofReal_mul hC.le]
    exact (hb.1 i.val i.property f hf hfin).trans
      ((mul_le_mul_right hunit _).trans_eq (mul_one _))

private def kind : LineOp → DirectionalKind
  | .maximal => .positive
  | .hilbert => .Hilbert
  | .truncated => .HilbertStar

private lemma line_measurable (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (v : E n) (hv : v ≠ 0) {f : DInput n} (hf : Measurable f)
    (hfin : actualInputLp p f < ⊤) (T : LineOp) :
    AEMeasurable (actualSingleOperator (kind T) v f) volume := by
  cases T with
  | maximal => exact (actualLineMax_measurable v hf).aemeasurable
  | truncated => exact actualHilbertMaxTrunc_aemeasurable_all_p v hv hf hp hp' hfin
  | hilbert =>
    have hM : AEMeasurable (actualHilbertPV v f) volume := by
      refine aemeasurable_of_tendsto_metrizable_ae (𝓝[>] (0 : ℝ))
        (f := fun r => actualHilbertTrunc v r f)
        (fun r => (actualHilbertTrunc_measurable v r hf).aemeasurable) ?_
      filter_upwards [(verified_theorem_1_1 n hn).1 v hv f hf p hp hp' hfin] with x hx
      exact actualHilbertPV_has_limit v f x hx
    exact hM.eNorm

private lemma tail_scale (v : E n) (x : E n) (d : ℝ) {f g : DInput n}
    (hx : ∀ r : ℝ, actualHilbertTrunc v r g x = actualHilbertTrunc v r ((d : ℂ) • f) x) :
    tail v g x = fun r => (d : ℂ) * actualHilbertTrunc v r f x := by
  funext r
  have he : tail v g x = fun t => actualHilbertTrunc v t g x := by
    funext t
    unfold tail actualHilbertTrunc
    simp_rw [div_eq_mul_inv, show ∀ a b : ℂ, a * b⁻¹ = b⁻¹ * a from fun _ _ => mul_comm _ _]
  rw [he]
  change actualHilbertTrunc v r g x = _
  rw [hx]
  unfold actualHilbertTrunc
  simp_rw [Pi.smul_apply, smul_eq_mul,
    show ∀ t : ℝ, (t : ℂ)⁻¹ * ((d : ℂ) * f (x - t • v)) =
      (d : ℂ) * ((t : ℂ)⁻¹ * f (x - t • v)) from fun _ => mul_left_comm _ _ _]
  rw [integral_const_mul]
  ring

private lemma line_scale (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (v : E n) (hv : v ≠ 0) {f : DInput n} (hf : Measurable f)
    (hfin : actualInputLp p f < ⊤) (T : LineOp) {d : ℝ} (hd : 0 < d)
    {g : DInput n} (hg : Measurable g) (he : g =ᵐ[volume] (d : ℂ) • f) :
    (fun x => line v g x T) =ᵐ[volume]
      fun x => ENNReal.ofReal d * actualSingleOperator (kind T) v f x := by
  have hdf : Measurable ((d : ℂ) • f) := measurable_const.smul hf
  have ht := actualHilbertTrunc_all_congr_ae v hg hdf he
  cases T with
  | maximal =>
    filter_upwards [actualLineMax_congr_ae v hg hdf he] with x hx
    have hline : line v g x .maximal = actualLineMax v g x := by
      unfold line actualLineMax
      apply iSup_congr
      intro r
      have hr : 0 < 2 * r.val := mul_pos two_pos r.property
      rw [actualLineAverage, one_div, ENNReal.ofReal_inv_of_pos hr, div_eq_mul_inv, mul_comm]
    change line v g x .maximal = ENNReal.ofReal d * actualLineMax v f x
    rw [hline, hx, actualLineMax, actualLineMax, ENNReal.mul_iSup]
    apply iSup_congr
    intro r
    unfold actualLineAverage
    simp_rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, scalar_norm hd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  | truncated =>
    filter_upwards [ht] with x hx
    change line v g x .truncated = ENNReal.ofReal d * actualHilbertMaxTrunc v f x
    rw [line, actualHilbertMaxTrunc, ENNReal.mul_iSup]
    apply iSup_congr
    intro r
    rw [tail_scale v x d hx, eNorm_mul, scalar_norm hd]
  | hilbert =>
    filter_upwards [ht, (verified_theorem_1_1 n hn).1 v hv f hf p hp hp' hfin] with x hx hPV
    have hlim : Tendsto (tail v g x) (𝓝[>] 0) (𝓝 ((d : ℂ) * actualHilbertPV v f x)) := by
      rw [tail_scale v x d hx]
      have h := actualHilbertPV_has_limit v f x hPV
      unfold HasActualHilbertPV at h
      exact h.const_mul _
    change line v g x .hilbert = ENNReal.ofReal d * ‖actualHilbertPV v f x‖ₑ
    have hex : ∃ z : ℂ, Tendsto (tail v g x) (𝓝[>] 0) (𝓝 z) := ⟨_, hlim⟩
    rw [line, if_pos hex, hlim.limUnder_eq, eNorm_mul, scalar_norm hd]

private lemma line_bounds (hn : 3 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2) (T : LineOp)
    {c C a : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hb : (∀ V : Finset (DVec n), AdmissibleDirections V N →
        ∀ f : DInput n, Measurable f → actualInputLp p f < ⊤ →
          value p (actualFiniteMax (kind T) V f) ≤ ENNReal.ofReal (C * a) * actualInputLp p f) ∧
      (∃ V : Finset (DVec n), AdmissibleDirections V N ∧
        ∃ f : DInput n, Measurable f ∧ 0 < actualInputLp p f ∧ actualInputLp p f < ⊤ ∧
          ENNReal.ofReal (c * a) * actualInputLp p f ≤ value p (actualFiniteMax (kind T) V f))) :
    comparable c C (lineSize n N p T) (ENNReal.ofReal a) := by
  have hadm : (fun V : Finset (E n) => V.card ≤ N ∧ (0 : E n) ∉ V) =
      (fun V => AdmissibleDirections V N) := by
    funext V
    apply propext
    constructor
    · exact fun h => ⟨h.1, fun v hv he => h.2 (he ▸ hv)⟩
    · exact fun h => ⟨h.1, fun hz => h.2 0 hz rfl⟩
  unfold lineSize
  rw [hadm]
  refine unit_bounds (fun V => AdmissibleDirections V N) (actualFiniteMax (kind T))
    (fun V f x => ⨆ v : ↥V, line v.val f x T) (zero_lt_one.trans_le hp) hc hC ?_ hb
  intro V hV f hf hfin
  constructor
  · exact AEMeasurable.iSup fun v : ↥V =>
      line_measurable hn hp hp' v.val (hV.2 _ v.property) hf hfin T
  · intro d hd g hg he
    filter_upwards [ae_all_iff.mpr (fun v : ↥V =>
      line_scale hn hp hp' v.val (hV.2 _ v.property) hf hfin T hd hg he)] with x hx
    rw [actualFiniteMax, ENNReal.mul_iSup]
    exact iSup_congr hx

private lemma widen {c C c' C' : ℝ} {x y : ℝ≥0∞} (h : comparable c C x y)
    (h₁ : c' ≤ c) (h₂ : C ≤ C') : comparable c' C' x y :=
  ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) y).trans h.1,
    h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) y)⟩

private lemma common_constants (X : ℕ → LineOp → ℝ≥0∞) (Y : ℕ → ℝ≥0∞)
    (h : ∀ T : LineOp, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → comparable c C (X N T) (Y N)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : LineOp,
      comparable c C (X N T) (Y N) := by
  obtain ⟨a, A, ha, hA, h₁⟩ := h .maximal
  obtain ⟨b, B, hb, hB, h₂⟩ := h .hilbert
  obtain ⟨c, C, hc, hC, h₃⟩ := h .truncated
  refine ⟨min a (min b c), max A (max B C), lt_min ha (lt_min hb hc),
    hA.trans_le (le_max_left _ _), ?_⟩
  intro N hN T
  cases T with
  | maximal => exact widen (h₁ N hN) (min_le_left _ _) (le_max_left _ _)
  | hilbert =>
    exact widen (h₂ N hN) ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  | truncated =>
    exact widen (h₃ N hN) ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

end LineTransfer

open LineTransfer

theorem theorem_1_1 (n : ℕ) (hn : 3 ≤ n) :
    (∀ p : ℝ, 1 < p → p ≤ 2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ T : LineOp, comparable c C (lineSize n N p T) (power N (e n p))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : LineOp,
      comparable c C (lineSize n N 1 T) (N : ℝ≥0∞)) := by
  obtain ⟨_, strong, weak⟩ := verified_theorem_1_1 n hn
  constructor
  · intro p hp hp'
    refine common_constants (fun N T => lineSize n N p T) (fun N => power N (e n p)) ?_
    intro T
    obtain ⟨c, C, hc, hC, h⟩ := strong (kind T) p hp hp'
    refine ⟨c, C, hc, hC, fun N hN => ?_⟩
    unfold power
    refine line_bounds hn hp.le hp' T hc hC ?_
    simpa only [value, if_neg hp.ne', e] using h N hN
  · refine common_constants (fun N T => lineSize n N 1 T) (fun N => N) ?_
    intro T
    obtain ⟨c, C, hc, hC, h⟩ := weak (kind T)
    refine ⟨c, C, hc, hC, fun N hN => ?_⟩
    rw [← ENNReal.ofReal_natCast]
    refine line_bounds hn le_rfl (by norm_num) T hc hC ?_
    simpa [value] using h N hN

namespace LineTransfer

open Metric

/-- A strict threshold on a disk integral already holds on a smaller disk. -/
private lemma smaller_disk (F : E k → ℝ≥0∞) {r : ℝ} {b : ℝ≥0∞}
    (h : b < ∫⁻ y in ball (0 : E k) r, F y) :
    ∃ s : ℝ, s < r ∧ b < ∫⁻ y in ball (0 : E k) s, F y := by
  let B := fun q : {q : ℚ // (q : ℝ) < r} => ball (0 : E k) (q.val : ℝ)
  have hdir : Directed (· ⊆ ·) B := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with hij | hji
    · exact ⟨j, ball_subset_ball hij, Set.Subset.rfl⟩
    · exact ⟨i, Set.Subset.rfl, ball_subset_ball hji⟩
  have hB : (⋃ q, B q) = ball (0 : E k) r := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun q => ball_subset_ball q.property.le
    · intro y hy
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (mem_ball.mp hy)
      exact Set.mem_iUnion.mpr ⟨⟨q, hqr⟩, mem_ball.mpr hq⟩
  rw [← hB, setLIntegral_iUnion_of_directed F hdir] at h
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp h
  exact ⟨q.val, q.property, hq⟩

/-- Lower semicontinuity in the relative topology works for every set of radii,
including sets with isolated points. -/
private lemma disk_lsc (W : ActualGrassmannian k m) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    (f : DInput m) (x : E m) :
    LowerSemicontinuous (fun r : S => actualThinAverage W r.val f x) := by
  intro r b hb
  obtain ⟨a, _, hba, ha⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  have ha' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hba)
  let F := fun y : E k => ‖f (x + actualPlaneFrame W y)‖ₑ
  have hr : 0 < r.val := hS r.property
  have hI : ENNReal.ofReal a * volume (ball (0 : E k) r.val) <
      ∫⁻ y in ball (0 : E k) r.val, F y :=
    (positiveBall_threshold (k := k) ha' hr _).mp ha
  obtain ⟨s, hsr, hs⟩ := smaller_disk F hI
  let G : S → ℝ≥0∞ := fun t =>
    ENNReal.ofReal a * (ENNReal.ofReal (t.val ^ k) * volume (ball (0 : E k) 1))
  have hG : Continuous G :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      ((ENNReal.continuous_mul_const (measure_ball_lt_top.ne :
        volume (ball (0 : E k) 1) ≠ ⊤)).comp
        (ENNReal.continuous_ofReal.comp (continuous_subtype_val.pow k)))
  have hGt (t : S) : G t = ENNReal.ofReal a * volume (ball (0 : E k) t.val) := by
    unfold G
    rw [actualThin_volume_normalizer (show 0 < t.val from hS t.property)]
  have hGr : G r < ∫⁻ y in ball (0 : E k) s, F y := by rwa [hGt]
  have hnear : ∀ᶠ t : S in 𝓝 r, s < t.val :=
    (continuous_subtype_val.tendsto r).eventually (lt_mem_nhds hsr)
  have hsmall : ∀ᶠ t : S in 𝓝 r, G t < ∫⁻ y in ball (0 : E k) s, F y :=
    (hG.tendsto r).eventually (gt_mem_nhds hGr)
  filter_upwards [hnear, hsmall] with t ht hGt'
  rw [hGt] at hGt'
  apply hba.trans
  unfold actualThinAverage
  apply (positiveBall_threshold (k := k) ha' (show 0 < t.val from hS t.property) _).mpr
  exact hGt'.trans_le (lintegral_mono_set (ball_subset_ball ht.le))

private lemma plane_measurable (V : Finset (ActualGrassmannian k m))
    {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) {f : DInput m} (hf : Measurable f) :
    Measurable (actualThinMax V S f) := by
  unfold actualThinMax
  apply Measurable.iSup
  intro W
  have heq : (fun x => ⨆ r : S, actualThinAverage W.val r.val f x) =
      (⨆ r : S, actualThinAverage W.val r.val f) := by
    funext x
    rw [iSup_apply]
  rw [heq]
  exact measurable_iSup_of_lowerSemicontinuous (f := fun r : S => actualThinAverage W.val r.val f)
    (fun r => actualThinAverage_measurable W.val r.val hf) (disk_lsc W.val hS f)

/-- The orthonormal coordinates in the raw proof carry Euclidean volume to
the intrinsic Euclidean volume on the subspace. -/
private lemma plane_eq (W : Plane k m) {s : ℝ} (hs : 0 < s) (f : DInput m) (x : E m) :
    planeAverage W s f x = actualThinAverage W s f x := by
  let L : E k ≃ₗᵢ[ℝ] W.val :=
    ((stdOrthonormalBasis ℝ W.val).reindex (finCongr W.property)).repr.symm
  have hpre : L ⁻¹' ball (0 : W.val) s = ball (0 : E k) s := by
    ext y
    simp [mem_ball, dist_zero_right, L.norm_map]
  have hvol := L.measurePreserving.setLIntegral_comp_preimage_emb
    L.toMeasurableEquiv.measurableEmbedding (fun y : W.val => ‖f (x + (y : E m))‖ₑ)
    (ball (0 : W.val) s)
  rw [hpre] at hvol
  change planeAverage W s f x = (volume (ball (0 : E k) s))⁻¹ * (∫⁻ y : E k in ball 0 s, ‖f (x + actualPlaneFrame W y)‖ₑ)
  rw [planeAverage, ← hvol, actualThin_volume_normalizer hs,
    ENNReal.ofReal_pow hs.le, mul_comm (ENNReal.ofReal s ^ k), div_eq_mul_inv, mul_comm] <;> rfl

private lemma plane_scale (W : Plane k m) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    {d : ℝ} (hd : 0 < d) {f g : DInput m} (hf : Measurable f) (hg : Measurable g)
    (he : g =ᵐ[volume] (d : ℂ) • f) :
    ∀ᵐ x ∂(volume : Measure (E m)), ∀ r : S,
      planeAverage W r.val g x = ENNReal.ofReal d * actualThinAverage W r.val f x := by
  have hdf : Measurable ((d : ℂ) • f) := measurable_const.smul hf
  have horbit : ∀ᵐ x : E m ∂volume, ∀ᵐ y : E k ∂volume,
      g (x + actualPlaneFrame W y) = ((d : ℂ) • f) (x + actualPlaneFrame W y) := by
    have hM : MeasurableSet {z : E k × E m |
        g (z.2 + actualPlaneFrame W z.1) = ((d : ℂ) • f) (z.2 + actualPlaneFrame W z.1)} := by
      have hmap : Measurable (fun z : E k × E m => z.2 + actualPlaneFrame W z.1) :=
        measurable_snd.add ((actualPlaneFrame W).continuous.measurable.comp measurable_fst)
      exact measurableSet_eq_fun (hg.comp hmap) (hdf.comp hmap)
    apply (Measure.ae_ae_comm hM).mp
    filter_upwards with y
    have htrans := measurePreserving_add_right (volume : Measure (E m)) (actualPlaneFrame W y)
    exact ae_eq_comp htrans.measurable.aemeasurable (by rw [htrans.map_eq]; exact he)
  filter_upwards [horbit] with x hx
  intro r
  rw [plane_eq W (hS r.property)]
  unfold actualThinAverage
  rw [mul_left_comm (ENNReal.ofReal d), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, eNorm_mul, scalar_norm hd]

private lemma plane_bounds (hp : 0 < p) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    {c C a : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hb : (∀ V : Finset (ActualGrassmannian k m), V.card ≤ N →
        ∀ f : DInput m, Measurable f → actualInputLp p f < ⊤ →
          value p (actualThinMax V S f) ≤ ENNReal.ofReal (C * a) * actualInputLp p f) ∧
      (∃ V : Finset (ActualGrassmannian k m), V.card ≤ N ∧
        ∃ f : DInput m, Measurable f ∧ 0 < actualInputLp p f ∧ actualInputLp p f < ⊤ ∧
          ENNReal.ofReal (c * a) * actualInputLp p f ≤ value p (actualThinMax V S f))) :
    comparable c C (planeSize m k N p S) (ENNReal.ofReal a) := by
  refine unit_bounds (fun V : Finset (ActualGrassmannian k m) => V.card ≤ N)
    (fun V => actualThinMax V S)
    (fun V f x => ⨆ W : ↥V, ⨆ r : S, planeAverage W.val r.val f x) hp hc hC ?_ hb
  intro V _ f hf _
  refine ⟨(plane_measurable V hS hf).aemeasurable, ?_⟩
  intro d hd g hg he
  filter_upwards [ae_all_iff.mpr (fun W : ↥V => plane_scale W.val hS hd hf hg he)] with x hx
  rw [actualThinMax, ENNReal.mul_iSup]
  apply iSup_congr
  intro W
  rw [ENNReal.mul_iSup]
  exact iSup_congr (hx W)

end LineTransfer

theorem theorem_1_3 (m k : ℕ) (hk : 1 ≤ k) (hc : 2 ≤ m - k) :
    (∀ p : ℝ, 1 < p → p ≤ 2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ S : Set ℝ, S.Nonempty → S ⊆ Set.Ioi 0 →
      comparable c C (planeSize m k N p S) (power N (e (m - k + 1) p))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ S : Set ℝ, S.Nonempty → S ⊆ Set.Ioi 0 →
      comparable c C (planeSize m k N 1 S) (N : ℝ≥0∞)) := by
  obtain ⟨strong, weak⟩ := verified_theorem_1_3 m k hk (by omega)
  constructor
  · intro p hp hp'
    obtain ⟨c, C, hc', hC, h⟩ := strong p hp hp'
    refine ⟨c, C, hc', hC, ?_⟩
    intro N hN S hne hS
    have he : e (m - k + 1) p = (((m - k + 1 : ℕ) / p - 1) / (m - k : ℕ)) := by
      unfold e
      rw [show ((m - k + 1 : ℕ) : ℝ) - 1 = ((m - k : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]]
    rw [he, power]
    refine plane_bounds (zero_lt_one.trans hp) hS hc' hC ?_
    simpa only [value, if_neg hp.ne'] using h N hN S hne hS
  · obtain ⟨c, C, hc', hC, h⟩ := weak
    refine ⟨c, C, hc', hC, ?_⟩
    intro N hN S hne hS
    rw [← ENNReal.ofReal_natCast]
    refine plane_bounds one_pos hS hc' hC ?_
    simpa [value] using h N hN S hne hS

end

end PalomarR411
