module

public import Gap.Recovery.AnnulusTime

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set
open scoped ContDiff Topology

def displacementBump (d r : ℝ) : ℝ :=
  Real.smoothTransition ((r+2*d)/d) * Real.smoothTransition ((2*d-r)/d)

def displacementWindow (c C r : ℝ) : ℝ :=
  Real.smoothTransition ((r-c/2)/(c/4)) * Real.smoothTransition ((2*C-r)/(C/2))

def displacementFirstPrimitive (d z v : ℝ) : ℝ :=
  ∫ r in z..v, displacementBump d (r-z)

def displacementDerivative (c C d z v : ℝ) : ℝ :=
  displacementWindow c C v * displacementFirstPrimitive d z v

def displacementPrimitive (c C d z v : ℝ) : ℝ :=
  ∫ r in z..v, displacementDerivative c C d z r

theorem displacementBump_smooth (d : ℝ) : ContDiff ℝ ∞ (displacementBump d) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem displacementWindow_smooth (c C : ℝ) : ContDiff ℝ ∞ (displacementWindow c C) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem displacementBump_bounds (d r : ℝ) : 0 ≤ displacementBump d r ∧ displacementBump d r ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  unfold displacementBump
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by simpa only [one_mul] using Real.smoothTransition.le_one _)

theorem displacementWindow_bounds (c C r : ℝ) :
    0 ≤ displacementWindow c C r ∧ displacementWindow c C r ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  unfold displacementWindow
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by simpa only [one_mul] using Real.smoothTransition.le_one _)

theorem displacementBump_zero {d r : ℝ} (hd : 0 < d) (hr : r ∉ Ioo (-2*d) (2*d)) :
    displacementBump d r = 0 := by
  unfold displacementBump
  by_cases h : r ≤ -2*d
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), zero_mul]
  · have he : 2*d ≤ r := le_of_not_gt fun hp => hr ⟨lt_of_not_ge h,hp⟩
    have hz : Real.smoothTransition ((2*d-r)/d) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    rw [hz, mul_zero]

theorem displacementWindow_zero {c C v : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : v ∉ Ioo (c/2) (2*C)) : displacementWindow c C v = 0 := by
  unfold displacementWindow
  by_cases h : v ≤ c/2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  · have he : 2*C ≤ v := le_of_not_gt fun hp => hv ⟨lt_of_not_ge h,hp⟩
    have hz : Real.smoothTransition ((2*C-v)/(C/2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [hz, mul_zero]

theorem displacementBump_one {d r : ℝ} (hd : 0 < d) (hr : |r| ≤ d) : displacementBump d r = 1 := by
  have hr' := abs_le.mp hr
  have hL : 1 ≤ (r+2*d)/d := (le_div_iff₀ hd).mpr (by linarith [hr'.1])
  have hR : 1 ≤ (2*d-r)/d := (le_div_iff₀ hd).mpr (by linarith [hr'.2])
  rw [displacementBump, Real.smoothTransition.one_of_one_le hL,
    Real.smoothTransition.one_of_one_le hR, one_mul]

theorem displacementWindow_one {c C v : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : v ∈ Icc (3*c/4) (3*C/2)) : displacementWindow c C v = 1 := by
  have hL : 1 ≤ (v-c/2)/(c/4) := (le_div_iff₀ (by positivity)).mpr (by linarith [hv.1])
  have hR : 1 ≤ (2*C-v)/(C/2) := (le_div_iff₀ (by positivity)).mpr (by linarith [hv.2])
  rw [displacementWindow, Real.smoothTransition.one_of_one_le hL,
    Real.smoothTransition.one_of_one_le hR, one_mul]

theorem primitive_bound_of_interval_support {f : ℝ → ℝ} (hf : Continuous f) {a b M u v : ℝ}
    (hab : a ≤ b) (_hM : 0 ≤ M) (hBound : ∀ r, |f r| ≤ M)
    (hSupp : ∀ r ∉ Ioo a b, f r = 0) :
    |∫ r in u..v, f r| ≤ M * (b-a) := by
  have hFun : (Ioo a b).indicator (fun r => |f r|) = fun r => |f r| := by
    apply indicator_eq_self.2
    intro r hr
    by_contra hn
    exact hr (by change |f r| = 0; rw [hSupp r hn, abs_zero])
  have hJ : IntegrableOn (fun r => |f r|) (Ioo a b) :=
    (hf.abs.intervalIntegrable a b).1.mono_set Ioo_subset_Ioc_self
  have hBoundInt : (∫ r in uIoc u v ∩ Ioo a b, |f r|) ≤
      ∫ r in Ioo a b, |f r| := by
    exact setIntegral_mono_set (hJ) (Eventually.of_forall fun r => abs_nonneg _)
      (Eventually.of_forall fun r (hr : r ∈ uIoc u v ∩ Ioo a b) => hr.2)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ r in uIoc u v, |f r| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc (a := u) (b := v) (f := f))
    _ ≤ ∫ r in Ioo a b, |f r| := by
      rw [← setIntegral_indicator measurableSet_Ioo, hFun] at hBoundInt
      exact hBoundInt
    _ ≤ ∫ _ : ℝ in Ioo a b, M :=
      setIntegral_mono_on hJ (integrableOn_const (by simp)) measurableSet_Ioo
        (fun r _ => hBound r)
    _ = _ := by simp [integral_const, Real.volume_Ioo, Measure.real, ENNReal.toReal_ofReal, sub_nonneg.mpr hab, mul_comm]

theorem primitive_hasDerivAt_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun v => ∫ r in a..v, f r) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_smooth_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun v => ∫ r in a..v, f r) := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (primitive_hasDerivAt_of_continuous hf.continuous a x).differentiableAt, ?_⟩
  rw [show deriv (fun v => ∫ r in a..v, f r) = f from
    funext fun x => (primitive_hasDerivAt_of_continuous hf.continuous a x).deriv]
  exact hf

theorem displacementFirstPrimitive_hasDerivAt (d z v : ℝ) :
    HasDerivAt (displacementFirstPrimitive d z) (displacementBump d (v-z)) v := by
  exact primitive_hasDerivAt_of_continuous
    ((displacementBump_smooth d).continuous.comp (continuous_id.sub continuous_const)) z v

theorem displacementDerivative_smooth (c C d z : ℝ) :
    ContDiff ℝ ∞ (displacementDerivative c C d z) :=
  (displacementWindow_smooth c C).mul
    (primitive_smooth_of_smooth ((displacementBump_smooth d).comp (contDiff_id.sub contDiff_const)) z)

theorem displacementPrimitive_smooth (c C d z : ℝ) :
    ContDiff ℝ ∞ (displacementPrimitive c C d z) :=
  primitive_smooth_of_smooth (displacementDerivative_smooth c C d z) z

theorem displacementPrimitive_deriv (c C d z : ℝ) :
    deriv (displacementPrimitive c C d z) = displacementDerivative c C d z :=
  funext fun v => (primitive_hasDerivAt_of_continuous
    (displacementDerivative_smooth c C d z).continuous z v).deriv

theorem displacementPrimitive_second (c C d z v : ℝ) :
    deriv (deriv (displacementPrimitive c C d z)) v =
      deriv (displacementWindow c C) v * displacementFirstPrimitive d z v +
      displacementWindow c C v * displacementBump d (v-z) := by
  rw [displacementPrimitive_deriv]
  have h := ((displacementWindow_smooth c C).differentiable (by simp) v).hasDerivAt
  exact (h.mul (displacementFirstPrimitive_hasDerivAt d z v)).deriv

theorem displacementFirstPrimitive_abs_le {d : ℝ} (hd : 0 < d) (z v : ℝ) :
    |displacementFirstPrimitive d z v| ≤ 4*d := by
  have hBound (r : ℝ) : |displacementBump d (r-z)| ≤ 1 := by
    rw [abs_of_nonneg (displacementBump_bounds d (r-z)).1]
    exact (displacementBump_bounds d (r-z)).2
  have hSupp (r : ℝ) (hr : r ∉ Ioo (z-2*d) (z+2*d)) : displacementBump d (r-z) = 0 := by
    apply displacementBump_zero hd
    intro h
    exact hr ⟨by linarith [h.1], by linarith [h.2]⟩
  have h := primitive_bound_of_interval_support
    ((displacementBump_smooth d).continuous.comp (continuous_id.sub continuous_const))
      (show z-2*d ≤ z+2*d by linarith) zero_le_one hBound hSupp (u := z) (v := v)
  have he : 1 * (z + 2*d - (z-2*d)) = 4*d := by ring
  rw [he] at h
  exact h

theorem displacementDerivative_abs_le {d : ℝ} (hd : 0 < d) (c C z v : ℝ) :
    |displacementDerivative c C d z v| ≤ 4*d := by
  have hw := displacementWindow_bounds c C v
  unfold displacementDerivative
  rw [abs_mul, abs_of_nonneg hw.1]
  calc
    _ ≤ 1 * |displacementFirstPrimitive d z v| := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact displacementFirstPrimitive_abs_le hd z v

theorem displacementPrimitive_abs_le {c C d : ℝ} (hc : 0 < c) (hC : c ≤ C) (hd : 0 < d) (z v : ℝ) :
    |displacementPrimitive c C d z v| ≤ (8*C)*d := by
  have h := primitive_bound_of_interval_support (displacementDerivative_smooth c C d z).continuous
    (show c/2 ≤ 2*C by linarith [hc,hC]) (show 0 ≤ 4*d by positivity)
    (displacementDerivative_abs_le hd c C z)
    (fun r hr => by rw [displacementDerivative, displacementWindow_zero hc (hc.trans_le hC) hr, zero_mul])
    (u := z) (v := v)
  have h' : 4*d*(2*C-c/2) ≤ (8*C)*d := by
    nlinarith [mul_nonneg hd.le hc.le]
  exact h.trans h'

theorem displacementWindow_deriv_bound {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, |deriv (displacementWindow c C) v| ≤ M ∧
      (v ∉ Icc (c/2) (2*C) → deriv (displacementWindow c C) v = 0) := by
  have hCont := (displacementWindow_smooth c C).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (c/2) (2*C))
    hCont.continuousOn
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hZero (v : ℝ) (hv : v ∉ Icc (c/2) (2*C)) : deriv (displacementWindow c C) v = 0 := by
    have hOp : IsOpen (Icc (c/2) (2*C))ᶜ := isClosed_Icc.isOpen_compl
    have he : displacementWindow c C =ᶠ[𝓝 v] fun _ => (0 : ℝ) :=
      (show ∀ᶠ r : ℝ in 𝓝 v, r ∉ Icc (c/2) (2*C) from hOp.mem_nhds hv).mono
        fun r hr => displacementWindow_zero hc (hc.trans_le hC) fun hr' => hr (Ioo_subset_Icc_self hr')
    rw [he.deriv_eq, deriv_const]
  refine ⟨M,hM,fun v => ⟨?_, hZero v⟩⟩
  by_cases hv : v ∈ Icc (c/2) (2*C)
  · rw [← Real.norm_eq_abs]
    exact (hB v hv).trans (le_max_left _ _)
  · rw [hZero v hv, abs_zero]
    exact hM

/-- The actual smooth narrow displacement primitive in the proof of M.30.
All three bounds use one constant after fixing the amplitude window,
uniformly in the center z and the tolerance d. -/
theorem narrow_displacement_primitive {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℝ), 0 < d → d < c/8 → ∀ z ∈ Icc c C,
      let H := displacementPrimitive c C d z
      ContDiff ℝ ∞ H ∧ H z = 0 ∧
      ∀ v, |H v| ≤ K*d ∧ |deriv H v| ≤ K*d ∧
        (v ∉ Icc (c/2) (2*C) → deriv H v = 0) ∧
        (if |v-z| ≤ d then 1 else 0) -
           K*d*(if v ∈ Icc (c/2) (2*C) then 1 else 0) ≤ deriv (deriv H) v := by
  obtain ⟨M,hM,hD⟩ := displacementWindow_deriv_bound hc hC
  let K := max (8*C) (max 4 (4*M))
  have h₄ : (4 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hM' : 4*M ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by linarith, ?_⟩
  intro d hd hs z hz
  refine ⟨displacementPrimitive_smooth c C d z, intervalIntegral.integral_same, ?_⟩
  intro v
  rw [displacementPrimitive_deriv]
  refine ⟨(displacementPrimitive_abs_le hc hC hd z v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le),
    (displacementDerivative_abs_le hd c C z v).trans (mul_le_mul_of_nonneg_right h₄ hd.le),
    ?_, ?_⟩
  · intro hv
    rw [displacementDerivative, displacementWindow_zero hc (hc.trans_le hC)
      (fun h => hv (Ioo_subset_Icc_self h)), zero_mul]
  have hNear (hv : |v-z| ≤ d) : v ∈ Icc (3*c/4) (3*C/2) := by
    have h := abs_le.mp hv
    exact ⟨by linarith [h.1,hz.1], by linarith [h.2,hz.2]⟩
  have hPos : (if |v-z| ≤ d then 1 else 0) ≤
      displacementWindow c C v * displacementBump d (v-z) := by
    by_cases hv : |v-z| ≤ d
    · simp only [hv, ite_true, displacementWindow_one hc (hc.trans_le hC) (hNear hv),
        displacementBump_one hd hv, mul_one, le_rfl]
    · simp only [hv, ite_false]
      exact mul_nonneg (displacementWindow_bounds c C v).1 (displacementBump_bounds d (v-z)).1
  have h₂ := displacementPrimitive_second c C d z v
  rw [displacementPrimitive_deriv] at h₂
  rw [h₂]
  by_cases hv : v ∈ Icc (c/2) (2*C)
  · simp only [hv, ite_true, mul_one]
    have hErrAbs : |deriv (displacementWindow c C) v * displacementFirstPrimitive d z v| ≤ K*d := by
      rw [abs_mul]
      have h := mul_le_mul (hD v).1 (displacementFirstPrimitive_abs_le hd z v) (abs_nonneg _) hM
      exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hM' hd.le])
    linarith only [hPos, neg_abs_le (deriv (displacementWindow c C) v * displacementFirstPrimitive d z v), hErrAbs]
  · simp only [hv, ite_false, mul_zero, sub_zero, (hD v).2 hv, zero_mul, zero_add, hPos]

end YauGap.Recovery
