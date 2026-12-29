module
public import R532.Gliding.CubicPacketPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap
noncomputable section

def cubicBumpRaw (δ x:ℝ):ℝ:=glideCutoff (2*x/δ)
def cubicBumpMass (δ:ℝ):ℝ:=∫x,cubicBumpRaw δ x
def cubicBump (δ x:ℝ):ℝ:=cubicBumpRaw δ x/cubicBumpMass δ

theorem cubicBumpRaw_smooth (δ:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicBumpRaw δ):=
  glideCutoff_smooth.comp (by fun_prop)

theorem cubicBumpRaw_zero {δ x:ℝ}(hδ:0<δ)(hx:δ≤|x|):
    cubicBumpRaw δ x=0:=by
  unfold cubicBumpRaw
  apply glideCutoff_zero
  rw [abs_div,abs_of_pos hδ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (le_div_iff₀ hδ).mpr (by linarith)

theorem cubicBumpRaw_compact {δ:ℝ}(hδ:0<δ):HasCompactSupport (cubicBumpRaw δ):=by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  by_contra! h
  exact hx (cubicBumpRaw_zero hδ (by
    by_contra! h'
    exact h ⟨(abs_lt.mp h').1.le,(abs_lt.mp h').2.le⟩))

theorem cubicBumpRaw_integrable {δ:ℝ}(hδ:0<δ):Integrable (cubicBumpRaw δ):=
  (cubicBumpRaw_smooth δ).continuous.integrable_of_hasCompactSupport (cubicBumpRaw_compact hδ)

theorem cubicBumpMass_pos {δ:ℝ}(hδ:0<δ):0<cubicBumpMass δ:=by
  unfold cubicBumpMass
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x:=0) (cubicBumpRaw_smooth δ).continuous (cubicBumpRaw_compact hδ)
  · exact fun x=>(glideCutoff_bounds _).1
  · have H':cubicBumpRaw δ 0=1:=by unfold cubicBumpRaw;rw [mul_zero,zero_div,glideCutoff_one (by norm_num)]
    rw [H'];norm_num

theorem cubicBump_nonneg {δ:ℝ}(hδ:0<δ)(x:ℝ):0≤cubicBump δ x:=
  div_nonneg (glideCutoff_bounds _).1 (cubicBumpMass_pos hδ).le

theorem cubicBump_smooth (δ:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicBump δ):=
  (cubicBumpRaw_smooth δ).div_const _

theorem cubicBump_zero {δ x:ℝ}(hδ:0<δ)(hx:δ≤|x|):cubicBump δ x=0:=by unfold cubicBump;rw [cubicBumpRaw_zero hδ hx,zero_div]

theorem cubicBump_compact {δ:ℝ}(hδ:0<δ):HasCompactSupport (cubicBump δ):=by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  by_contra! h
  exact hx (cubicBump_zero hδ (by
    by_contra! h'
    exact h ⟨(abs_lt.mp h').1.le,(abs_lt.mp h').2.le⟩))

theorem cubicBump_integral {δ:ℝ}(hδ:0<δ):∫x,cubicBump δ x=1:=by
  unfold cubicBump
  rw [integral_div]
  change cubicBumpMass δ/cubicBumpMass δ=1
  exact div_self (cubicBumpMass_pos hδ).ne'

theorem cubicBump_interval_integral {δ:ℝ}(hδ:0<δ):∫x in -δ..δ,cubicBump δ x=1:=by
  rw [← cubicBump_integral hδ]
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  by_contra! h
  exact hx (cubicBump_zero hδ (by by_contra! h';exact h ⟨(abs_lt.mp h').1,(abs_lt.mp h').2.le⟩))

def cubicBumpComplex (δ x:ℝ):ℂ:=(cubicBump δ x:ℂ)
theorem cubicBumpComplex_smooth (δ:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicBumpComplex δ):=
  Complex.ofRealCLM.contDiff.comp (cubicBump_smooth δ)

theorem cubicBumpComplex_bounds (δ:ℝ):∃C≥0,∀x∈Icc (-δ) δ,
    ‖cubicBumpComplex δ x‖≤C∧‖deriv (cubicBumpComplex δ) x‖≤C∧‖deriv (deriv (cubicBumpComplex δ)) x‖≤C:=by
  have hC:=cubicBumpComplex_smooth δ
  obtain ⟨C₀,h₀⟩:=isCompact_Icc.exists_bound_of_continuousOn hC.continuous.continuousOn
  obtain ⟨C₁,h₁⟩:=isCompact_Icc.exists_bound_of_continuousOn (hC.continuous_deriv (by norm_num)).continuousOn
  have hD:ContDiff ℝ (⊤:ℕ∞) (deriv (cubicBumpComplex δ)):=hC.deriv'
  obtain ⟨C₂,h₂⟩:=isCompact_Icc.exists_bound_of_continuousOn (hD.continuous_deriv (by norm_num)).continuousOn
  refine ⟨max 0 (max C₀ (max C₁ C₂)),le_max_left _ _,?_⟩
  intro x hx
  exact ⟨(h₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h₁ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (h₂ x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem cubicBumpComplex_boundary {δ:ℝ}(hδ:0<δ):
    cubicBumpComplex δ (-δ)=0 ∧ cubicBumpComplex δ δ=0 ∧
    deriv (cubicBumpComplex δ) (-δ)=0 ∧ deriv (cubicBumpComplex δ) δ=0:=by
  have hX:∀x,δ≤|x|→cubicBumpComplex δ x=0:=fun x hx=>by simp [cubicBumpComplex,cubicBump_zero hδ hx]
  refine ⟨hX _ (by simp [abs_of_pos hδ]),hX _ (by simp [abs_of_pos hδ]),?_,?_⟩
  · have hEq:EqOn (cubicBumpComplex δ) (fun _=>0) (Iic (-δ)):=fun x hx=>hX x (by rw [abs_of_nonpos (by linarith [hx.out])];linarith [hx.out])
    have H:HasDerivWithinAt (cubicBumpComplex δ) 0 (Iic (-δ)) (-δ):=
      (hasDerivWithinAt_const _ _ _).congr hEq (hX _ (by simp [abs_of_pos hδ]))
    have HD:HasDerivWithinAt (cubicBumpComplex δ) (deriv (cubicBumpComplex δ) (-δ)) (Iic (-δ)) (-δ):=(cubicBumpComplex_smooth δ).differentiable (by norm_num) (-δ) |>.hasDerivAt.hasDerivWithinAt
    exact (HD.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans (H.derivWithin (uniqueDiffWithinAt_Iic _))
  · have hEq:EqOn (cubicBumpComplex δ) (fun _=>0) (Ici δ):=fun x hx=>hX x (by rw [abs_of_nonneg (hδ.le.trans hx)];exact hx)
    have H:HasDerivWithinAt (cubicBumpComplex δ) 0 (Ici δ) δ:=
      (hasDerivWithinAt_const _ _ _).congr hEq (hX _ (by simp [abs_of_pos hδ]))
    have HD:HasDerivWithinAt (cubicBumpComplex δ) (deriv (cubicBumpComplex δ) δ) (Ici δ) δ:=(cubicBumpComplex_smooth δ).differentiable (by norm_num) δ |>.hasDerivAt.hasDerivWithinAt
    exact (HD.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (H.derivWithin (uniqueDiffWithinAt_Ici _))

end
end R532
