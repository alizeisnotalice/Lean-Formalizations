module
public import R545.ActualGaussianWeightedFresnel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 7000000

def chirpPhase {d:ℕ}(x ξ:EVec d):ℂ :=
  Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)

theorem chirpPhase_norm {d:ℕ}(x ξ:EVec d):‖chirpPhase x ξ‖=1:=by
  unfold chirpPhase
  exact Complex.norm_exp_ofReal_mul_I _

theorem chirpPhase_sub {d:ℕ}(x y z:EVec d):
    chirpPhase x (y-z)=chirpPhase x y*chirpPhase x (-z):=by
  unfold chirpPhase
  rw[←Complex.exp_add]
  congr 1
  simp[inner_sub_right,inner_neg_right]
  push_cast
  ring

theorem chirpPhase_neg_swap {d:ℕ}(x y:EVec d):
    chirpPhase x (-y)=chirpPhase y (-x):=by
  unfold chirpPhase
  rw[inner_neg_right,inner_neg_right,real_inner_comm]

theorem chirpPhase_continuous {d:ℕ}:Continuous (fun z:EVec d×EVec d=>chirpPhase z.1 z.2):=by
  unfold chirpPhase
  fun_prop

/-- Literal product Fourier convolution, proven by inversion of the
actual Schwartz factor and absolutely integrable Fubini. The other
factor is only assumed integrable (no transform integrability needed). -/
theorem actual_chirp_product_fourier {d:ℕ}(a:SchwartzMap (EVec d) ℂ)
    (g:EVec d → ℂ) (hg:Integrable g) (ξ:EVec d):
    𝓕 (fun x=>a x*g x) ξ = ∫η, (𝓕 a) η*𝓕 g (ξ-η):=by
  let b:SchwartzMap (EVec d) ℂ:=𝓕 a
  have ha(x:EVec d):a x=∫η,chirpPhase x (-η)*b η:=by
    have hh:𝓕⁻ (b:EVec d → ℂ) x=a x:=by
      change (𝓕⁻ (𝓕 (a:EVec d→ℂ))) x=a x
      exact congrFun (a.continuous.fourierInv_fourier_eq a.integrable (𝓕 a).integrable) x
    rw[Real.fourierInv_eq_fourier_neg,Real.fourier_eq'] at hh
    rw[←hh]
    apply integral_congr_ae
    filter_upwards with η
    rw[chirpPhase_neg_swap]
    rfl
  let H:EVec d×EVec d → ℂ:=fun z=>chirpPhase z.1 (ξ-z.2)*b z.2*g z.1
  have hH:Integrable H (volume.prod volume):=by
    apply (hg.norm.mul_prod b.integrable.norm).mono
    · unfold H
      exact ((chirpPhase_continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        (b.continuous.comp continuous_snd).aestronglyMeasurable).mul
        hg.aestronglyMeasurable.comp_fst
    · filter_upwards with z
      simp[H,chirpPhase_norm,norm_mul,mul_comm]
  rw[Real.fourier_eq']
  calc
    _ = ∫x,∫η,H (x,η):=by
      apply integral_congr_ae
      filter_upwards with x
      rw[ha x,smul_eq_mul,←integral_mul_const,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with η
      change chirpPhase x ξ*(chirpPhase x (-η)*b η*g x)=H (x,η)
      dsimp[H];rw[chirpPhase_sub]
      ring
    _ = ∫η,∫x,H (x,η):=integral_integral_swap hH
    _ = _:=by
      apply integral_congr_ae
      filter_upwards with η
      rw[Real.fourier_eq',←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw[smul_eq_mul]
      change H (x,η)=b η*(chirpPhase x (ξ-η)*g x)
      unfold H
      ring

/-- Actual weighted L1 control of a Schwartz Fourier amplitude for any
real nonnegative power. -/
theorem actual_schwartz_weighted_integrable {d:ℕ}(a:SchwartzMap (EVec d) ℂ)
    {α:ℝ}(hα:0≤α):
    Integrable (fun x=>(1+‖x‖)^α*‖a x‖):=by
  let m:=⌈α⌉₊
  have hM:0≤(2:ℝ)^α:=by positivity
  have hInt:Integrable (fun x:EVec d=>(2:ℝ)^α*(‖a x‖+‖x‖^m*‖a x‖)):=by
    apply Integrable.const_mul
    apply a.integrable.norm.add
    exact a.integrable_pow_mul volume m
  apply hInt.mono (by fun_prop)
  filter_upwards with x
  rw[Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  by_cases hx:‖x‖≤1
  · have h1:(1+‖x‖)^α≤(2:ℝ)^α:=Real.rpow_le_rpow (by positivity) (by linarith) hα
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤‖x‖^m*‖a x‖ by positivity)) hM)
  · have h1:1≤‖x‖:=le_of_not_ge hx
    have ht:(1+‖x‖)^α≤(2*‖x‖)^α:=Real.rpow_le_rpow (by positivity) (by linarith) hα
    rw[Real.mul_rpow (by norm_num) (norm_nonneg _)] at ht
    have h2:‖x‖^α≤‖x‖^m:=by rw[←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
    calc
      _ ≤ ((2:ℝ)^α*‖x‖^α)*‖a x‖:=mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ ≤ (2:ℝ)^α*(‖x‖^m*‖a x‖):=by rw[mul_assoc];gcongr
      _ ≤ _:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hM

/-- The physical unit-Gaussian cutoff amplitude has the same weighted
chirp bound as the exact Gaussian. The genuine compact cutoff may be any
Schwartz map, and constants are independent of t and frequency. -/
theorem actual_cutoff_chirp_weighted_all {d:ℕ}(a:SchwartzMap (EVec d) ℂ)
    {α:ℝ}(hα:0≤α)(hd:α≤(d:ℝ)/2):
    ∃ C>0,∀t:ℝ,∀ξ:EVec d,
      (1+‖ξ‖)^α*‖𝓕 (fun x=>a x*chirpGaussian 1 t x) ξ‖ ≤ C*(max 1 |t|)^(α-(d:ℝ)/2):=by
  obtain ⟨C,hC,hG⟩:=actual_unit_chirp_weighted_all (d:=d) hα hd
  let b:SchwartzMap (EVec d) ℂ:=𝓕 a
  let I:=∫η:EVec d,(1+‖η‖)^α*‖b η‖
  have hI:0≤I:=integral_nonneg fun _=>by positivity
  refine ⟨C*(I+1),by positivity,fun t ξ=>?_⟩
  have hInt:=actual_schwartz_weighted_integrable b hα
  have hCInt:Integrable (fun η:EVec d=>C*(max 1 |t|)^(α-(d:ℝ)/2)*((1+‖η‖)^α*‖b η‖)):=
    hInt.const_mul _
  rw[actual_chirp_product_fourier a _ (chirpGaussian_integrable (by norm_num)) ξ]
  have hh (η:EVec d):(1+‖ξ‖)^α*‖b η*𝓕 (chirpGaussian 1 t) (ξ-η)‖ ≤
      C*(max 1 |t|)^(α-(d:ℝ)/2)*((1+‖η‖)^α*‖b η‖):=by
    have hnorm:‖ξ‖≤‖ξ-η‖+‖η‖:=by
      simpa using norm_add_le (ξ-η) η
    have hpow:(1+‖ξ‖)^α≤((1+‖ξ-η‖)*(1+‖η‖))^α:=
      Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg (norm_nonneg (ξ-η)) (norm_nonneg η)]) hα
    rw[Real.mul_rpow (by positivity) (by positivity)] at hpow
    rw[norm_mul]
    calc
      _ ≤ ((1+‖ξ-η‖)^α*(1+‖η‖)^α)*(‖b η‖*‖𝓕 (chirpGaussian 1 t) (ξ-η)‖):=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((1+‖ξ-η‖)^α*‖𝓕 (chirpGaussian 1 t) (ξ-η)‖)*((1+‖η‖)^α*‖b η‖):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (hG t (ξ-η)) (by positivity)
  have hIntegrable:Integrable (fun η:EVec d=>(1+‖ξ‖)^α*‖b η*𝓕 (chirpGaussian 1 t) (ξ-η)‖):=by
    apply hCInt.mono
    · have hCon:=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (chirpGaussian_integrable (d:=d) (t:=t) (by norm_num:0<(1:ℝ)))
      exact (continuous_const.mul (b.continuous.mul (hCon.comp (continuous_const.sub continuous_id))).norm).aestronglyMeasurable
    · filter_upwards with η
      rw[Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
      exact hh η
  calc
    _ ≤ (1+‖ξ‖)^α*(∫η,‖b η*𝓕 (chirpGaussian 1 t) (ξ-η)‖):=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫η,(1+‖ξ‖)^α*‖b η*𝓕 (chirpGaussian 1 t) (ξ-η)‖:=integral_const_mul _ _ |>.symm
    _ ≤ ∫η,C*(max 1 |t|)^(α-(d:ℝ)/2)*((1+‖η‖)^α*‖b η‖):=integral_mono hIntegrable hCInt hh
    _ = (C*(max 1 |t|)^(α-(d:ℝ)/2))*I:=integral_const_mul _ _
    _ ≤ _:=by
      rw[show C*(I+1)*(max 1 |t|)^(α-(d:ℝ)/2)=C*(max 1 |t|)^(α-(d:ℝ)/2)*(I+1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


theorem actual_cutoff_chirp_weighted {d:ℕ}(a:SchwartzMap (EVec d) ℂ)
    {α:ℝ}(hα:0≤α)(hd:α≤(d:ℝ)/2):
    ∃ C>0,∀t:ℝ,1≤|t|→∀ξ:EVec d,
      (1+‖ξ‖)^α*‖𝓕 (fun x=>a x*chirpGaussian 1 t x) ξ‖ ≤ C*|t|^(α-(d:ℝ)/2):=by
  obtain ⟨C,hC,H⟩:=actual_cutoff_chirp_weighted_all a hα hd
  exact ⟨C,hC,fun t ht ξ=>by simpa[max_eq_right ht] using H t ξ⟩

end
end R545.Actual
