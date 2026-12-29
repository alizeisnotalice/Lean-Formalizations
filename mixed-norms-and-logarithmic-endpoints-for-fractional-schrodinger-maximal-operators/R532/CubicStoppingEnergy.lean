module
public import R532.CubicStoppingRunLoss

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform Metric
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem cubic_schwartz_square_integrable (f:CubicSchwartz):Integrable (fun x=>‖f x‖^2):=
  (f.memLp 2 (by norm_num) volume).integrable_norm_pow (p:=2) (by norm_num)

theorem cubic_schwartz_square_finite (f:CubicSchwartz):(∫⁻x,ENNReal.ofReal (‖f x‖^2))≠∞:=by
  have h:=(cubic_schwartz_square_integrable f).hasFiniteIntegral
  unfold HasFiniteIntegral at h
  simpa only [Real.eNorm_eq_ofReal_abs,abs_pow,abs_norm] using h.ne

theorem CubicStopRun.energy_succ {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ):
    (∫ x:ℝ,‖W (R.state (j+1)).raw x‖^2)=
      (∫ x:ℝ,‖W (R.state j).raw x‖^2)+(∫ x:ℝ,‖W (R.increment j) x‖^2):=by
  let f:=W (R.state j).raw
  let g:=W (R.increment j)
  rw [R.raw_succ,map_add]
  change (∫x:ℝ,‖(f+g) x‖^2)=(∫x:ℝ,‖f x‖^2)+(∫x:ℝ,‖g x‖^2)
  rw [←SchwartzMap.integral_norm_sq_fourier (f+g),←SchwartzMap.integral_norm_sq_fourier f,
    ←SchwartzMap.integral_norm_sq_fourier g,←integral_add (cubic_schwartz_square_integrable (𝓕 f)) (cubic_schwartz_square_integrable (𝓕 g))]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [FourierTransform.fourier_add,SchwartzMap.add_apply]
  have hZero:(𝓕 f) ξ=0 ∨ (𝓕 g) ξ=0:=by
    by_cases h:|ξ|  <  S.lo j
    · right;exact (R.step j).1.2.1 ξ (Or.inl h)
    · left
      cases j with
      |zero=>simp [f,R.initial_raw]
      |succ k=>
        apply R.prefix_support
        have hS:=S.band_sep k
        have hHi:0 < S.hi k:=(S.band_pos k).trans_le (S.band_nonempty k)
        linarith [le_of_not_gt h]
  rcases hZero with h|h  <;>  simp [h]

theorem CubicStopRun.energy_eq {S W U A M}(R:CubicStopRun S W U A M)(n:ℕ):
    (∫ x:ℝ,‖W (R.state n).raw x‖^2)=∑j∈Finset.range n,∫x:ℝ,‖W (R.increment j) x‖^2:=by
  induction n with
  |zero=>simp [R.initial_raw]
  |succ n ih=>rw [R.energy_succ,ih,Finset.sum_range_succ]

theorem cubicHLKernel_mass {s:ℝ}(hs:0 < s)(x:ℝ):
    (∫⁻y:ℝ,ENNReal.ofReal (cubicHLKernel s x y)) ≤ ENNReal.ofReal 16:=by
  have hGood:x∉cubicHLBad (fun _=>1) 1:=by
    rintro ⟨r,hr,h⟩
    simpa using h
  simpa using cubicHLKernel_majorization (fun _=>1) measurable_const hs (by norm_num:0 < (1:ℝ)) x hGood

theorem cubic_envelope_square {B a:ℝ}(hB:0 ≤ B)(ha:0 ≤ a)(f:CubicSchwartz)
    (hf:∀x,‖f x‖ ≤ a/(1+max 0 (|x|-B))):
    (∫x:ℝ,‖f x‖^2) ≤ 64*(B+1)*a^2:=by
  let s:=B+1
  have hs:0 < s:=by dsimp [s];linarith
  have hK:∀x:ℝ,‖f x‖^2 ≤ 4*s*a^2*cubicHLKernel s 0 x:=by
    intro x
    let u:=max 0 (|x|-B)
    have hu:0 ≤ u:=le_max_left _ _
    have hx:|x| ≤ B+u:=by dsimp [u];linarith [le_max_right 0 (|x|-B)]
    have hS:1+dist (0:ℝ) x/s ≤ 2*(1+u):=by
      rw [Real.dist_eq,zero_sub,abs_neg]
      have h1:|x|/s ≤ 1+u:= (div_le_iff₀ hs).mpr (by
        dsimp [s];nlinarith [mul_nonneg hB hu])
      linarith
    have hSq:(1+dist (0:ℝ) x/s)^2 ≤ 4*(1+u)^2:=by
      have H:=pow_le_pow_left₀ (show 0 ≤ 1+dist (0:ℝ) x/s by positivity) hS 2
      nlinarith only [H,show (2*(1+u))^2=4*(1+u)^2 by ring]
    have hf':‖f x‖*(1+u) ≤ a:=(le_div_iff₀ (by linarith)).mp (hf x)
    have HH:‖f x‖^2*(1+u)^2 ≤ a^2:=by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) hf' 2
    unfold cubicHLKernel
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity:s*(1+dist (0:ℝ) x/s)^2 > 0)).mpr
    calc
      _ = s*(‖f x‖^2*(1+dist (0:ℝ) x/s)^2):=by ring
      _  ≤  s*(‖f x‖^2*(4*(1+u)^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)) hs.le
      _ = s*4*(‖f x‖^2*(1+u)^2):=by ring
      _  ≤  _:=by nlinarith only [mul_le_mul_of_nonneg_left HH (by positivity:s*4 ≥ 0)]
  have hFin:cubicHLKernel s 0 = cubicHLKernel s 0:=rfl
  have hInt:=cubic_schwartz_square_integrable f
  have hL:(∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^2)) ≤ ENNReal.ofReal (64*s*a^2):=calc
    _  ≤  ∫⁻x:ℝ,ENNReal.ofReal (4*s*a^2)*ENNReal.ofReal (cubicHLKernel s 0 x):=by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←ENNReal.ofReal_mul (by positivity:0 ≤ 4*s*a^2)]
      exact ENNReal.ofReal_le_ofReal (hK x)
    _=ENNReal.ofReal (4*s*a^2)*(∫⁻x:ℝ,ENNReal.ofReal (cubicHLKernel s 0 x)):=by
      exact lintegral_const_mul _ (by unfold cubicHLKernel;fun_prop)
    _  ≤  ENNReal.ofReal (4*s*a^2)*ENNReal.ofReal 16:=by gcongr;exact cubicHLKernel_mass hs 0
    _ = _:=by rw [←ENNReal.ofReal_mul (by positivity:0 ≤ 4*s*a^2)];congr 1;ring
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun x=>sq_nonneg _))] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL

theorem CubicStopRun.energy_bound {S W U A M}(R:CubicStopRun S W U A M)(n:ℕ):
    (∫x:ℝ,‖W (R.state n).raw x‖^2) ≤ 64*(S.B+1)*∑j∈Finset.range n,(S.amp j)^2:=by
  rw [R.energy_eq,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj=>cubic_envelope_square S.B_pos.le (S.amp_nonneg j)
    (W (R.increment j)) (R.step j).1.2.2.1)

end
end R532
