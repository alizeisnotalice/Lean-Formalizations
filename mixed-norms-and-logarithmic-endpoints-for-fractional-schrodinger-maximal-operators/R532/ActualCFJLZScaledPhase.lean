module
public import R532.ActualCFJLZOscFourierDecay
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2500000

def phaseExtensionBump:ContDiffBump (0:ℝ):=⟨5/2,11/4,by norm_num,by norm_num⟩

def phaseExtension (φ:ℝ→ℝ)(x:ℝ):ℝ:=phaseExtensionBump x*φ x

theorem phaseExtension_smooth {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain):
    ContDiff ℝ ∞ (phaseExtension φ):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈phaseDomain
  · exact (phaseExtensionBump.contDiff (n:=⊤)).contDiffAt.mul (hf.contDiffAt (phaseDomain_open.mem_nhds hx))
  · have hx':x∉Metric.closedBall 0 (11/4):=by
      intro h
      have hh:|x| ≤ 11/4:=by simpa [Real.dist_eq] using h
      apply hx
      exact abs_lt.mp (hh.trans_lt (by norm_num))
    have hz:phaseExtension φ=ᶠ[𝓝 x] 0:=by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      unfold phaseExtension
      have hy':11/4 ≤ dist y 0:=le_of_lt (lt_of_not_ge hy)
      rw [phaseExtensionBump.zero_of_le_dist hy',zero_mul]
      rfl
    exact (contDiffAt_const (𝕜:=ℝ) (n:=∞) (c:=0)).congr_of_eventuallyEq hz

theorem phaseExtension_eq_nhds (φ:ℝ→ℝ){x:ℝ}(hx:|x| < 5/2):
    phaseExtension φ=ᶠ[𝓝 x] φ:=by
  have hx':x∈Metric.ball 0 (5/2):=by simpa [Real.dist_eq] using hx
  filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
  unfold phaseExtension
  rw [phaseExtensionBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),one_mul]

def scaledPhaseReal (φ:ℝ→ℝ)(ν H s:ℝ):ℝ:=
  H^2*(phaseExtension φ (ν+s/H)-phaseExtension φ ν-deriv (phaseExtension φ) ν*s/H)

theorem scaledPhaseReal_smooth {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H:ℝ):
    ContDiff ℝ ∞ (scaledPhaseReal φ ν H):=by
  unfold scaledPhaseReal
  have hF:=phaseExtension_smooth hf
  exact contDiff_const.mul (((hF.comp (contDiff_const.add (contDiff_id.div_const H))).sub contDiff_const).sub ((contDiff_const.mul contDiff_id).div_const H))

theorem scaledPhaseReal_value_eq (φ:ℝ→ℝ){ν H s:ℝ}(hH:8 ≤ H)(hν:|ν| ≤ 2)(hs:|s| ≤ 2):
    scaledPhaseReal φ ν H s=H^2*(φ (ν+s/H)-φ ν-deriv φ ν*s/H):=by
  have hHp:0 < H:=by linarith
  have h₁:|ν+s/H| < 5/2:=by
    calc
      _ ≤ 2+2/H:=(abs_add_le _ _).trans (add_le_add hν (by rw [abs_div,abs_of_pos hHp]; gcongr))
      _ < _:=by have he:2/H ≤ 1/4:=(div_le_iff₀ hHp).2 (by linarith); linarith
  have h₂:|ν| < 5/2:=hν.trans_lt (by norm_num)
  simp only [scaledPhaseReal,(phaseExtension_eq_nhds φ h₁).eq_of_nhds,(phaseExtension_eq_nhds φ h₂).eq_of_nhds,
    (phaseExtension_eq_nhds φ h₂).deriv_eq]

theorem scaledPhaseReal_deriv (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){ν H s:ℝ}(hH:0 < H):
    deriv (scaledPhaseReal φ ν H) s=H*(deriv (phaseExtension φ) (ν+s/H)-deriv (phaseExtension φ) ν):=by
  have h₁:HasDerivAt (fun s:ℝ=>ν+s/H) (1/H) s:=by
    convert (hasDerivAt_const s ν).add ((hasDerivAt_id s).div_const H) using 1
    · funext z; rfl
    · simp
  have h₂:=((phaseExtension_smooth hf).differentiable (by simp)).differentiableAt (x:=ν+s/H) |>.hasDerivAt
  have h₃:HasDerivAt (fun s:ℝ=>phaseExtension φ (ν+s/H)) (deriv (phaseExtension φ) (ν+s/H)*(1/H)) s:=by
    convert h₂.comp s h₁ using 1
    funext z; rfl
  have h₄:HasDerivAt (fun s:ℝ=>deriv (phaseExtension φ) ν*s/H) (deriv (phaseExtension φ) ν/H) s:=by
    convert ((hasDerivAt_id s).const_mul (deriv (phaseExtension φ) ν)).div_const H using 1 <;> simp
  have hh:=((h₃.sub (hasDerivAt_const s (phaseExtension φ ν))).sub h₄).const_mul (H^2)
  have he:=hh.deriv
  change deriv (scaledPhaseReal φ ν H) s=_ at he
  rw [he]
  field_simp
  ring

theorem scaledPhaseReal_high (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){ν H s:ℝ}(hH:0 < H)
    (n:ℕ)(hn:2 ≤ n):
    iteratedDeriv n (scaledPhaseReal φ ν H) s= H^2*(H⁻¹)^n*iteratedDeriv n (phaseExtension φ) (ν+s/H):=by
  let f:=phaseExtension φ
  have hF:ContDiff ℝ ∞ f:=phaseExtension_smooth hf
  have e:(fun s:ℝ=>f (ν+s/H))=fun s=>f (ν+H⁻¹*s):=by funext z; congr 1; ring
  have hfs:ContDiff ℝ ∞ (fun s:ℝ=>f (ν+s/H)):=by fun_prop
  have hl:ContDiff ℝ ∞ (fun s:ℝ=>deriv f ν*s/H):=by fun_prop
  have hsub:ContDiff ℝ ∞ (fun s:ℝ=>f (ν+s/H)-f ν):=hfs.sub contDiff_const
  change iteratedDeriv n (fun s:ℝ=>H^2*(f (ν+s/H)-f ν-deriv f ν*s/H)) s=_
  rw [iteratedDeriv_const_mul_field]
  have hA:=iteratedDeriv_fun_sub (n:=n) (x:=s) (hsub.contDiffAt.of_le (by simp)) (hl.contDiffAt.of_le (by simp))
  have hB:=iteratedDeriv_fun_sub (n:=n) (x:=s) (hfs.contDiffAt.of_le (by simp)) (contDiffAt_const (𝕜:=ℝ) (n:=n) (c:=f ν))
  rw [hA,hB]
  have hn0:n ≠ 0:=by omega
  have hn1:n ≠ 1:=by omega
  have hconst:iteratedDeriv n (fun _:ℝ=>f ν) s=0:=by simp [iteratedDeriv_const,hn0]
  have hlin:iteratedDeriv n (fun s:ℝ=>deriv f ν*s/H) s=0:=by
    rw [iteratedDeriv_div_const,iteratedDeriv_const_mul_field]
    change deriv f ν*iteratedDeriv n id s/H=0
    simp [iteratedDeriv_id,hn0,hn1]
  rw [hconst,hlin,sub_zero,sub_zero,e]
  have hh:=iteratedDeriv_comp_const_mul (f:=fun x=>f (ν+x)) (n:=n)
    ((hF.comp (contDiff_const.add contDiff_id)).of_le (by simp)) H⁻¹
  rw [hh,iteratedDeriv_comp_const_add]
  change H^2*(H⁻¹ ^ n*iteratedDeriv n f (ν+H⁻¹*s))=_
  push_cast
  rw [show ν+H⁻¹*s=ν+s/H by ring]
  ring

theorem iteratedDeriv_complex_ofReal {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(n:ℕ):
    iteratedDeriv n (fun x=>(f x:ℂ))=fun x=>(↑(iteratedDeriv n f x:ℝ):ℂ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext x
    exact ((hf.differentiable_iteratedDeriv n (by simp)).differentiableAt.hasDerivAt.ofReal_comp).deriv

def scaledPhaseImag (φ:ℝ→ℝ)(ν H s:ℝ):ℂ:=(2*↑Real.pi*Complex.I)*(scaledPhaseReal φ ν H s:ℂ)

theorem scaledPhaseImag_smooth {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H:ℝ):
    ContDiff ℝ ∞ (scaledPhaseImag φ ν H):=by
  unfold scaledPhaseImag
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (scaledPhaseReal_smooth hf ν H))

theorem scaledPhaseImag_re (φ:ℝ→ℝ)(ν H s:ℝ):(scaledPhaseImag φ ν H s).re=0:=by simp [scaledPhaseImag,Complex.mul_re,Complex.mul_im]

theorem scaledPhaseImag_derivative_bound {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {ν H M:ℝ}(hH:8 ≤ H)(hν:|ν| ≤ 2)(hM:0 ≤ M)
    {n:ℕ}(hDer:∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 n → |iteratedDeriv j φ x| ≤ M)
    {s:ℝ}(hs:s∈Icc (-2:ℝ) 2){j:ℕ}(hj:1 ≤ j)(hjn:j≤n):
    ‖iteratedDeriv j (scaledPhaseImag φ ν H) s‖ ≤ 4*Real.pi*M:=by
  have hHp:0 < H:=by linarith
  have hs':|s| ≤ 2:=abs_le.mpr hs
  have h₁:|ν+s/H| < 5/2:=by
    calc
      _ ≤ 2+2/H:=(abs_add_le _ _).trans (add_le_add hν (by rw [abs_div,abs_of_pos hHp]; gcongr))
      _ < _:=by have he:2/H ≤ 1/4:=(div_le_iff₀ hHp).2 (by linarith); linarith
  have h₂:|ν| < 5/2:=hν.trans_lt (by norm_num)
  have hv:ν∈phaseDomain:=abs_lt.mp (h₂.trans (by norm_num))
  have hu:ν+s/H∈phaseDomain:=abs_lt.mp (h₁.trans (by norm_num))
  unfold scaledPhaseImag
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_complex_ofReal (scaledPhaseReal_smooth hf ν H)]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le]
  by_cases hj1:j=1
  · subst j
    rw [iteratedDeriv_one,scaledPhaseReal_deriv φ hf hHp,(phaseExtension_eq_nhds φ h₁).deriv_eq,
      (phaseExtension_eq_nhds φ h₂).deriv_eq,abs_mul,abs_of_pos hHp]
    have hh:=phase_slope_lipschitz (hf.of_le (by simp)) (fun x hx=>hDer x hx 2 le_rfl (le_max_left _ _)) hv hu
    rw [show ν+s/H-ν=s/H by ring,abs_div,abs_of_pos hHp] at hh
    have hh':H*|deriv φ (ν+s/H)-deriv φ ν| ≤ 2*M:=by
      calc
        _ ≤ H*(M*(|s|/H)):=mul_le_mul_of_nonneg_left hh hHp.le
        _ = M*|s|:=by field_simp
        _ ≤ _:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*Real.pi by positivity)]
  · have hj2:2 ≤ j:=by omega
    rw [scaledPhaseReal_high φ hf hHp j hj2,(phaseExtension_eq_nhds φ h₁).iteratedDeriv_eq j,
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg H),abs_of_nonneg (by positivity)]
    have hpow:(H⁻¹)^j ≤ (H⁻¹)^2:=pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ hHp).2 (by linarith)) hj2
    have hh: H^2*(H⁻¹)^j ≤ 1:=by
      calc
        _ ≤ H^2*(H⁻¹)^2:=mul_le_mul_of_nonneg_left hpow (sq_nonneg H)
        _ = _:=by field_simp
    have hprod:H^2*(H⁻¹)^j*|iteratedDeriv j φ (ν+s/H)| ≤ M:=by
      simpa using mul_le_mul hh (hDer _ hu j hj2 (hjn.trans (le_max_right _ _))) (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*Real.pi by positivity),mul_nonneg Real.pi_pos.le hM]

end
end R532.Decoupling
