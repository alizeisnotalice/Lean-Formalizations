module
public import R532.ActualKernelTruncationDerivatives

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualSmoothMul_deriv (f g:ℝ→ℝ)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g):
    deriv (f*g)=deriv f*g+f*deriv g:=by
  funext x
  exact (((hf.differentiable (by simp) x).hasDerivAt).mul ((hg.differentiable (by simp) x).hasDerivAt)).deriv

theorem actualSmoothMul_second (f g:ℝ→ℝ)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(x:ℝ):
    deriv (deriv (f*g)) x=deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x:=by
  rw [actualSmoothMul_deriv f g hf hg]
  have hdf:ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp hf).2
  have hdg:ContDiff ℝ ∞ (deriv g):=(contDiff_infty_iff_deriv.mp hg).2
  have H:=(((hdf.differentiable (by simp) x).hasDerivAt.mul (hg.differentiable (by simp) x).hasDerivAt).add
    ((hf.differentiable (by simp) x).hasDerivAt.mul (hdg.differentiable (by simp) x).hasDerivAt))
  rw [H.deriv]
  ring

def actualTruncatedFarHigh (χ:ℝ→ℝ)(M s γ κ τ:ℝ):ℝ→ℝ:=
  actualTruncation χ M*actualFarHigh s γ κ τ

theorem actualTruncatedFarHigh_smooth (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(M s γ κ τ:ℝ):
    ContDiff ℝ ∞ (actualTruncatedFarHigh χ M s γ κ τ):=
  (actualTruncation_smooth χ hχ M).mul (actualFarHigh_smooth s γ κ τ)

theorem actualTruncatedFarHigh_decay {s:ℝ}(hs:0<s)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ){S:ℝ}(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0):
    ∃A:ℝ,0<A∧∀M≥1,∀x≥1,
      |actualTruncatedFarHigh χ M s γ κ τ x|≤A*x^(-s/2)∧
      |deriv (actualTruncatedFarHigh χ M s γ κ τ) x|≤A*x^(-s/2-1)∧
      |deriv (deriv (actualTruncatedFarHigh χ M s γ κ τ)) x|≤A*x^(-s/2-2):=by
  obtain ⟨C,hC,hB⟩:=actualTruncation_derivative_bounds χ hχ hS hχS
  obtain ⟨D,hD,hD'⟩:=actualFarHigh_decay_bounds hs γ κ τ
  refine ⟨4*C*D,by positivity,fun M hM x hx=>?_⟩
  let f:=actualTruncation χ M
  let g:=actualFarHigh s γ κ τ
  have hf:ContDiff ℝ ∞ f:=actualTruncation_smooth χ hχ M
  have hg:ContDiff ℝ ∞ g:=actualFarHigh_smooth s γ κ τ
  have hx0:0<x:=zero_lt_one.trans_le hx
  have H:=hB M hM x
  have H':=hD' x hx
  have hp1:x^(-s/2-1)=x^(-s/2)/x:=by rw [Real.rpow_sub hx0,Real.rpow_one]
  have hp2:x^(-s/2-2)=x^(-s/2)/x^2:=by rw [Real.rpow_sub hx0,Real.rpow_two]
  have h0:0≤x^(-s/2):=Real.rpow_nonneg hx0.le _
  have h1:0≤x^(-s/2-1):=Real.rpow_nonneg hx0.le _
  have h2:0≤x^(-s/2-2):=Real.rpow_nonneg hx0.le _
  have hF:|f x|≤C:=H.1
  have hdF:|deriv f x|≤C/x:=(H.2.2.2 hx).1
  have hddF:|deriv (deriv f) x|≤C/x^2:=(H.2.2.2 hx).2
  have hG:|g x|≤D*x^(-s/2):=H'.1
  have hdG:|deriv g x|≤D*x^(-s/2-1):=H'.2.1
  have hddG:|deriv (deriv g) x|≤D*x^(-s/2-2):=H'.2.2
  change |f x*g x|≤_ ∧ |deriv (f*g) x|≤_ ∧ |deriv (deriv (f*g)) x|≤_
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hF hG (abs_nonneg _) hC.le).trans (by nlinarith only [mul_nonneg (mul_nonneg hC.le hD.le) h0])
  · rw [actualSmoothMul_deriv f g hf hg]
    change |deriv f x*g x+f x*deriv g x|≤_
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have H1:=mul_le_mul hdF hG (abs_nonneg _) (div_nonneg hC.le hx0.le)
    have H2:=mul_le_mul hF hdG (abs_nonneg _) hC.le
    calc
      _≤(C/x)*(D*x^(-s/2))+C*(D*x^(-s/2-1)):=add_le_add H1 H2
      _=2*C*D*x^(-s/2-1):=by rw [hp1];ring
      _≤_:=by nlinarith only [mul_nonneg (mul_nonneg hC.le hD.le) h1]
  · rw [actualSmoothMul_second f g hf hg]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    have H1:=mul_le_mul hddF hG (abs_nonneg _) (div_nonneg hC.le (sq_nonneg x))
    have H2:=mul_le_mul (mul_le_mul_of_nonneg_left hdF (by norm_num : (0:ℝ)≤2)) hdG (abs_nonneg _) (by positivity)
    have H3:=mul_le_mul hF hddG (abs_nonneg _) hC.le
    calc
      _≤(C/x^2)*(D*x^(-s/2))+2*(C/x)*(D*x^(-s/2-1))+C*(D*x^(-s/2-2)):=add_le_add (add_le_add H1 H2) H3
      _=_:=by rw [hp1,hp2];ring

/-- Uniform true high-frequency smooth cutoff bound, with no endpoint
terms (the compact cutoff vanishes on a neighborhood of M*(S+1)). -/
theorem actualTruncatedFarHigh_bound {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ){S:ℝ}(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0):
    ∃C:ℝ,0<C∧∀M≥1,∀δ:ℝ,δ=1∨δ= -1→∀t:ℝ,|t| ≤1→∀r≥1,
      ‖∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFarHighWave α δ s γ κ τ t r x‖≤C/r^2:=by
  obtain ⟨A,hA,hB⟩:=actualTruncatedFarHigh_decay hs γ κ τ χ hχ hS hχS
  let l:=(1-α)⁻¹
  refine ⟨A*(l^2+5*l^3+3*l^4)/(s/2+1),by dsimp[l];positivity,fun M hM δ hδ t ht r hr=>?_⟩
  let b:=M*(S+1)
  let w:=actualTruncatedFarHigh χ M s γ κ τ
  have hM0:0<M:=zero_lt_one.trans_le hM
  have hb:1≤b:=one_le_mul_of_one_le_of_one_le hM (by linarith)
  have hw:ContDiff ℝ ∞ w:=actualTruncatedFarHigh_smooth χ hχ M s γ κ τ
  let f:=actualTruncation χ M
  let g:=actualFarHigh s γ κ τ
  have hf:=actualTruncation_smooth χ hχ M
  have hg:=actualFarHigh_smooth s γ κ τ
  have h0:=actualFarHigh_zero_jet s γ κ τ
  have hEnd:=actualTruncation_zero_jet χ hM0 hχS (x:=b) (by dsimp[b];nlinarith)
  have hw1:w 1=0:=by change f 1*g 1=0;rw [show g 1=0 from h0.1,mul_zero]
  have hwb:w b=0:=by change f b*g b=0;rw [show f b=0 from hEnd.1,zero_mul]
  have hdw1:deriv w 1=0:=by
    change deriv (f*g) 1=0
    rw [actualSmoothMul_deriv f g hf hg]
    change deriv f 1*g 1+f 1*deriv g 1=0
    rw [show g 1=0 from h0.1,show deriv g 1=0 from h0.2,mul_zero,mul_zero,add_zero]
  have hdwb:deriv w b=0:=by
    change deriv (f*g) b=0
    rw [actualSmoothMul_deriv f g hf hg]
    change deriv f b*g b+f b*deriv g b=0
    rw [show f b=0 from hEnd.1,show deriv f b=0 from hEnd.2.1,zero_mul,zero_mul,add_zero]
  let F:=fun x:ℝ=>(w x:ℂ)*actualPhaseExp (actualEnvelopePhase α (δ*r) t) x
  have hF:Continuous F:=(Complex.continuous_ofReal.comp hw.continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (actualEnvelopePhase_continuous hα (δ*r) t)).mul continuous_const))
  have h0int:(∫x in (0:ℝ)..1,F x)=0:=by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hbump:actualFarBump x=1:= (actualFarBump.eventuallyEq_one_of_mem_ball (by
      change dist x 0<2
      rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
      linarith [hx.2])).eq_of_nhds
    have H:g x=0:=by simp [g,actualFarHigh,hbump]
    have H':w x=0:=by change f x*g x=0;rw [H,mul_zero]
    simp [F,H']
  have hEq:(∫x in 0..b,(actualTruncation χ M x:ℂ)*actualFarHighWave α δ s γ κ τ t r x)=∫x in 0..b,F x:=by
    apply intervalIntegral.integral_congr
    intro x hx
    unfold F actualFarHighWave
    change (f x:ℂ)*((g x:ℂ)*actualPhaseExp _ x)=((f x*g x:ℝ):ℂ)*actualPhaseExp _ x
    push_cast;ring
  rw [hEq,←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1) (hF.intervalIntegrable 1 b),h0int,zero_add]
  exact actualFar_compact_high hα hα1 hs hδ hr ht hb hA w hw (hB M hM) hw1 hwb hdw1 hdwb

end
end R532
