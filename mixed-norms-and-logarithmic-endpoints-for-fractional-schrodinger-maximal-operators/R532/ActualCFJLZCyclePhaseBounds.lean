module
public import R532.ActualCFJLZTrueGroup

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def phaseExtensionSchwartz:SchwartzMap ℝ ℝ:=
  phaseExtensionBump.hasCompactSupport.toSchwartzMap (phaseExtensionBump.contDiff (n:=⊤))

theorem phaseExtensionBump_deriv_bound (n:ℕ)(x:ℝ):
    |iteratedDeriv n phaseExtensionBump x| ≤ (SchwartzMap.seminorm ℝ 0 n) phaseExtensionSchwartz:=by
  have h:=SchwartzMap.le_seminorm ℝ 0 n phaseExtensionSchwartz x
  have he:(phaseExtensionSchwartz:ℝ→ℝ)=phaseExtensionBump:=by funext x; rfl
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,he] using h

def phaseExtensionBound (M:ℝ)(n:ℕ):ℝ:=
  ∑i∈Finset.range (n+1),(n.choose i:ℝ)*(SchwartzMap.seminorm ℝ 0 i) phaseExtensionSchwartz*M

theorem phaseExtensionBound_nonneg {M:ℝ}(hM:0 ≤ M)(n:ℕ):0 ≤ phaseExtensionBound M n:=
  Finset.sum_nonneg fun i hi=>by positivity

theorem phaseExtension_deriv_uniform {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {M:ℝ}(hM:0 ≤ M)(n:ℕ)
    (hφ:∀x∈phaseDomain,∀j≤n,|iteratedDeriv j φ x| ≤ M)(x:ℝ):
    |iteratedDeriv n (phaseExtension φ) x| ≤ phaseExtensionBound M n:=by
  by_cases hx:x∈phaseDomain
  · have hb:ContDiffAt ℝ n (phaseExtensionBump:ℝ→ℝ) x:=
      (phaseExtensionBump.contDiff (n:=⊤)).contDiffAt.of_le (by simp)
    have hp:ContDiffAt ℝ n φ x:=(hf.contDiffAt (phaseDomain_open.mem_nhds hx)).of_le (by simp)
    rw [show phaseExtension φ=(fun x=>phaseExtensionBump x*φ x) by funext x; rfl,iteratedDeriv_fun_mul hb hp]
    rw [←Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    unfold phaseExtensionBound
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (phaseExtensionBump_deriv_bound i x) (Nat.cast_nonneg _))
      (hφ x hx (n-i) (Nat.sub_le _ _)) (abs_nonneg _) (by positivity)
  · have hx':x∉Metric.closedBall 0 (11/4):=by
      intro h
      have hh:|x| ≤ 11/4:=by simpa [Real.dist_eq] using h
      exact hx (abs_lt.mp (hh.trans_lt (by norm_num)))
    have hz:phaseExtension φ=ᶠ[𝓝 x] 0:=by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have hy':11/4 ≤ dist y 0:=le_of_lt (lt_of_not_ge hy)
      change phaseExtensionBump y*φ y=0
      rw [phaseExtensionBump.zero_of_le_dist hy',zero_mul]
    rw [hz.iteratedDeriv_eq,iteratedDeriv_const_zero,abs_zero]
    exact phaseExtensionBound_nonneg hM n

def cycleDerivativeBound (M:ℝ)(n:ℕ):ℝ:=twoPi^n*phaseExtensionBound M n/twoPi

theorem cycleDerivativeBound_nonneg {M:ℝ}(hM:0 ≤ M)(n:ℕ):0 ≤ cycleDerivativeBound M n:=by
  unfold cycleDerivativeBound
  exact div_nonneg (mul_nonneg (pow_nonneg twoPi_pos.le _) (phaseExtensionBound_nonneg hM _)) twoPi_pos.le

theorem cyclePhase_deriv_uniform {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    {M:ℝ}(hM:0 ≤ M)(n:ℕ)(hφ:∀x∈phaseDomain,∀j≤n,|iteratedDeriv j φ x| ≤ M)(u:ℝ):
    |iteratedDeriv n (cyclePhase φ) u| ≤ cycleDerivativeBound M n:=by
  rw [cyclePhase_iterated φ hf u n,abs_div,abs_mul,abs_of_pos twoPi_pos,abs_of_nonneg (pow_nonneg twoPi_pos.le _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (phaseExtension_deriv_uniform hf hM n hφ _) (pow_nonneg twoPi_pos.le _)) twoPi_pos.le

theorem cyclePhase_center_value (φ:ℝ→ℝ){a:ℝ}(ha:|a| ≤ 2):
    cyclePhase φ (a/twoPi)=φ a/twoPi:=by
  rw [cyclePhase,show twoPi*(a/twoPi)=a by field_simp [twoPi_pos.ne'],(phaseExtension_eq_nhds φ (ha.trans_lt (by norm_num))).eq_of_nhds]

theorem cyclePhase_center_deriv (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){a:ℝ}(ha:|a| ≤ 2):
    deriv (cyclePhase φ) (a/twoPi)=deriv φ a:=by
  rw [cyclePhase_deriv φ hf,show twoPi*(a/twoPi)=a by field_simp [twoPi_pos.ne'],(phaseExtension_eq_nhds φ (ha.trans_lt (by norm_num))).deriv_eq]

theorem cyclePhase_center_curvature (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){a:ℝ}(ha:|a| ≤ 2):
    iteratedDeriv 2 (cyclePhase φ) (a/twoPi)=twoPi*iteratedDeriv 2 φ a:=by
  rw [cyclePhase_iterated φ hf,show twoPi*(a/twoPi)=a by field_simp [twoPi_pos.ne'],
    (phaseExtension_eq_nhds φ (ha.trans_lt (by norm_num))).iteratedDeriv_eq 2]
  field_simp [twoPi_pos.ne']

end
end R532.Decoupling
