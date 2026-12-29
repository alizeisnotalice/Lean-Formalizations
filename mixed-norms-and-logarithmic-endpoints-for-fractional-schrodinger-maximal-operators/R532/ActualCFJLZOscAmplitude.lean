module
public import R532.ActualCFJLZExponentialDerivative

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2500000

abbrev LinePacket:=SchwartzMap ℝ ℂ

def compactOscAmplitude (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t:ℝ):LinePacket:=
  (hq.mul_right).toSchwartzMap
    (q.smooth'.mul (oscMultiplier_smooth hg t))

@[simp] theorem compactOscAmplitude_apply (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t x:ℝ):
    compactOscAmplitude q hq g hg t x=q x*oscMultiplier g t x:=rfl

theorem compactOscAmplitude_support {q:LinePacket}(hq:HasCompactSupport (q:ℝ→ℂ))
    (g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t:ℝ)(hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2):
    Function.support (compactOscAmplitude q hq g hg t:ℝ→ℂ)⊆Icc (-2) 2:=by
  intro x hx
  apply hS
  intro h
  apply hx
  change compactOscAmplitude q hq g hg t x=0
  simp [h]

theorem linePacket_iterated_bound (q:LinePacket)(n:ℕ)(x:ℝ):
    ‖iteratedDeriv n q x‖ ≤ (SchwartzMap.seminorm ℝ 0 n) q:=by
  have h:=SchwartzMap.le_seminorm ℝ 0 n q x
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h

theorem compactOscAmplitude_derivative_bound (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    {M:ℝ}(hM:0 ≤ M)(n:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀ (g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t x:ℝ),
      (g x).re=0 → (∀j:ℕ,1 ≤ j → j ≤ n → ‖iteratedDeriv j g x‖ ≤ M) →
      ‖iteratedDeriv n (compactOscAmplitude q hq g hg t) x‖ ≤ C*(1+|t|)^n:=by
  obtain ⟨B,hB,h⟩:=oscMultiplier_iterated_bound hM n
  let C:=∑i∈Finset.range (n+1),(n.choose i:ℝ)*(SchwartzMap.seminorm ℝ 0 i q)*B
  have hC:0 ≤ C:=Finset.sum_nonneg fun i hi=>by positivity
  refine ⟨C,hC,?_⟩
  intro g hg t x hr hb
  have hh: (compactOscAmplitude q hq g hg t:ℝ→ℂ)= (q:ℝ→ℂ)*oscMultiplier g t:=by funext x; exact compactOscAmplitude_apply q hq g hg t x
  rw [hh]
  have hq':ContDiffAt ℝ n (q:ℝ→ℂ) x:=q.smooth'.contDiffAt.of_le (by simp)
  rw [iteratedDeriv_mul hq' ((oscMultiplier_smooth hg t).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi':n-i≤n:=Nat.sub_le _ _
  have hpow:(1+|t|)^(n-i) ≤ (1+|t|)^n:=pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi'
  have hosc:‖iteratedDeriv (n-i) (oscMultiplier g t) x‖ ≤ B*(1+|t|)^n:=
    (h g t x hg hr hb _ hi').trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hB))
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (n.choose i:ℝ)*(SchwartzMap.seminorm ℝ 0 i q)*(B*(1+|t|)^n):=
      mul_le_mul (mul_le_mul_of_nonneg_left (linePacket_iterated_bound q i x) (Nat.cast_nonneg _))
        hosc (norm_nonneg _) (by positivity)
    _ = _:=by ring

theorem line_derivative_zero_outside (f:LinePacket)(hS:Function.support (f:ℝ→ℂ)⊆Icc (-2) 2)
    {x:ℝ}(hx:x∉Icc (-2:ℝ) 2)(n:ℕ):
    iteratedDeriv n f x=0:=by
  have he:(f:ℝ→ℂ)=ᶠ[𝓝 x] 0:=by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    by_contra hn
    exact hy (hS hn)
  rw [he.iteratedDeriv_eq]; simp [iteratedDeriv_const]

theorem compactOscAmplitude_L1_derivative (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(n:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀ (g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t:ℝ),
      (∀x∈Icc (-2:ℝ) 2,(g x).re=0) →
      (∀x∈Icc (-2:ℝ) 2,∀j:ℕ,1 ≤ j → j ≤ n → ‖iteratedDeriv j g x‖ ≤ M) →
      (∫x,‖iteratedDeriv n (compactOscAmplitude q hq g hg t) x‖) ≤ C*(1+|t|)^n:=by
  obtain ⟨C,hC,h⟩:=compactOscAmplitude_derivative_bound q hq hM n
  refine ⟨4*C,by positivity,?_⟩
  intro g hg t hr hb
  let f:=compactOscAmplitude q hq g hg t
  have he:(fun x:ℝ=>‖iteratedDeriv n f x‖)=(Icc (-2:ℝ) 2).indicator (fun x=>‖iteratedDeriv n f x‖):=by
    funext x
    by_cases hx:x∈Icc (-2:ℝ) 2
    · simp [hx]
    · rw [Set.indicator_of_notMem hx,line_derivative_zero_outside f (compactOscAmplitude_support hq g hg t hS) hx, norm_zero]
  conv_lhs => rw [he,integral_indicator measurableSet_Icc]
  have hi:IntegrableOn (fun x:ℝ=>‖iteratedDeriv n f x‖) (Icc (-2:ℝ) 2) volume:=
    (ContDiff.continuous_iteratedDeriv n f.smooth' (by simp)).norm.continuousOn.integrableOn_compact isCompact_Icc
  have hconst:IntegrableOn (fun x:ℝ=>C*(1+|t|)^n) (Icc (-2:ℝ) 2) volume:=
    integrableOn_const (by simp)
  apply (setIntegral_mono_on hi hconst measurableSet_Icc (fun x hx=>h g hg t x (hr x hx) (hb x hx))).trans_eq
  rw [setIntegral_const]
  norm_num [Measure.real,Real.volume_Icc,smul_eq_mul]
  ring

end
end R532.Decoupling
