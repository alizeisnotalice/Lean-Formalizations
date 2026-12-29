module
public import R532.ActualCFJLZLocalOscFourier

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
set_option maxHeartbeats 1000000

/-- For every actual smooth compact multiplier with derivative bounds,
and phase derivatives controlled on its support, this is the physical
kernel estimate by true repeated differentiation and Fourier integration
by parts. The weaker k² derivative cost suffices at the K^e k² tail. -/
theorem actual_local_fourier_kernel_bound (N:ℕ)(B M:ℝ)(hB:0 ≤ B)(hM:0 ≤ M):
    ∃C:ℝ,0 ≤ C∧∀(q:LinePacket)(g:ℝ → ℂ)(hg:ContDiff ℝ ∞ g)
      (k t:ℝ)(hk:1 ≤ k)(ht:|t| ≤ k^2)
      (hSupport:Function.support (q:ℝ → ℂ)⊆Icc (-1) 1)
      (hq:∀x ∈ Icc (-1:ℝ) 1,∀j ≤ N,‖iteratedDeriv j q x‖ ≤ B*k^j)
      (hPhase:∀x ∈ Icc (-1:ℝ) 1,(g x).re=0)
      (hDer:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → ‖iteratedDeriv j g x‖ ≤ M),
      ∀(f:LinePacket),(∀x,f x=q x*oscMultiplier g t x) → 
        ∀x,(2*Real.pi*|x|)^N*‖𝓕⁻ f x‖ ≤ C*k^(2*N):=by
  obtain ⟨A,hA,hOsc⟩:=oscMultiplier_iterated_bound hM N
  let C:=2*B*A*(2:ℝ)^N*(2:ℝ)^N
  refine ⟨C,by unfold C;positivity,?_⟩
  intro q g hg k t hk ht hSupport hq hPhase hDer f hf x
  have hk0:0 ≤ k:=by linarith
  have hFS:Function.support (f:ℝ → ℂ)⊆Icc (-1) 1:=by
    intro y hy
    by_contra! h
    apply hy
    have hq0:q y=0:=by by_contra! hq0;exact h (hSupport hq0)
    simp [hf y,hq0]
  have hDerBound:∀y ∈ Icc (-1:ℝ) 1,‖iteratedDeriv N f y‖ ≤ (C/2)*k^(2*N):=by
    intro y hy
    have hEq:(f:ℝ → ℂ)=(q:ℝ → ℂ)*oscMultiplier g t:=funext hf
    have hq' : ContDiffAt ℝ N (q:ℝ→ℂ) y:=q.smooth'.contDiffAt.of_le (by simp)
    have ho' : ContDiffAt ℝ N (oscMultiplier g t) y:=(oscMultiplier_smooth hg t).contDiffAt.of_le (by simp)
    rw [hEq,iteratedDeriv_mul hq' ho']
    apply (norm_sum_le _ _).trans
    have hRow:∀j ∈ Finset.range (N+1),
      ‖(N.choose j:ℂ)*iteratedDeriv j q y*iteratedDeriv (N-j) (oscMultiplier g t) y‖ ≤ 
        (N.choose j:ℝ)*B*A*(2:ℝ)^N*k^(2*N):=by
      intro j hj
      have hj':j ≤ N:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have ho:=hOsc g t y hg (hPhase y hy) (hDer y hy) (N-j) (Nat.sub_le _ _)
      have hh:1+|t| ≤ 2*k^2:=by
        have hK:1 ≤ k^2:=one_le_pow₀ hk
        linarith
      have hPow:(1+|t|)^(N-j) ≤ (2:ℝ)^N*k^(2*(N-j)):=by
        calc
          _ ≤ (2*k^2)^(N-j):=pow_le_pow_left₀ (by positivity) hh _
          _=(2:ℝ)^(N-j)*k^(2*(N-j)):=by rw [mul_pow,pow_mul]
          _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (pow_nonneg hk0 _)
      have hKpow:k^j*k^(2*(N-j)) ≤ k^(2*N):=by
        rw [←pow_add]
        exact pow_le_pow_right₀ hk (by omega)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      calc
        _ ≤ ((N.choose j:ℝ)*(B*k^j))*(A*((2:ℝ)^N*k^(2*(N-j)))):=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hq y hy j hj') (Nat.cast_nonneg _))
            (ho.trans (mul_le_mul_of_nonneg_left hPow (by linarith)))
            (norm_nonneg _) (by positivity)
        _=(N.choose j:ℝ)*B*A*(2:ℝ)^N*(k^j*k^(2*(N-j))):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hKpow (by positivity)
    calc
      _ ≤ ∑j ∈ Finset.range (N+1),(N.choose j:ℝ)*B*A*(2:ℝ)^N*k^(2*N):=Finset.sum_le_sum hRow
      _=(∑j ∈ Finset.range (N+1),(N.choose j:ℝ))*B*A*(2:ℝ)^N*k^(2*N):=by simp [Finset.sum_mul]
      _=_:=by
        rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
        unfold C
        ring
  have hInt:(∫y,‖iteratedDeriv N f y‖) ≤ C*k^(2*N):=by
    have he:(fun y=>‖iteratedDeriv N f y‖)=(Icc (-1:ℝ) 1).indicator (fun y=>‖iteratedDeriv N f y‖):=by
      funext y
      by_cases hy:y ∈ Icc (-1:ℝ) 1
      · simp [hy]
      · have hz:(f:ℝ → ℂ)=ᶠ[𝓝 y] 0:=by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz
          by_contra! hh
          exact hz (hFS hh)
        rw [Set.indicator_of_notMem hy,hz.iteratedDeriv_eq]
        simp [iteratedDeriv_const]
    conv_lhs=>rw [he,integral_indicator measurableSet_Icc]
    have hi:IntegrableOn (fun x:ℝ=>‖iteratedDeriv N f x‖) (Icc (-1) 1):=
      (ContDiff.continuous_iteratedDeriv N f.smooth' (by simp)).norm.continuousOn.integrableOn_compact isCompact_Icc
    calc
      _ ≤ ∫_ in Icc (-1:ℝ) 1,(C/2)*k^(2*N):=setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc hDerBound
      _=_:=by rw [setIntegral_const];norm_num [Measure.real,Real.volume_Icc,smul_eq_mul];ring
  exact (lineFourierInv_derivative_bound f N x).trans hInt

end R532.CFJLZSelection
