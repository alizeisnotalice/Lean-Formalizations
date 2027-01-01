module

public import Gap.Endpoint.AmplitudeCoefficientPointwise
public import Gap.Endpoint.DyadicTailBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Set Selection

private theorem amplitudeLevel_shift (i d : ℕ) :
    amplitudeLevel (i+d) = (2:ℝ)^d*amplitudeLevel i := by
  rw [amplitudeLevel,amplitudeLevel,pow_add]
  ring

/-- A value outside the upper effective range of mask i lies in a
retained central dyadic interval at least ceiling(j/2) farther up. -/
theorem find_far_amplitude_label {i j N : ℕ} (hj : 0 < j) {a : ℝ}
    (hFar : (2:ℝ)^(j:ℝ) < |a|/amplitudeLevel i) (hTop : |a| < amplitudeLevel N) :
    ∃ l < N, i+(j+1)/2 ≤ l ∧ |a| ∈ Ico (amplitudeLevel l) (2*amplitudeLevel l) := by
  have hi := amplitudeLevel_pos i
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [Real.rpow_natCast] at hFar
  have hh := (lt_div_iff₀ hi).mp hFar
  have hMi : (1/2:ℝ) ≤ amplitudeLevel i := by
    have h₀ : amplitudeLevel 0 ≤ amplitudeLevel i := amplitudeLevel_strictMono.monotone (Nat.zero_le i)
    simpa only [amplitudeLevel,pow_zero] using h₀
  have hP1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hi₁ : amplitudeLevel i ≤ (2:ℝ)^j*amplitudeLevel i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP1 hi.le
  have ha : (1/2:ℝ) ≤ |a| := hMi.trans (hi₁.trans hh.le)
  obtain ⟨l,hl₁,hl₂⟩ := exists_amplitude_level ha
  have hlN : l < N := amplitudeLevel_strictMono.lt_iff_lt.mp (hl₁.trans_lt hTop)
  refine ⟨l,hlN,?_ ,hl₁,hl₂⟩
  by_contra! h
  let m := (j+1)/2
  have hm : m ≤ j := by unfold m; omega
  have hStep : amplitudeLevel (l+1) ≤ amplitudeLevel (i+m) :=
    amplitudeLevel_strictMono.monotone (by simpa only [m] using Nat.succ_le_of_lt h)
  rw [amplitudeLevel_succ,amplitudeLevel_shift] at hStep
  have hP : (2:ℝ)^m ≤ 2^j := pow_le_pow_right₀ (by norm_num) hm
  exact hh.not_ge (hl₂.le.trans (hStep.trans (mul_le_mul_of_nonneg_right hP hi.le)))

/-- A nearly correct signed physical response on a central dyadic interval
gives the absolute half-height used by the tail marker. -/
theorem central_response_abs_lower {j l : ℕ} (hj : 0 < j)
    {a F η ε : ℝ} (_hη : 0 ≤ η) (hη₁ : η ≤ 1/4) (hε : ε ≤ 1/4)
    (ha : |a| ∈ Ico (amplitudeLevel l) (2*amplitudeLevel l))
    (hF : |F-amplitudeMask dyadicAmplitudeCutoff j ((l:ℤ)-1) a/amplitudeLevel l| ≤
      η * |a/amplitudeLevel l|+ε) : 1/2 ≤ |F| := by
  have hM := amplitudeLevel_pos l
  have hl : 1 ≤ |a/amplitudeLevel l| := by
    rw [abs_div,abs_of_pos hM,le_div_iff₀ hM,one_mul]
    exact ha.1
  have hu : |a/amplitudeLevel l| ≤ 2 := by
    rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]
    exact ha.2.le
  have hJ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₁ : (2:ℝ)^(-(j:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hj₂ : (2:ℝ) ≤ 2^(j:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hJ
  have hZ := (actual_normalized_amplitudeMask (i := l) hj a).2 (hj₁.trans hl) (hu.trans hj₂)
  rw [hZ] at hF
  have hTri : |a/amplitudeLevel l| ≤ |F|+|F-a/amplitudeLevel l| := by
    have hh : a/amplitudeLevel l = F-(F-a/amplitudeLevel l) := by ring
    nth_rw 1 [hh]
    exact abs_sub _ _
  have hb := mul_le_mul_of_nonneg_right hη₁ (abs_nonneg (a/amplitudeLevel l))
  linarith only [hTri,hF,hb,hl,hε]

end YauGap.Endpoint
