module
public import R532.ActualAnnularSeparatedPhase

@[expose] public section
namespace R532
open MeasureTheory Set
open scoped Interval
noncomputable section

namespace AnnularPhase
variable {a b:ℝ}

theorem integral_trivial (P:AnnularPhase a b)(hab:a≤b)(A:ℝ→ℂ)
    (B:ℝ)(hSup:∀x∈Icc a b,‖A x‖≤B)(X T:ℝ):
    ‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤(b-a)*B:=by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_).trans_eq ?_
  · intro x hx
    rw[norm_mul,actualPhaseExp_norm,mul_one]
    exact hSup x (by rw[uIoc_of_le hab] at hx;exact Ioc_subset_Icc_self hx)
  · rw[abs_of_nonneg (sub_nonneg.mpr hab),mul_comm]

theorem integral_nonstationary_bound (P:AnnularPhase a b)(hab:a≤b)(A dA:ℝ→ℂ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)(X T δ:ℝ)
    (hδ:0<δ)(hD:0< |X| +|T|)(h:∀x∈Icc a b,δ*(|X| +|T|)≤ |P.slope X T x|):
    ‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤
      (4/δ)*variation A dA a b/(|X| +|T|):=by
  have H:=actualOscillation_first_weighted hab (mul_pos hδ hD)
    (P.phase X T) (P.slope X T) (P.slopeD T)
    (P.phase_cont X T) (P.slope_cont X T) (P.slopeD_cont T)
    (P.phase_deriv X T) (P.slope_deriv X T) h (P.slopeD_sign T) A dA hA hdA hDA
  change _≤(4/(δ*(|X| +|T|)))*variation A dA a b at H
  exact H.trans_eq (by field_simp [hδ.ne',hD.ne'] <;> ring)

theorem integral_decay_all (P:AnnularPhase a b)(hab:a≤b)(hLen:b-a≤4)
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)
    (B:ℝ)(hB:0≤B)(hSup:∀x∈Icc a b,‖A x‖≤B)(hVar:variation A dA a b≤B)
    (X T:ℝ)(hD:0< |X| +|T|):
    ‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤
      (20+10*Real.sqrt ((2*P.M+1)/P.c))*B/Real.sqrt (|X| +|T|):=by
  let D:=|X| +|T|
  let C:=16+10*Real.sqrt ((2*P.M+1)/P.c)
  have hC:0≤C:=by dsimp[C];positivity
  have hs:0<Real.sqrt D:=Real.sqrt_pos.mpr hD
  rw[show 20+10*Real.sqrt ((2*P.M+1)/P.c)=4+C by dsimp[C];ring]
  change _≤(4+C)*B/Real.sqrt D
  by_cases h:1≤D
  · have H:=P.integral_decay hab A dA hA hdA hDA X T h
    change _≤C*variation A dA a b/Real.sqrt D at H
    exact H.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hVar hC).trans (mul_le_mul_of_nonneg_right (by linarith) hB)) hs.le)
  · have hS:Real.sqrt D≤1:=by simpa using Real.sqrt_le_sqrt (le_of_not_ge h)
    refine (P.integral_trivial hab A B hSup X T).trans ((le_div_iff₀ hs).mpr ?_)
    calc
      _≤(b-a)*B*1:=mul_le_mul_of_nonneg_left hS (mul_nonneg (sub_nonneg.mpr hab) hB)
      _≤(4+C)*B:=by nlinarith only [mul_le_mul_of_nonneg_right hLen hB,mul_nonneg hC hB]

end AnnularPhase

/-- A sufficient and integrable (slightly simpler) envelope than the
printed two-term product: both factors have curvature decay, and at
least one has true first-derivative decay. Its integral is O(√r). -/
theorem annular_product_envelope (r D C K₁ K₂:ℝ)
    (hr:0≤r)(hD:0<D)(hC:0≤C)(h₁:0≤K₁)(h₂:0≤K₂)
    (hShort:K₁≤r*C)(hCurv₁:K₁≤C/Real.sqrt D)(hCurv₂:K₂≤C/Real.sqrt D)
    (hNonstat:K₁≤C/D∨K₂≤C/D):
    K₁*K₂≤C^2*min (r/Real.sqrt D) (1/(D*Real.sqrt D)):=by
  have hs:0<Real.sqrt D:=Real.sqrt_pos.mpr hD
  rw[mul_min_of_nonneg _ _ (sq_nonneg _)]
  apply le_min
  · have H:=mul_le_mul hShort hCurv₂ h₂ (mul_nonneg hr hC)
    exact H.trans_eq (by ring)
  · rcases hNonstat with h|h
    · exact (mul_le_mul h hCurv₂ h₂ (div_nonneg hC hD.le)).trans_eq (by ring)
    · exact (mul_le_mul hCurv₁ h h₂ (div_nonneg hC hs.le)).trans_eq (by ring)

end
end R532
