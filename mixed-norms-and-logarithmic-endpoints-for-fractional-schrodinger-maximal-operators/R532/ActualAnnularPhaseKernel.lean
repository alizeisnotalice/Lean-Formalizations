module
public import R532.ActualOscillationAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

/-- Actual curvature class for the single annulus. Unlike the fractional
away-band kernel, it does not assume the first derivative avoids zero. -/
structure AnnularPhase (a b:ℝ) where
  phi : ℝ→ℝ
  dphi : ℝ→ℝ
  ddphi : ℝ→ℝ
  M : ℝ
  c : ℝ
  hM : 1≤M
  hc : 0<c
  hphi : ContinuousOn phi (Icc a b)
  hdphi : ContinuousOn dphi (Icc a b)
  hddphi : ContinuousOn ddphi (Icc a b)
  hD : ∀x∈Icc a b,HasDerivAt phi (dphi x) x
  hDD : ∀x∈Icc a b,HasDerivAt dphi (ddphi x) x
  hFirst : ∀x∈Icc a b,|dphi x|≤M
  hCurv : (∀x∈Icc a b,c≤ddphi x)∨(∀x∈Icc a b,ddphi x≤ -c)

namespace AnnularPhase
variable {a b:ℝ}
def phase (P:AnnularPhase a b)(X T:ℝ)(x:ℝ):ℝ:=X*x+T*P.phi x
def slope (P:AnnularPhase a b)(X T:ℝ)(x:ℝ):ℝ:=X+T*P.dphi x
def slopeD (P:AnnularPhase a b)(T:ℝ)(x:ℝ):ℝ:=T*P.ddphi x
theorem phase_cont (P:AnnularPhase a b)(X T:ℝ):ContinuousOn (P.phase X T) (Icc a b):=
  (continuousOn_const.mul continuous_id.continuousOn).add (continuousOn_const.mul P.hphi)
theorem slope_cont (P:AnnularPhase a b)(X T:ℝ):ContinuousOn (P.slope X T) (Icc a b):=
  continuousOn_const.add (continuousOn_const.mul P.hdphi)
theorem slopeD_cont (P:AnnularPhase a b)(T:ℝ):ContinuousOn (P.slopeD T) (Icc a b):=
  continuousOn_const.mul P.hddphi
theorem phase_deriv (P:AnnularPhase a b)(X T:ℝ)(x:ℝ)(hx:x∈Icc a b):
    HasDerivAt (P.phase X T) (P.slope X T x) x:=by
  change HasDerivAt ((fun y:ℝ=>X*y)+(fun y:ℝ=>T*P.phi y)) (P.slope X T x) x
  simpa [slope] using ((hasDerivAt_id x).const_mul X).add ((P.hD x hx).const_mul T)
theorem slope_deriv (P:AnnularPhase a b)(X T:ℝ)(x:ℝ)(hx:x∈Icc a b):
    HasDerivAt (P.slope X T) (P.slopeD T x) x:=by
  change HasDerivAt ((fun _:ℝ=>X)+(fun y:ℝ=>T*P.dphi y)) (P.slopeD T x) x
  simpa [slopeD] using (hasDerivAt_const x X).add ((P.hDD x hx).const_mul T)

theorem slopeD_curvature (P:AnnularPhase a b)(T:ℝ):
    (∀x∈Icc a b,|T| *P.c≤P.slopeD T x)∨(∀x∈Icc a b,P.slopeD T x≤ -(|T| *P.c)):=by
  rcases P.hCurv with h|h
  · by_cases ht:0≤T
    · left;intro x hx;rw[abs_of_nonneg ht];exact mul_le_mul_of_nonneg_left (h x hx) ht
    · right;intro x hx;rw[abs_of_neg (lt_of_not_ge ht),neg_mul,neg_neg]
      exact mul_le_mul_of_nonpos_left (h x hx) (le_of_not_ge ht)
  · by_cases ht:0≤T
    · right;intro x hx;rw[abs_of_nonneg ht]
      simpa [slopeD,mul_neg] using mul_le_mul_of_nonneg_left (h x hx) ht
    · left;intro x hx;rw[abs_of_neg (lt_of_not_ge ht),neg_mul]
      simpa [slopeD,mul_neg] using mul_le_mul_of_nonpos_left (h x hx) (le_of_not_ge ht)

theorem slopeD_sign (P:AnnularPhase a b)(T:ℝ):
    (∀x∈Icc a b,0≤P.slopeD T x)∨(∀x∈Icc a b,P.slopeD T x≤0):=by
  have h:0≤ |T| *P.c:=mul_nonneg (abs_nonneg _) P.hc.le
  exact (P.slopeD_curvature T).imp (fun H x hx=>h.trans (H x hx))
    (fun H x hx=>(H x hx).trans (neg_nonpos.mpr h))

theorem slope_nonstationary (P:AnnularPhase a b)(X T:ℝ)(h:2*P.M*|T|≤ |X|)(x:ℝ)(hx:x∈Icc a b):
    |X|/2≤ |P.slope X T x|:=by
  have H:|X|≤ |P.slope X T x| +|T*P.dphi x|:=by
    have he:X=P.slope X T x-T*P.dphi x:=by unfold slope;ring
    have H':|P.slope X T x-T*P.dphi x|≤ |P.slope X T x| +|T*P.dphi x|:=abs_sub _ _
    exact (congrArg abs he).le.trans H'
  rw[abs_mul] at H
  have H':|T| *|P.dphi x|≤ |T| *P.M:=mul_le_mul_of_nonneg_left (P.hFirst x hx) (abs_nonneg _)
  linarith

def variation (A dA:ℝ→ℂ)(a b:ℝ):ℝ:=‖A b‖+∫x in a..b,‖dA x‖

theorem variation_nonneg (A dA:ℝ→ℂ)(hab:a≤b):0≤variation A dA a b:=by
  unfold variation
  exact add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab (fun _ _=>norm_nonneg _))

/-- Global off-diagonal kernel, including an arbitrary sharp interval
restriction: the amplitude derivative variation is kept literal. -/
theorem integral_decay (P:AnnularPhase a b)(hab:a≤b)(A dA:ℝ→ℂ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)(X T:ℝ)
    (hDist:1≤ |X| +|T|):
    ‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤
      (16+10*Real.sqrt ((2*P.M+1)/P.c))*variation A dA a b/Real.sqrt (|X| +|T|):=by
  let D:=|X| +|T|
  have hD:0<D:=by dsimp[D];linarith
  have hV:=variation_nonneg A dA hab
  have hM:=P.hM
  have hc:=P.hc
  by_cases h:2*P.M*|T|≤ |X|
  · have hX:0< |X|:=by
      have H:|T|≤ |X|:=by nlinarith [mul_nonneg (show 0≤P.M-1 by linarith) (abs_nonneg T)]
      linarith
    have hXD:D≤2*|X|:=by dsimp[D];nlinarith [mul_nonneg (show 0≤P.M-1 by linarith) (abs_nonneg T)]
    have H:=actualOscillation_first_weighted hab (show 0< |X|/2 by positivity)
      (P.phase X T) (P.slope X T) (P.slopeD T)
      (P.phase_cont X T) (P.slope_cont X T) (P.slopeD_cont T)
      (P.phase_deriv X T) (P.slope_deriv X T) (P.slope_nonstationary X T h) (P.slopeD_sign T) A dA hA hdA hDA
    change _≤(4/(|X|/2))*variation A dA a b at H
    have hS:Real.sqrt D≤D:=by
      have HS:=Real.sq_sqrt hD.le
      have HS':1≤Real.sqrt D:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hDist
      nlinarith [mul_nonneg (sub_nonneg.mpr HS') (Real.sqrt_nonneg D)]
    have hPos:=Real.sqrt_pos.mpr hD
    have hEst:4/(|X|/2)≤16/Real.sqrt D:=by
      apply (div_le_div_iff₀ (by positivity) hPos).mpr
      linarith
    refine H.trans ((mul_le_mul_of_nonneg_right hEst hV).trans ?_)
    rw[div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg ((2*P.M+1)/P.c)] :16≤16+10*Real.sqrt ((2*P.M+1)/P.c)) hV) hPos.le
  · have hT:0< |T|:=by
      by_contra! h0
      have he:|T|=0:=le_antisymm h0 (abs_nonneg _)
      apply h;rw[he,mul_zero];exact abs_nonneg _
    have hC:0<2*P.M+1:=by linarith
    have hDT:D≤(2*P.M+1)*|T|:=by dsimp[D];nlinarith [lt_of_not_ge h]
    have H:=actualOscillation_second_weighted hab (mul_pos hT hc)
      (P.phase X T) (P.slope X T) (P.slopeD T)
      (P.phase_cont X T) (P.slope_cont X T) (P.slopeD_cont T)
      (P.phase_deriv X T) (P.slope_deriv X T) (P.slopeD_curvature T) A dA hA hdA hDA
    change _≤(10/Real.sqrt (|T| *P.c))*variation A dA a b at H
    have hRatio:Real.sqrt D≤Real.sqrt ((2*P.M+1)/P.c)*Real.sqrt (|T| *P.c):=by
      rw[←Real.sqrt_mul (div_nonneg hC.le hc.le)]
      apply Real.sqrt_le_sqrt
      convert hDT using 1 <;> field_simp [hc.ne'] <;> ring
    have hEst:10/Real.sqrt (|T| *P.c)≤10*Real.sqrt ((2*P.M+1)/P.c)/Real.sqrt D:=by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hT hc)) (Real.sqrt_pos.mpr hD)).mpr
      linarith
    refine H.trans ((mul_le_mul_of_nonneg_right hEst hV).trans ?_)
    rw[div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith :10*Real.sqrt ((2*P.M+1)/P.c)≤16+10*Real.sqrt ((2*P.M+1)/P.c)) hV) (Real.sqrt_nonneg D)

end AnnularPhase
end
end R532
