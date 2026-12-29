module
public import R532.ActualOscillationDecay
public import R532.ActualKernelRows

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual phase and derivatives on a compact annular interval:
the hypotheses concern derivatives, not any oscillatory estimate. -/
structure ActualAnnulusPhase (a b:ℝ) where
  phi:ℝ→ℝ
  dphi:ℝ→ℝ
  ddphi:ℝ→ℝ
  dddphi:ℝ→ℝ
  m₁:ℝ
  M₁:ℝ
  m₂:ℝ
  M₂:ℝ
  hphi:ContinuousOn phi (Icc a b)
  hdphi:ContinuousOn dphi (Icc a b)
  hddphi:ContinuousOn ddphi (Icc a b)
  hdddphi:ContinuousOn dddphi (Icc a b)
  hD:∀x∈Icc a b,HasDerivAt phi (dphi x) x
  hDD:∀x∈Icc a b,HasDerivAt dphi (ddphi x) x
  hDDD:∀x∈Icc a b,HasDerivAt ddphi (dddphi x) x
  hm₁:0<m₁
  hM₁:0<M₁
  hm₂:0<m₂
  hM₂:0≤M₂
  hfirst:∀x∈Icc a b,m₁≤ |dphi x|∧|dphi x| ≤M₁
  hsecond:(∀x∈Icc a b,m₂≤ddphi x)∨(∀x∈Icc a b,ddphi x≤ -m₂)
  hupper:∀x∈Icc a b,|ddphi x| ≤M₂∧|dddphi x| ≤M₂

structure ActualAnnulusAmplitude (a b:ℝ) where
  A:ℝ→ℂ
  dA:ℝ→ℂ
  ddA:ℝ→ℂ
  M:ℝ
  hM:0≤M
  hA:ContinuousOn A (Icc a b)
  hdA:ContinuousOn dA (Icc a b)
  hddA:ContinuousOn ddA (Icc a b)
  hDA:∀x∈Icc a b,HasDerivAt A (dA x) x
  hdDA:∀x∈Icc a b,HasDerivAt dA (ddA x) x
  hAa:A a=0
  hAb:A b=0
  hdAa:dA a=0
  hdAb:dA b=0
  hNorm:∀x∈Icc a b,‖A x‖≤M∧‖dA x‖≤M∧‖ddA x‖≤M

namespace ActualAnnulusPhase
variable {a b:ℝ}

def phase (P:ActualAnnulusPhase a b)(X Y:ℝ)(x:ℝ):ℝ:=X*x+Y*P.phi x
def slope (P:ActualAnnulusPhase a b)(X Y:ℝ)(x:ℝ):ℝ:=X+Y*P.dphi x
def slopeD (P:ActualAnnulusPhase a b)(Y:ℝ)(x:ℝ):ℝ:=Y*P.ddphi x
def slopeDD (P:ActualAnnulusPhase a b)(Y:ℝ)(x:ℝ):ℝ:=Y*P.dddphi x

theorem phase_continuousOn (P:ActualAnnulusPhase a b)(X Y:ℝ):ContinuousOn (P.phase X Y) (Icc a b):=
  (continuousOn_const.mul continuous_id.continuousOn).add (continuousOn_const.mul P.hphi)
theorem slope_continuousOn (P:ActualAnnulusPhase a b)(X Y:ℝ):ContinuousOn (P.slope X Y) (Icc a b):=
  continuousOn_const.add (continuousOn_const.mul P.hdphi)
theorem slopeD_continuousOn (P:ActualAnnulusPhase a b)(Y:ℝ):ContinuousOn (P.slopeD Y) (Icc a b):=
  continuousOn_const.mul P.hddphi
theorem slopeDD_continuousOn (P:ActualAnnulusPhase a b)(Y:ℝ):ContinuousOn (P.slopeDD Y) (Icc a b):=
  continuousOn_const.mul P.hdddphi

theorem phase_hasDeriv (P:ActualAnnulusPhase a b)(X Y:ℝ)(x:ℝ)(hx:x∈Icc a b):
    HasDerivAt (P.phase X Y) (P.slope X Y x) x:=by
  change HasDerivAt ((fun y:ℝ=>X*y)+(fun y:ℝ=>Y*P.phi y)) (P.slope X Y x) x
  simpa [slope] using ((hasDerivAt_id x).const_mul X).add ((P.hD x hx).const_mul Y)
theorem slope_hasDeriv (P:ActualAnnulusPhase a b)(X Y:ℝ)(x:ℝ)(hx:x∈Icc a b):
    HasDerivAt (P.slope X Y) (P.slopeD Y x) x:=by
  change HasDerivAt ((fun _:ℝ=>X)+(fun y:ℝ=>Y*P.dphi y)) (P.slopeD Y x) x
  simpa [slopeD] using ((hasDerivAt_const x X).add ((P.hDD x hx).const_mul Y))
theorem slopeD_hasDeriv (P:ActualAnnulusPhase a b)(Y:ℝ)(x:ℝ)(hx:x∈Icc a b):
    HasDerivAt (P.slopeD Y) (P.slopeDD Y x) x:=
  (P.hDDD x hx).const_mul Y

def lowRatio (P:ActualAnnulusPhase a b):ℝ:=1/(2*P.M₁)
def highRatio (P:ActualAnnulusPhase a b):ℝ:=2/P.m₁
def nonstationaryGap (P:ActualAnnulusPhase a b):ℝ:=
  min (1/(2*(1+P.lowRatio))) (P.m₁/(2*(1+P.m₁/2)))

theorem lowRatio_pos (P:ActualAnnulusPhase a b):0<P.lowRatio:=one_div_pos.mpr (mul_pos (by norm_num) P.hM₁)
theorem highRatio_pos (P:ActualAnnulusPhase a b):0<P.highRatio:=div_pos (by norm_num) P.hm₁
theorem nonstationaryGap_pos (P:ActualAnnulusPhase a b):0<P.nonstationaryGap:=by
  unfold nonstationaryGap
  exact lt_min (one_div_pos.mpr (by have h:=P.lowRatio_pos;positivity))
    (div_pos P.hm₁ (by have h:=P.hm₁;positivity))

theorem slope_nonstationary (P:ActualAnnulusPhase a b)(X Y:ℝ)
    (h:|Y| <P.lowRatio*|X|∨P.highRatio*|X| < |Y|)(x:ℝ)(hx:x∈Icc a b):
    P.nonstationaryGap*(|X| +|Y|)≤ |P.slope X Y x|:=by
  have hA:=P.hfirst x hx
  rcases h with h|h
  · have hFear:|Y| *P.M₁≤ |X| /2:=by
      have H:=mul_le_mul_of_nonneg_right h.le P.hM₁.le
      have hEq:P.lowRatio*|X| *P.M₁= |X| /2:=by unfold lowRatio;field_simp [P.hM₁.ne']
      rwa [hEq] at H
    have hS:|X| /2≤ |P.slope X Y x|:=by
      have H:|X| ≤ |P.slope X Y x| +|Y| *|P.dphi x|:=by
        rw [←abs_mul]
        unfold slope
        calc
          _= |X+Y*P.dphi x-Y*P.dphi x|:=by ring_nf
          _≤_:=abs_sub _ _
      linarith [mul_le_mul_of_nonneg_left hA.2 (abs_nonneg Y)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
    apply le_trans _ hS
    have hC:0<2*(1+P.lowRatio):=by have H:=P.lowRatio_pos;positivity
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hC).2
    linarith [h.le]
  · have hFear:|X| ≤P.m₁*|Y| /2:=by
      have H:=mul_le_mul_of_nonneg_left h.le P.hm₁.le
      have hEq:P.m₁*(P.highRatio*|X|)=2*|X|:=by unfold highRatio;field_simp [P.hm₁.ne']
      rw [hEq] at H
      linarith
    have hS:P.m₁*|Y| /2≤ |P.slope X Y x|:=by
      have H:|Y| *|P.dphi x| ≤ |P.slope X Y x| +|X|:=by
        rw [←abs_mul]
        unfold slope
        calc
          _= |X+Y*P.dphi x-X|:=by ring_nf
          _≤_:=abs_sub _ _
      linarith [mul_le_mul_of_nonneg_left hA.1 (abs_nonneg Y)]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
    apply le_trans _ hS
    have hC:0<2*(1+P.m₁/2):=by have H:=P.hm₁;positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hC).2
    nlinarith [mul_le_mul_of_nonneg_left hFear P.hm₁.le]

theorem slope_upper (P:ActualAnnulusPhase a b)(X Y:ℝ)(x:ℝ)(hx:x∈Icc a b):
    |P.slopeD Y x| ≤P.M₂*(|X| +|Y|)∧|P.slopeDD Y x| ≤P.M₂*(|X| +|Y|):=by
  unfold slopeD slopeDD
  rw [abs_mul,abs_mul]
  have h:=P.hupper x hx
  constructor
  · exact (mul_le_mul_of_nonneg_left h.1 (abs_nonneg Y)).trans
      (by rw [mul_comm |Y| P.M₂];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg X)) P.hM₂)
  · exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg Y)).trans
      (by rw [mul_comm |Y| P.M₂];exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg X)) P.hM₂)

theorem slope_curvature (P:ActualAnnulusPhase a b)(Y:ℝ)(hY:Y≠0):
    (∀x∈Icc a b,P.m₂*|Y| ≤P.slopeD Y x)∨
      (∀x∈Icc a b,P.slopeD Y x≤ -(P.m₂*|Y|)):=by
  rcases P.hsecond with h|h
  · rcases lt_or_gt_of_ne hY with hn|hp
    · right;intro x hx;unfold slopeD;rw [abs_of_neg hn];nlinarith [mul_le_mul_of_nonpos_left (h x hx) hn.le]
    · left;intro x hx;unfold slopeD;rw [abs_of_pos hp,mul_comm];exact mul_le_mul_of_nonneg_left (h x hx) hp.le
  · rcases lt_or_gt_of_ne hY with hn|hp
    · left;intro x hx;unfold slopeD;rw [abs_of_neg hn];nlinarith [mul_le_mul_of_nonpos_left (h x hx) hn.le]
    · right;intro x hx;unfold slopeD;rw [abs_of_pos hp];nlinarith [mul_le_mul_of_nonneg_left (h x hx) hp.le]

end ActualAnnulusPhase
end
end R532
