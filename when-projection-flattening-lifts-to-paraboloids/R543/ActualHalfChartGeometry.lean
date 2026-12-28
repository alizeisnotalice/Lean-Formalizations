module

public import R543.ActualMotionOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology Interval
noncomputable section
set_option maxHeartbeats 7000000

theorem interval_FTC_closed {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    {a b x y:ℝ}(hxy:x ≤ y)(hx:x∈Icc a b)(hy:y∈Icc a b)(f f':ℝ→E)
    (hC:ContinuousOn f (Icc a b))(hC':ContinuousOn f' (Icc a b))
    (hD:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t):
    f y-f x=∫t in x..y,f' t :=by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hC.mono (Icc_subset_Icc hx.1 hy.2))
  · intro t ht
    exact (hD t ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2)) Ioo_subset_Icc_self)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact hC'.mono (Icc_subset_Icc hx.1 hy.2)

theorem halfPower_integral_lower (m:ℕ){t₀ x y:ℝ}(hxy:x ≤ y)(hside:t₀ ≤ x ∨ y ≤ t₀):
    (y-x)^(m+1)/(m+1:ℝ) ≤ ∫t in x..y,|t-t₀|^m :=by
  have hI:IntervalIntegrable (fun t:ℝ=>|t-t₀|^m) volume x y:=by
    apply ContinuousOn.intervalIntegrable
    exact ((continuous_id.sub continuous_const).abs.pow m).continuousOn
  rcases hside with hx|hy
  · have hEq:(∫t in x..y,(t-x)^m)=(y-x)^(m+1)/(m+1:ℝ) :=by
      rw [intervalIntegral.integral_comp_sub_right (fun t:ℝ=>t^m),sub_self,integral_pow]
      simp
    rw [←hEq]
    apply intervalIntegral.integral_mono_on hxy ((continuous_id.sub continuous_const).pow m).continuousOn.intervalIntegrable hI
    intro t ht
    have h1:0 ≤ t-x:=sub_nonneg.mpr ht.1
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.trans ht.1))]
    exact pow_le_pow_left₀ h1 (by linarith) _
  · have hEq:(∫t in x..y,(y-t)^m)=(y-x)^(m+1)/(m+1:ℝ) :=by
      rw [intervalIntegral.integral_comp_sub_left (fun t:ℝ=>t^m),sub_self,integral_pow]
      simp
    rw [←hEq]
    apply intervalIntegral.integral_mono_on hxy ((continuous_const.sub continuous_id).pow m).continuousOn.intervalIntegrable hI
    intro t ht
    have h1:0 ≤ y-t:=sub_nonneg.mpr ht.2
    rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hy))]
    exact pow_le_pow_left₀ h1 (by linarith) _

/-- Local half-chart data from an actual finite-motion factor.
w(t)=|t-t0|^m is nonnegative, with orientation absorbed into V. -/
structure HalfMotionData (d:ℕ)(γ:ℝ→EVec d)(a b t₀:ℝ)(m:ℕ) where
  hab:a< b
  side:t₀ ≤ a ∨ b ≤ t₀
  θ:EVec d
  θunit:‖θ‖=1
  V:ℝ→EVec d
  Vcont:ContinuousOn V (Icc a b)
  L:ℝ
  Lpos:0 ≤ L
  VLip:∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖ ≤ L*|x-y|
  c:ℝ
  cpos:0< c
  Vnormal:∀x∈Icc a b,c ≤ scalarProjection θ (V x)
  Vratio:∀x∈Icc a b,‖V x‖ ≤ 2*scalarProjection θ (V x)
  γcont:ContinuousOn γ (Icc a b)
  γderiv:∀x∈Icc a b,HasDerivWithinAt γ (|x-t₀|^m•V x) (Icc a b) x

def halfProjection {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)(t:ℝ):ℝ :=
  scalarProjection P.θ (γ t)

def halfWeight {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)(t:ℝ):ℝ :=
  |t-t₀|^m*scalarProjection P.θ (P.V t)

def halfTangent {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)(t:ℝ):EVec d :=
  (scalarProjection P.θ (P.V t))⁻¹•P.V t

theorem halfProjection_continuous {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m):
    ContinuousOn (halfProjection P) (Icc a b):=(scalarProjection_continuous P.θ).comp_continuousOn P.γcont

theorem halfWeight_continuous {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m):
    ContinuousOn (halfWeight P) (Icc a b) :=
  ((continuous_id.sub continuous_const).abs.pow m).continuousOn.mul ((scalarProjection_continuous P.θ).comp_continuousOn P.Vcont)

theorem halfWeight_nonneg {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)
    {t:ℝ}(ht:t∈Icc a b):0 ≤ halfWeight P t:=mul_nonneg (pow_nonneg (abs_nonneg _) _) (P.cpos.le.trans (P.Vnormal t ht))

theorem halfProjection_hasDeriv {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)
    {t:ℝ}(ht:t∈Icc a b):
    HasDerivWithinAt (halfProjection P) (halfWeight P t) (Icc a b) t :=by
  unfold halfProjection halfWeight scalarProjection
  simpa [real_inner_smul_right] using (hasDerivWithinAt_const t (Icc a b) P.θ).inner ℝ (P.γderiv t ht)

theorem halfProjection_FTC {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)
    {x y:ℝ}(hxy:x ≤ y)(hx:x∈Icc a b)(hy:y∈Icc a b):
    halfProjection P y-halfProjection P x=∫t in x..y,halfWeight P t :=
  interval_FTC_closed hxy hx hy _ _ (halfProjection_continuous P) (halfWeight_continuous P) (fun _ ht=>halfProjection_hasDeriv P ht)

theorem halfProjection_lower {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)
    {x y:ℝ}(hxy:x ≤ y)(hx:x∈Icc a b)(hy:y∈Icc a b):
    (P.c/(m+1:ℝ))*(y-x)^(m+1) ≤ halfProjection P y-halfProjection P x :=by
  have hSide:t₀ ≤ x ∨ y ≤ t₀:=P.side.imp (fun h=>h.trans hx.1) (fun h=>hy.2.trans h)
  rw [halfProjection_FTC P hxy hx hy,show P.c/(m+1:ℝ)*(y-x)^(m+1)=P.c*((y-x)^(m+1)/(m+1:ℝ)) by ring]
  refine (mul_le_mul_of_nonneg_left (halfPower_integral_lower m hxy hSide) P.cpos.le).trans ?_
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy
  · exact (((continuous_id.sub continuous_const).abs.pow m).continuousOn.const_mul P.c).intervalIntegrable
  · exact ((halfWeight_continuous P).mono (by rw [uIcc_of_le hxy];exact Icc_subset_Icc hx.1 hy.2)).intervalIntegrable
  · intro t ht
    unfold halfWeight
    rw [mul_comm P.c]
    exact mul_le_mul_of_nonneg_left (P.Vnormal t (Icc_subset_Icc hx.1 hy.2 ht)) (pow_nonneg (abs_nonneg _) _)

theorem halfProjection_strictMono {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m):
    StrictMonoOn (halfProjection P) (Icc a b) :=by
  intro x hx y hy hxy
  have hh:=halfProjection_lower P hxy.le hx hy
  have hPos:0<(P.c/(m+1:ℝ))*(y-x)^(m+1):=by have:=P.cpos;positivity
  linarith

theorem halfArc_inverseLip {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}(P:HalfMotionData d γ a b t₀ m)
    {x y:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b):
    dist (γ x) (γ y) ≤ 2*|halfProjection P x-halfProjection P y| :=by
  have hLocal (x y:ℝ)(hx:x∈Icc a b)(hy:y∈Icc a b)(hxy:x ≤ y):
      ‖γ y-γ x‖ ≤ 2*(halfProjection P y-halfProjection P x) :=by
    have hC:ContinuousOn (fun t=>|t-t₀|^m•P.V t) (Icc a b):=
      ((continuous_id.sub continuous_const).abs.pow m).continuousOn.smul P.Vcont
    rw [interval_FTC_closed hxy hx hy _ _ P.γcont hC P.γderiv,halfProjection_FTC P hxy hx hy,←intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    apply intervalIntegral.integral_mono_on hxy
    · exact ((hC.norm).mono (by rw [uIcc_of_le hxy];exact Icc_subset_Icc hx.1 hy.2)).intervalIntegrable
    · exact (((halfWeight_continuous P).const_mul 2).mono (by rw [uIcc_of_le hxy];exact Icc_subset_Icc hx.1 hy.2)).intervalIntegrable
    · intro t ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),halfWeight]
      rw [←mul_assoc,show 2*|t-t₀|^m=|t-t₀|^m*2 by ring,mul_assoc]
      exact mul_le_mul_of_nonneg_left (P.Vratio t (Icc_subset_Icc hx.1 hy.2 ht)) (pow_nonneg (abs_nonneg _) _)
  rcases le_total x y with h|h
  · rw [dist_comm,dist_eq_norm,abs_of_nonpos (sub_nonpos.mpr ((halfProjection_strictMono P).monotoneOn hx hy h)),neg_sub]
    exact hLocal x y hx hy h
  · rw [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr ((halfProjection_strictMono P).monotoneOn hy hx h))]
    exact hLocal y x hy hx h

end
end R543.Actual
