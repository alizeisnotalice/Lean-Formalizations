module

public import R543.ActualFiniteType
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology Interval
noncomputable section
set_option maxHeartbeats 7000000

def segmentPoint (x y q:ℝ):ℝ :=x+q*(y-x)

theorem segmentPoint_mem {a b x y q:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b)(hq:q∈Icc 0 1):
    segmentPoint x y q∈Icc a b :=by
  unfold segmentPoint
  constructor <;> nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hy.1),mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hx.1),
    mul_nonneg hq.1 (sub_nonneg.mpr hy.2),mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hx.2)]

theorem segmentPoint_continuous (x y:ℝ):Continuous (segmentPoint x y):=by unfold segmentPoint;fun_prop

/-- Literal FTC along the segment on a closed parameter interval. -/
theorem curve_segment_FTC {d:ℕ}{a b x y:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b)
    (F F':ℝ→EVec d)(hF:ContinuousOn F (Icc a b))(hF':ContinuousOn F' (Icc a b))
    (hDer:∀z∈Icc a b,HasDerivWithinAt F (F' z) (Icc a b) z):
    F y-F x=(y-x)•(∫q in (0:ℝ)..1,F' (segmentPoint x y q)) :=by
  let H (q:ℝ):EVec d:=F (segmentPoint x y q)
  have hMaps:MapsTo (segmentPoint x y) (Icc 0 1) (Icc a b):=fun q hq=>segmentPoint_mem hx hy hq
  have hHC:ContinuousOn H (Icc 0 1):=hF.comp (segmentPoint_continuous x y).continuousOn hMaps
  have hDC:ContinuousOn (fun q=>F' (segmentPoint x y q)) (Icc 0 1):=
    hF'.comp (segmentPoint_continuous x y).continuousOn hMaps
  have hH (q:ℝ)(hq:q∈Ioo 0 1):HasDerivAt H ((y-x)•F' (segmentPoint x y q)) q :=by
    have hLin:HasDerivAt (segmentPoint x y) (y-x) q :=by
      unfold segmentPoint
      simpa using ((hasDerivAt_id q).mul_const (y-x)).const_add x
    have hh:HasDerivWithinAt H ((y-x)•F' (segmentPoint x y q)) (Icc 0 1) q :=
      (hDer _ (hMaps (Ioo_subset_Icc_self hq))).scomp q hLin.hasDerivWithinAt hMaps
    exact hh.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) Ioo_subset_Icc_self)
  have hI:IntervalIntegrable (fun q=>(y-x)•F' (segmentPoint x y q)) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const : ContinuousOn (fun _:ℝ=>y-x) (Icc 0 1)).smul hDC
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hHC hH hI
  rw [intervalIntegral.integral_smul] at hFTC
  simpa [H,segmentPoint] using hFTC.symm

def weightedFactor {d:ℕ}(V:ℝ→EVec d)(t₀:ℝ)(m:ℕ)(t:ℝ):EVec d :=
  ∫q in (0:ℝ)..1,q^m•V (segmentPoint t₀ t q)

theorem weightedFactor_lipschitz {d:ℕ}(V:ℝ→EVec d){a b t₀:ℝ}(ht₀:t₀∈Icc a b)
    (hV:ContinuousOn V (Icc a b)){C:ℝ}(hC:0≤C)(hLip:∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖ ≤C*|x-y|)
    (m:ℕ):∀x∈Icc a b,∀y∈Icc a b,‖weightedFactor V t₀ m x-weightedFactor V t₀ m y‖≤C*|x-y| :=by
  intro x hx y hy
  have hI (z:ℝ)(hz:z∈Icc a b):IntervalIntegrable (fun q:ℝ=>q^m•V (segmentPoint t₀ z q)) volume 0 1 :=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuous_id.pow m).continuousOn.smul (hV.comp (segmentPoint_continuous t₀ z).continuousOn
      (fun q hq=>segmentPoint_mem ht₀ hz hq))
  unfold weightedFactor
  rw [←intervalIntegral.integral_sub (hI x hx) (hI y hy)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*|x-y|) ?_).trans_eq (by norm_num)
  intro q hq
  have hq':q∈Icc (0:ℝ) 1:=by rw [uIoc_of_le zero_le_one] at hq;exact Ioc_subset_Icc_self hq
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq'.1 _)]
  have hdiff:=hLip _ (segmentPoint_mem ht₀ hx hq') _ (segmentPoint_mem ht₀ hy hq')
  have he:segmentPoint t₀ x q-segmentPoint t₀ y q=q*(x-y):=by unfold segmentPoint;ring
  rw [he,abs_mul,abs_of_nonneg hq'.1] at hdiff
  have hA:‖V (segmentPoint t₀ x q)-V (segmentPoint t₀ y q)‖≤C*|x-y|:=by
    exact hdiff.trans (by nlinarith [mul_le_mul_of_nonneg_right hq'.2 (abs_nonneg (x-y))])
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq'.1 hq'.2)).trans hA

theorem weightedFactor_center {d:ℕ}(V:ℝ→EVec d)(t₀:ℝ)(m:ℕ):
    weightedFactor V t₀ m t₀=(1/(m+1:ℝ))•V t₀ :=by
  simp_rw [weightedFactor,segmentPoint,sub_self,mul_zero,add_zero,intervalIntegral.integral_smul_const,integral_pow]
  simp

theorem continuousOn_of_real_lipschitz {d:ℕ}(V:ℝ→EVec d)(S:Set ℝ){C:ℝ}(hC:0≤C)
    (hV:∀x∈S,∀y∈S,‖V x-V y‖ ≤C*|x-y|):ContinuousOn V S :=by
  have hL:LipschitzOnWith ⟨C,hC⟩ V S:=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (V x) (V y)≤C*dist x y
    simpa [dist_eq_norm,Real.norm_eq_abs] using hV x hx y hy
  exact hL.continuousOn

/-- Genuine finite-motion factor obtained by repeated FTC, retaining
a Lipschitz factor up to the endpoint; no analytic extension premise. -/
theorem stationary_factor_iterate {d:ℕ}{a b t₀:ℝ}(ht₀:t₀∈Icc a b)
    (f:ℕ→ℝ→EVec d)(m:ℕ)
    (hC:∀ j ≤ m,ContinuousOn (f j) (Icc a b))
    (hD:∀ j < m,∀t∈Icc a b,HasDerivWithinAt (f j) (f (j+1) t) (Icc a b) t)
    (hZero:∀ j < m,f j t₀=0)
    {C:ℝ}(hC₀:0≤C)(hLip:∀x∈Icc a b,∀y∈Icc a b,‖f m x-f m y‖ ≤C*|x-y|):
    ∃V:ℝ→EVec d,(∀t∈Icc a b,f 0 t=(t-t₀)^m•V t) ∧
      (∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖ ≤C*|x-y|) ∧
      ∃c:ℝ,0<c ∧ V t₀=c•f m t₀ :=by
  induction m generalizing f with
  | zero =>
    exact ⟨f 0,fun t ht=>by simp,hLip,1,one_pos,by simp⟩
  | succ m ih =>
    let g (j:ℕ):ℝ→EVec d:=f (j+1)
    obtain ⟨V,hV,hVL,c,hc,hV0⟩:=ih g (fun j hj=>hC (j+1) (by omega))
      (fun j hj=>hD (j+1) (by omega)) (fun j hj=>hZero (j+1) (by omega)) hLip
    have hVcont:=continuousOn_of_real_lipschitz V (Icc a b) hC₀ hVL
    refine ⟨weightedFactor V t₀ m,?_,weightedFactor_lipschitz V ht₀ hVcont hC₀ hVL m,?_⟩
    · intro t ht
      have hFTC:=curve_segment_FTC ht₀ ht (f 0) (f 1) (hC 0 (by omega)) (hC 1 (by omega)) (hD 0 (by omega))
      rw [hZero 0 (by omega),sub_zero] at hFTC
      have hEq: (∫q in (0:ℝ)..1,f 1 (segmentPoint t₀ t q)) =
          (t-t₀)^m•weightedFactor V t₀ m t :=by
        unfold weightedFactor
        rw [←intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro q hq
        have hq':q∈Icc (0:ℝ) 1:=by simpa [uIcc_of_le zero_le_one] using hq
        have hh:=hV (segmentPoint t₀ t q) (segmentPoint_mem ht₀ ht hq')
        change f 1 (segmentPoint t₀ t q)=_ at hh
        change f 1 (segmentPoint t₀ t q) = (t-t₀)^m•q^m•V (segmentPoint t₀ t q)
        rw [hh,show segmentPoint t₀ t q-t₀=q*(t-t₀) by unfold segmentPoint;ring,mul_pow,smul_smul]
        congr 1
        ring
      rw [hEq,smul_smul,←pow_succ'] at hFTC
      exact hFTC
    · refine ⟨(1/(m+1:ℝ))*c,by positivity,?_⟩
      rw [weightedFactor_center,hV0,smul_smul]

end
end R543.Actual
