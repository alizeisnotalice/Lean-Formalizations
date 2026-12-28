module
public import R552.ActualRootArcGeometry
public import Mathlib.Analysis.ODE.Gronwall
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def toothRootRatioForcing (n : ℕ) (p : StrictExponent) (s w : ℂ) : ℂ :=
    (toothRegularCoeff n p s w-1)*toothRootRatioLimit n p s+1/w

theorem actual_toothRootRatioForcing_continuousAt {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) : ContinuousAt (toothRootRatioForcing n p s) s := by
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  unfold toothRootRatioForcing
  exact (((actual_toothRegularCoeff_continuousAt p hs).sub continuousAt_const).mul continuousAt_const).add
    (continuousAt_const.div continuousAt_id hs0)

theorem actual_toothRootRatioForcing_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) : toothRootRatioForcing n p s s=0 := by
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  unfold toothRootRatioForcing
  rw [toothRegularCoeff_at_root p hu]
  exact actual_toothRootRatioLimit_equation hn p hs

theorem actual_rootRatio_arc_control {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) {ε θ C δ : ℝ}
    (hε : 0<ε) (hε' : ε<1/2) (hθ : |θ|≤Real.pi)
    (hC : 0≤C) (hδ : 0≤δ)
    (hinside : ∀ t∈Icc (0:ℝ) 1,‖rootApproachArc s ε θ t‖<1)
    (hcoeff : ∀ w : ℂ,‖w-s‖=ε→‖toothRegularCoeff n p s w-1‖≤C)
    (hforcing : ∀ w : ℂ,‖w-s‖=ε→‖toothRootRatioForcing n p s w‖≤δ)
    (hstart : ‖toothRootRatio n p s (rootApproachArc s ε θ 0)-toothRootRatioLimit n p s‖≤δ) :
    ‖toothRootRatio n p s (rootApproachArc s ε θ 1)-toothRootRatioLimit n p s‖
      ≤gronwallBound δ (Real.pi*C) (Real.pi*δ) 1 := by
  let A := rootApproachArc s ε θ
  let R := toothRootRatio n p s
  let K := toothRootRatioLimit n p s
  let F (t : ℝ) := R (A t)-K
  let B (t : ℝ) := toothRegularCoeff n p s (A t)-1
  let E (t : ℝ) := toothRootRatioForcing n p s (A t)
  let D (t : ℝ) := Complex.I*(θ:ℂ)*(B t*F t+E t)
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hdist (t : ℝ) : ‖A t-s‖=ε := actual_rootApproachArc_dist hsu hε θ t
  have hnz (t : ℝ) : A t≠0 := by
    intro h
    have H := hdist t
    rw [h,zero_sub,norm_neg,hsu] at H
    linarith
  have hns (t : ℝ) : A t-s≠0 := by
    intro h; have H := hdist t; rw [h,norm_zero] at H; linarith
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hR := actual_toothRootRatio_ode hn p hs (hinside t ht) (hnz t)
    have hA := actual_rootApproachArc_derivative s ε θ t
    have H := ((hR.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hA).sub_const K
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at H
    convert H using 1
    · rfl
    · change Complex.I*(θ:ℂ)*(B t*F t+E t)=Complex.I*(θ:ℂ)*(A t-s)*
        (((toothRegularCoeff n p s (A t)-1)*R (A t)+1/A t)/(A t-s))
      unfold B F E toothRootRatioForcing
      field_simp [hns t,hnz t]
      ring
  have hbound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤(Real.pi*C)*‖F t‖+Real.pi*δ := by
    have hB : ‖B t‖≤C := hcoeff (A t) (hdist t)
    have hE : ‖E t‖≤δ := hforcing (A t) (hdist t)
    unfold D
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    calc _≤|θ| * (‖B t*F t‖+‖E t‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _≤|θ| * (C*‖F t‖+δ) := by rw [norm_mul]; gcongr
      _≤Real.pi*(C*‖F t‖+δ) := mul_le_mul_of_nonneg_right hθ (by positivity)
      _=_ := by ring
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hstart hbound
    1 (by simp : (1:ℝ)∈Icc 0 1)
  simpa only [sub_zero] using H

end R552
