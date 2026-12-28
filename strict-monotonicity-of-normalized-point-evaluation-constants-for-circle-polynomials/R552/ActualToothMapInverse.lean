module
public import R552.ActualToothMapProper
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def actualToothInverse (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
  if h : w∈actualToothDomain n p then
    Classical.choose ((actual_toothMap_image_eq hn p).symm ▸ h)
  else 0

theorem actualToothInverse_right {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) :
    actualToothInverse n hn p w∈upperHalfPlane ∧ actualToothMap n p (actualToothInverse n hn p w)=w := by
  unfold actualToothInverse
  rw [dif_pos hw]
  exact Classical.choose_spec ((actual_toothMap_image_eq hn p).symm ▸ hw)

theorem actualToothInverse_left {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) : actualToothInverse n hn p (actualToothMap n p z)=z := by
  have hw := actualToothMap_image_subset_domain hn p ⟨z,hz,rfl⟩
  have h := actualToothInverse_right hn p hw
  exact actualToothMap_injOn hn p h.1 hz h.2

theorem actualToothDomain_open {n : ℕ} (hn : 0<n) (p : StrictExponent) : IsOpen (actualToothDomain n p) := by
  rw [←actual_toothMap_image_eq hn p]
  exact actualToothMap_open_image hn p Subset.rfl actual_upperHalfPlane_open

theorem actualToothInverse_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) :
    HasDerivAt (actualToothInverse n hn p)
      (diskToothHerglotz n p (periodicExp (actualToothInverse n hn p w))) w := by
  let z := actualToothInverse n hn p w
  have hz : z∈upperHalfPlane := (actualToothInverse_right hn p hw).1
  have hZ : actualToothMap n p z=w := (actualToothInverse_right hn p hw).2
  have ha := (actualToothMap_analytic hn p z hz).hasStrictDerivAt
  rw [(actualToothMap_derivative hn p hz).deriv] at ha
  have hH : diskToothHerglotz n p (periodicExp z)≠0 := by
    intro h
    have H := diskToothG_positive_im (n:=n) p (periodicExp_norm_lt hz)
    simp [diskToothG,h] at H
  have hleft : ∀ᶠ v in 𝓝 z,actualToothInverse n hn p (actualToothMap n p v)=v :=
    Filter.Eventually.mono (show ∀ᶠ v in 𝓝 z,v∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hz) (fun v hv => actualToothInverse_left hn p hv)
  have H := (ha.to_local_left_inverse (inv_ne_zero hH) hleft).hasDerivAt
  rwa [inv_inv,hZ] at H

theorem actualToothInverse_derivative_real_pos {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) :
    0<(deriv (actualToothInverse n hn p) w).re := by
  rw [(actualToothInverse_derivative hn p hw).deriv]
  have H := diskToothG_positive_im (n:=n) p (periodicExp_norm_lt (actualToothInverse_right hn p hw).1)
  simpa [diskToothG,Complex.mul_im] using H

theorem actualToothInverse_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    AnalyticOnNhd ℂ (actualToothInverse n hn p) (actualToothDomain n p) := by
  apply DifferentiableOn.analyticOnNhd _ (actualToothDomain_open hn p)
  intro w hw
  exact (actualToothInverse_derivative hn p hw).differentiableAt.differentiableWithinAt

theorem actualToothInverse_period {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) (k : ℤ) :
    actualToothInverse n hn p (w+((k:ℝ)*toothPeriod n p:ℝ))=
      actualToothInverse n hn p w+((k:ℝ)*(2*Real.pi):ℝ) := by
  let z := actualToothInverse n hn p w
  have hz : z∈upperHalfPlane := (actualToothInverse_right hn p hw).1
  have hz' : z+((k:ℝ)*(2*Real.pi):ℝ)∈upperHalfPlane := by
    change 0<(z+((k:ℝ)*(2*Real.pi):ℝ)).im
    have H : 0<z.im := hz
    simpa [Complex.add_im] using H
  have H := actualToothInverse_left hn p hz'
  rw [actualToothMap_int_period n p z k,(actualToothInverse_right hn p hw).2] at H
  exact H
end R552
