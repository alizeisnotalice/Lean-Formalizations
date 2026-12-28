module
public import R552.ActualUniformDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformToothInverse (p : ℝ) (hp : 1<p) (w : ℂ) : ℂ :=
  if h : w∈uniformToothDomain p then
    Classical.choose ((actual_uniformMap_image_eq hp).symm ▸ h)
  else 0

theorem uniformToothInverse_right {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : w∈uniformToothDomain p) :
    uniformToothInverse p hp w∈upperHalfPlane ∧ uniformToothMap p (uniformToothInverse p hp w)=w := by
  unfold uniformToothInverse
  rw [dif_pos hw]
  exact Classical.choose_spec ((actual_uniformMap_image_eq hp).symm ▸ hw)

theorem uniformToothInverse_left {p : ℝ} (hp : 1<p) {z : ℂ}
    (hz : z∈upperHalfPlane) : uniformToothInverse p hp (uniformToothMap p z)=z := by
  have hw := actual_uniformMap_image_subset_domain hp ⟨z,hz,rfl⟩
  have h := uniformToothInverse_right hp hw
  exact uniformToothMap_injOn hp h.1 hz h.2

theorem uniformToothDomain_open {p : ℝ} (hp : 1<p) : IsOpen (uniformToothDomain p) := by
  rw [←actual_uniformMap_image_eq hp]
  exact actual_uniformMap_open_image hp Subset.rfl actual_upperHalfPlane_open

theorem uniformToothInverse_derivative {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : w∈uniformToothDomain p) :
    HasDerivAt (uniformToothInverse p hp)
      (uniformHerglotz p (periodicExp (uniformToothInverse p hp w))/uniformForcing p) w := by
  let z := uniformToothInverse p hp w
  have hz : z∈upperHalfPlane := (uniformToothInverse_right hp hw).1
  have hZ : uniformToothMap p z=w := (uniformToothInverse_right hp hw).2
  have ha := (actual_uniformMap_analytic hp z hz).hasStrictDerivAt
  rw [(uniformToothMap_derivative hp hz).deriv] at ha
  have hH : uniformHerglotz p (periodicExp z)≠0 := by
    intro h
    have H := uniformHerglotz_positive_re (by linarith : 0<p) (periodicExp_norm_lt hz)
    simp [h] at H
  have hleft : ∀ᶠ v in 𝓝 z,uniformToothInverse p hp (uniformToothMap p v)=v :=
    Filter.Eventually.mono (show ∀ᶠ v in 𝓝 z,v∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hz) (fun v hv => uniformToothInverse_left hp hv)
  have hC : uniformForcing p≠0 := by intro h; have H := uniformForcing_re_pos (by linarith : 0<p); simp [h] at H
  have H := (ha.to_local_left_inverse (div_ne_zero hC hH) hleft).hasDerivAt
  rwa [inv_div,hZ] at H

theorem uniformToothInverse_derivative_real_pos {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : w∈uniformToothDomain p) :
    0<(deriv (uniformToothInverse p hp) w).re := by
  rw [(uniformToothInverse_derivative hp hw).deriv]
  have H := uniformHerglotz_positive_re (by linarith : 0<p) (periodicExp_norm_lt (uniformToothInverse_right hp hw).1)
  have hi : (uniformForcing p).im=0 := by unfold uniformForcing; simp [Complex.mul_im]
  rw [Complex.div_re,hi,mul_zero,zero_div,add_zero]
  exact div_pos (mul_pos H (uniformForcing_re_pos (by linarith))) (Complex.normSq_pos.mpr (by intro h; have H := uniformForcing_re_pos (by linarith : 0<p); simp [h] at H))

theorem uniformToothInverse_analytic {p : ℝ} (hp : 1<p) :
    AnalyticOnNhd ℂ (uniformToothInverse p hp) (uniformToothDomain p) := by
  apply DifferentiableOn.analyticOnNhd _ (uniformToothDomain_open hp)
  intro w hw
  exact (uniformToothInverse_derivative hp hw).differentiableAt.differentiableWithinAt

theorem uniformToothInverse_period {p : ℝ} (hp : 1<p) {w : ℂ}
    (hw : w∈uniformToothDomain p) (k : ℤ) :
    uniformToothInverse p hp (w+((k:ℝ)*uniformPeriod p:ℝ))=
      uniformToothInverse p hp w+((k:ℝ)*(2*Real.pi):ℝ) := by
  let z := uniformToothInverse p hp w
  have hz : z∈upperHalfPlane := (uniformToothInverse_right hp hw).1
  have hz' : z+((k:ℝ)*(2*Real.pi):ℝ)∈upperHalfPlane := by
    change 0<(z+((k:ℝ)*(2*Real.pi):ℝ)).im
    have H : 0<z.im := hz
    simpa [Complex.add_im] using H
  have H := uniformToothInverse_left hp hz'
  rw [actual_uniformMap_int_period p z k,(uniformToothInverse_right hp hw).2] at H
  exact H

end R552
