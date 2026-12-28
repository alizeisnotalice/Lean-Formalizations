module
public import R552.ActualComparisonDomain
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonL (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)/(2*Real.pi:ℝ)

def actualComparisonF (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
    actualToothInverse n hn p (uniformToothMap (p:ℝ) ((2*Real.pi:ℝ)*w))

def actualComparisonLambda (n : ℕ) (p : StrictExponent) : ℝ := toothSlope n p/(Real.pi*p)
def actualComparisonC (p : StrictExponent) : ℝ := 1/2-1/(p:ℝ)

theorem actualComparisonL_domain {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) {z : ℂ}
    (hz : z∈upperHalfPlane) (h0 : 0≤z.re) (h1 : z.re≤2*Real.pi) :
    actualToothMap n p z∈uniformToothDomain (p:ℝ) := by
  let y := z.im
  have hy : 0<y := hz
  let f (t : ℝ) := (actualToothMap n p ((t:ℂ)+(y:ℂ)*Complex.I)).re
  have hm : StrictMono f := actual_toothMap_horizontal_strictMono hn p hy
  have hL : f 0=0 := by simpa [f] using actualToothMap_axis (n:=n) p hy
  have hT : f (2*Real.pi)=toothPeriod n p := by
    unfold f
    rw [add_comm,actualToothMap_period,Complex.add_re,Complex.ofReal_re,actualToothMap_axis p hy]
    simp [toothPeriod,toothSlope]
  have hZ : (z.re:ℂ)+(y:ℂ)*Complex.I=z := by
    apply Complex.ext <;> simp [y,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  apply actual_uniform_domain_large p hp _ _ (actualToothMap_image_subset_domain hn p ⟨z,hz,rfl⟩)
  · have H := hm.monotone h0; rw [hL] at H; unfold f at H; rwa [hZ] at H
  · have H := hm.monotone h1; rw [hT] at H; unfold f at H; rwa [hZ] at H

theorem actualComparisonL_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hz : z∈upperHalfPlane) (hdom : actualToothMap n p z∈uniformToothDomain (p:ℝ)) :
    HasDerivAt (actualComparisonL n p)
      (uniformHerglotz (p:ℝ) (periodicExp (uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)))/
        uniformForcing (p:ℝ)*(diskToothHerglotz n p (periodicExp z))⁻¹/(2*Real.pi:ℝ)) z := by
  exact ((uniformToothInverse_derivative p.2 hdom).comp z (actualToothMap_derivative hn p hz)).div_const _

theorem actualComparisonL_upper {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hdom : actualToothMap n p z∈uniformToothDomain (p:ℝ)) :
    actualComparisonL n p z∈upperHalfPlane := by
  unfold actualComparisonL
  have H := (uniformToothInverse_right p.2 hdom).1
  change 0<(uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)).im at H
  change 0<(uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)/(2*Real.pi:ℝ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos H (by positivity)

theorem actualComparisonL_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ)) {z : ℂ}
    (hz : z∈upperHalfPlane) (h0 : 0<z.re) (h1 : z.re<2*Real.pi) :
    0<(actualComparisonL n p z).re ∧ (actualComparisonL n p z).re<(n+1:ℝ) := by
  have hdom := actualComparisonL_domain hn p hp hz h0.le h1.le
  let U := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hU := uniformToothInverse_right p.2 hdom
  have hr := (actualToothMap_vertical_strip_iff hn p hz).mp ⟨h0,h1⟩
  have hC : uniformOffset (p:ℝ)≤0 := by unfold uniformOffset; nlinarith [Real.pi_pos]
  have hT : toothPeriod n p≤uniformOffset (p:ℝ)+(n+1:ℝ)*uniformPeriod (p:ℝ) := by
    unfold uniformOffset uniformPeriod at *
    rw [actual_toothPeriod_eq]
    linarith
  have H := (uniformToothMap_vertical_strip_iff p.2 hU.1 0 (n+1:ℤ)).mpr (by
    rw [hU.2]
    push_cast
    simp only [zero_mul,add_zero]
    exact ⟨hC.trans_lt hr.1,hr.2.trans_le hT⟩)
  unfold actualComparisonL
  simp only [Complex.div_ofReal_re]
  push_cast at H
  simp only [zero_mul] at H
  exact ⟨div_pos H.1 (by positivity),(div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr (by simpa [mul_comm] using H.2)⟩

theorem actualComparisonF_domain {n : ℕ} (p : StrictExponent) (hp : (p:ℝ)≤2) {w : ℂ}
    (hw : w∈upperHalfPlane) (h0 : 0<w.re) (h1 : w.re<(n+1:ℝ)) :
    uniformToothMap (p:ℝ) ((2*Real.pi:ℝ)*w)∈actualToothDomain n p := by
  let u : ℂ := (2*Real.pi:ℝ)*w
  have hu : u∈upperHalfPlane := by change 0<u.im; simp [u,Complex.mul_im,show 0<w.im from hw,Real.pi_pos]
  have hr : (0:ℝ)*(2*Real.pi)<u.re ∧ u.re<(n+1:ℝ)*(2*Real.pi) := by
    simp only [u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact ⟨by positivity,by nlinarith [mul_lt_mul_of_pos_left h1 (show 0<2*Real.pi by positivity)]⟩
  have H := (uniformToothMap_vertical_strip_iff p.2 hu 0 (n+1:ℤ)).mp (by exact_mod_cast hr)
  push_cast at H
  simp only [zero_mul,add_zero] at H
  exact actual_uniform_domain_small p hp H.1.le H.2.le (actual_uniformMap_image_subset_domain p.2 ⟨u,hu,rfl⟩)

theorem actualComparisonF_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈upperHalfPlane) (hdom : uniformToothMap (p:ℝ) ((2*Real.pi:ℝ)*w)∈actualToothDomain n p) :
    HasDerivAt (actualComparisonF n hn p)
      (diskToothHerglotz n p (periodicExp (actualComparisonF n hn p w))*
        (uniformForcing (p:ℝ)/uniformHerglotz (p:ℝ) (periodicExp ((2*Real.pi:ℝ)*w))*(2*Real.pi:ℝ))) w := by
  have hu : (2*Real.pi:ℝ)*w∈upperHalfPlane := by
    change 0<(((2*Real.pi:ℝ):ℂ)*w).im
    simp [Complex.mul_im,show 0<w.im from hw,Real.pi_pos]
  have hlin : HasDerivAt (fun z : ℂ => ((2*Real.pi:ℝ):ℂ)*z) ((2*Real.pi:ℝ):ℂ) w := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id w).const_mul ((2*Real.pi:ℝ):ℂ)
  exact (actualToothInverse_derivative hn p hdom).comp w ((uniformToothMap_derivative p.2 hu).comp w hlin)

end R552
