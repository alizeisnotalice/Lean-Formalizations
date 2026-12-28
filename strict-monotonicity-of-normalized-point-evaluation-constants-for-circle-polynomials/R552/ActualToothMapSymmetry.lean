module
public import R552.ActualToothMapInverse
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothWeight_even {n : ℕ} (p : StrictExponent) (t : CirclePoint) :
    toothWeight n p (AddCircle.toCircle (-t):ℂ)=toothWeight n p (AddCircle.toCircle t:ℂ) := by
  unfold toothWeight
  rw [normalizedExtremalWeight_boundary,normalizedExtremalWeight_boundary,actual_extremalDensity_even,
      AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,Complex.conj_re]

theorem actual_diskToothHerglotz_conj {n : ℕ} (p : StrictExponent) (w : ℂ) :
    diskToothHerglotz n p (conj w)=conj (diskToothHerglotz n p w) := by
  rw [toothWeight_haar_eq,toothWeight_haar_eq,←integral_conj]
  let f (t : CirclePoint) := toothKernel (conj w) (AddCircle.toCircle t:ℂ)*
    (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)
  have he (t : CirclePoint) : f (-t)=conj (toothKernel w (AddCircle.toCircle t:ℂ)*
      (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)) := by
    unfold f
    rw [actual_toothWeight_even,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    simp [toothKernel,map_mul,_root_.map_div,map_add,map_sub]
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Measure.measurePreserving_neg circleProbability).integral_comp
    (Homeomorph.neg CirclePoint).measurableEmbedding f
  simp_rw [he] at hi
  exact hi.symm

theorem periodicExp_reflect (z : ℂ) : periodicExp (-conj z)=conj (periodicExp z) := by
  unfold periodicExp
  rw [←Complex.exp_conj,map_mul,Complex.conj_I]
  congr 1
  ring

theorem actualToothMap_reflect {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    actualToothMap n p (-conj z)=-conj (actualToothMap n p z) := by
  let w := periodicExp z
  let S := (extremalPolynomial n p).roots.toFinset
  have hw := periodicExp_norm_lt hz
  have hH : 0<(diskToothHerglotz n p w).re := by
    simpa [diskToothG,Complex.mul_im] using diskToothG_positive_im (n:=n) p hw
  have hlogH : Complex.log (diskToothHerglotz n p (periodicExp (-conj z)))=
      conj (Complex.log (diskToothHerglotz n p w)) := by
    rw [periodicExp_reflect,actual_diskToothHerglotz_conj,Complex.log_conj _
      (Complex.slitPlane_arg_ne_pi (Or.inl hH))]
  have hf (s : ℂ) (hs : ‖s‖=1) : periodicRootLog (conj s) (-conj z)=conj (periodicRootLog s z) := by
    unfold periodicRootLog
    rw [periodicExp_reflect]
    change Complex.log (1-conj w/conj s)=conj (Complex.log (1-w/s))
    rw [show 1-conj w/conj s=conj (1-w/s) by simp [map_sub,map_div₀],Complex.log_conj]
    have hnorm : ‖w/s‖<1 := by rw [norm_div,hs,div_one]; exact hw
    have hre : 0<(1-w/s).re := by
      rw [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm (w/s)]
    exact Complex.slitPlane_arg_ne_pi (Or.inl hre)
  have hseam : periodicRootLog 1 (-conj z)=conj (periodicRootLog 1 z) := by simpa using hf 1 norm_one
  have hsum : (∑ s∈S,periodicRootLog s (-conj z))=conj (∑ s∈S,periodicRootLog s z) := by
    rw [map_sum]
    symm
    apply Finset.sum_bij (fun s _ => conj s) (fun s hs => actual_root_conj_mem p hs)
    · intro a ha b hb h
      simpa using congrArg conj h
    · intro s hs
      exact ⟨conj s,actual_root_conj_mem p hs,Complex.conj_conj _⟩
    · intro s hs
      exact (hf s (actual_extremal_root_property p (by simpa [S] using hs)).1).symm
  unfold actualToothMap periodicToothPrimitive
  rw [show (∑ s∈(extremalPolynomial n p).roots.toFinset,periodicRootLog s (-conj z))=
    conj (∑ s∈(extremalPolynomial n p).roots.toFinset,periodicRootLog s z) from hsum,
    hseam,hlogH]
  simp only [map_sub,map_add,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem actualToothMap_axis {n : ℕ} (p : StrictExponent) {y : ℝ} (hy : 0<y) :
    (actualToothMap n p ((y:ℂ)*Complex.I)).re=0 := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simpa [z,upperHalfPlane,Complex.mul_im] using hy
  have h : -conj z=z := by simp [z]
  have H := actualToothMap_reflect (n:=n) p hz
  rw [h] at H
  have hr := congrArg Complex.re H
  simp [Complex.neg_re,Complex.conj_re] at hr
  change (actualToothMap n p z).re=0
  linarith
end R552
