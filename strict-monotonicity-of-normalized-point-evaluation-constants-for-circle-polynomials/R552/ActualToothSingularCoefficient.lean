module
public import R552.ActualToothRadialRootLimits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothRootOrder (p : StrictExponent) (s : ℂ) : ℝ := if s=1 then 2 else p

def toothRegularCoeff (n : ℕ) (p : StrictExponent) (s w : ℂ) : ℂ :=
  (if s=1 then w+1+(w-1)*((p:ℝ):ℂ)/2*(∑ t∈(extremalPolynomial n p).roots.toFinset,toothKernel t w)
  else ((p:ℝ):ℂ)/2*(w+s)+(w-s)*(toothKernel 1 w+((p:ℝ):ℂ)/2*
    (∑ t∈(extremalPolynomial n p).roots.toFinset.erase s,toothKernel t w)))/w

theorem actual_toothRootOrder_gt_one (p : StrictExponent) (s : ℂ) : 1<toothRootOrder p s := by
  unfold toothRootOrder
  split_ifs <;> linarith [p.2]

theorem toothRegularCoeff_at_root {n : ℕ} (p : StrictExponent) {s : ℂ} (hs : ‖s‖=1) :
    toothRegularCoeff n p s s=(toothRootOrder p s:ℂ) := by
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hs; norm_num at hs
  unfold toothRegularCoeff toothRootOrder
  by_cases h : s=1
  · subst s; norm_num
  · simp only [h,if_false,sub_self,zero_mul,add_zero,Complex.ofReal_ofNat]
    field_simp [hs0]
    ring

theorem toothRegularCoeff_eq {n : ℕ} (p : StrictExponent) {s w : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) (hw : ‖w‖<1) :
    toothRegularCoeff n p s w=(w-s)*toothAngularCoeff n p w/w := by
  classical
  unfold toothRegularCoeff toothAngularCoeff
  let S := (extremalPolynomial n p).roots.toFinset
  by_cases h : s=1
  · subst s
    have hw1 : w-1≠0 := sub_ne_zero.mpr (by intro H; rw [H,norm_one] at hw; linarith)
    simp only [if_true]
    congr 1
    unfold toothKernel
    field_simp [hw1]
  · have hroot : s∈S := by rcases hs with he|he; exact False.elim (h he); simpa [S] using he
    have hsu := (actual_extremal_root_property (n:=n) p (by simpa [S] using hroot)).1
    have hws : w-s≠0 := sub_ne_zero.mpr (by intro he; rw [he,hsu] at hw; linarith)
    simp only [h,if_false]
    change (((p:ℝ):ℂ)/2*(w+s)+(w-s)*(toothKernel 1 w+((p:ℝ):ℂ)/2*(∑ t∈S.erase s,toothKernel t w)))/w=
      (w-s)*(toothKernel 1 w+((p:ℝ):ℂ)/2*(∑ t∈S,toothKernel t w))/w
    rw [←Finset.add_sum_erase _ _ hroot]
    congr 1
    have H : (w-s)*toothKernel s w=w+s := by unfold toothKernel; field_simp [hws]
    linear_combination -((p:ℝ):ℂ)/2*H

theorem toothKernel_continuousAt_param {t w : ℂ} (h : w≠t) : ContinuousAt (toothKernel t) w := by
  unfold toothKernel
  exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h)

theorem finite_sum_continuousAt {S : Finset ℂ} {f : ℂ → ℂ → ℂ} {w : ℂ}
    (h : ∀ t∈S,ContinuousAt (f t) w) : ContinuousAt (fun z => ∑ t∈S,f t z) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0:ℂ)) w)
  | @insert t S ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self _ _)).add (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem actual_toothRegularCoeff_continuousAt {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) : ContinuousAt (toothRegularCoeff n p s) s := by
  classical
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hsu; norm_num at hsu
  unfold toothRegularCoeff
  by_cases h : s=1
  · subst s; simp only [if_true]
    apply ContinuousAt.div _ (continuousAt_id) (by norm_num)
    apply ContinuousAt.add (continuousAt_id.add continuousAt_const)
    apply ContinuousAt.mul (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).div_const _)
    apply finite_sum_continuousAt
    intro t ht
    exact toothKernel_continuousAt_param (Ne.symm (actual_extremal_root_property p (by simpa using ht)).2)
  · simp only [h,if_false]
    apply ContinuousAt.div _ continuousAt_id hs0
    apply ContinuousAt.add (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
    apply ContinuousAt.mul (continuousAt_id.sub continuousAt_const)
    apply ContinuousAt.add (toothKernel_continuousAt_param h)
    apply ContinuousAt.mul continuousAt_const
    apply finite_sum_continuousAt
    intro t ht
    exact toothKernel_continuousAt_param (Ne.symm (Finset.mem_erase.mp ht).1)

def toothRootRatio (n : ℕ) (p : StrictExponent) (s w : ℂ) : ℂ := diskToothHerglotz n p w/(w-s)

theorem actual_toothRootRatio_ode {n : ℕ} (hn : 0<n) (p : StrictExponent) {s w : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) (hw : ‖w‖<1) (hw0 : w≠0) :
    HasDerivAt (toothRootRatio n p s)
      (((toothRegularCoeff n p s w-1)*toothRootRatio n p s w+1/w)/(w-s)) w := by
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hws : w-s≠0 := sub_ne_zero.mpr (by intro h; rw [h,hsu] at hw; linarith)
  let H := diskToothHerglotz n p
  have hH : HasDerivAt H (deriv H w) w := (diskToothHerglotz_hasDerivAt p hw).differentiableAt.hasDerivAt
  have h := hH.div ((hasDerivAt_id w).sub_const s) hws
  have hode := actual_diskToothHerglotz_ODE hn p hw
  rw [toothRegularCoeff_eq p hs hw]
  convert h using 1
  · rfl
  · unfold toothRootRatio
    change _=(deriv H w*(w-s)-H w*1)/(w-s)^2
    field_simp [hws,hw0]
    linear_combination -(w-s)*hode

end R552
