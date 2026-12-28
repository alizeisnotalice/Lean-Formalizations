module
public import R552.ActualToothAngleInverse
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def actualToothPotential (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) (θ : ℝ) : ℝ :=
    actualBoundaryPotential n p (actualToothAngleInverse n hn p j θ)

def actualToothNormalFactor (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) (θ : ℝ) : ℝ :=
    ‖toothBoundaryValue n p (periodicExp (actualToothAngleInverse n hn p j θ))‖/
      Real.sin (actualToothAngleInverse n hn p j θ/2)

theorem actualToothNormalFactor_nonneg {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {θ : ℝ}
    (hθ : θ∈toothAngleInterval) : 0≤actualToothNormalFactor n hn p j θ := by
  have ht := actual_toothGap_between_nodes p j (actual_toothAngleInverse_right hn p j hθ).1
  exact div_nonneg (norm_nonneg _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2.1])).le

theorem actualToothPotential_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {θ : ℝ}
    (hθ : θ∈toothAngleInterval) :
    HasDerivAt (actualToothPotential n hn p j)
      (-Real.tan θ*(actualToothNormalFactor n hn p j θ)^2/4) θ := by
  let t := actualToothAngleInverse n hn p j θ
  let B := toothBoundaryValue n p (periodicExp t)
  have ht := actual_toothGap_between_nodes p j (actual_toothAngleInverse_right hn p j hθ).1
  have hB : 0<B.re := actual_toothGap_boundary_re_pos p ht
  have hB0 : B≠0 := by intro h; rw [h,Complex.zero_re] at hB; linarith
  have hsin : 0<Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2.1])
  have he : B.arg=θ := (actual_toothAngleInverse_right hn p j hθ).2
  have hD := (actualBoundaryPotential_derivative (n:=n) p ht.1 ht.2.1).comp θ (actual_toothAngleInverse_derivative hn p j hθ)
  convert hD using 1
  · rfl
  change -Real.tan θ*(‖B‖/Real.sin (t/2))^2/4=(-B.im/(4*Real.sin (t/2)^2))*((B⁻¹).re)⁻¹
  rw [←he,Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg hB0,Complex.inv_re,Complex.normSq_eq_norm_sq]
  field_simp [hB.ne',norm_ne_zero_iff.mpr hB0,hsin.ne']

theorem actualToothNormalFactor_pair {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    (hj : 2*j.val≤n) {θ : ℝ} (hθ : θ∈Ioo 0 (Real.pi/2)) :
    actualToothNormalFactor n hn p j θ≤actualToothNormalFactor n hn p j (-θ) := by
  have hθ' : θ∈toothAngleInterval := by change -Real.pi/2<θ∧θ<Real.pi/2; constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]
  have hθ'' : -θ∈toothAngleInterval := by change -Real.pi/2< -θ∧-θ<Real.pi/2; constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]
  have H := actual_toothAngleInverse_right hn p j hθ'
  have H' := actual_toothAngleInverse_right hn p j hθ''
  unfold actualToothNormalFactor
  apply actual_tooth_normal_comparison hn p j hj H'.1 H.1
  · rw [H.2,H'.2]
  · rw [H.2]; exact hθ.1

theorem actual_rootPotential_ordered {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    (hj0 : 0<j.val) (hj : 2*j.val≤n) :
    actualBoundaryPotential n p (toothNode n p j.castSucc)≤actualBoundaryPotential n p (toothNode n p j.succ) := by
  let A := actualToothPotential n hn p j
  let B := actualToothNormalFactor n hn p j
  let D (θ : ℝ) := A θ-A (-θ)
  let R := Real.pi/2
  have hR : 0<R := by dsimp [R]; positivity
  have hθ (θ : ℝ) (h : θ∈Ico 0 R) : θ∈toothAngleInterval∧ -θ∈toothAngleInterval := by
    change 0≤θ ∧ θ<Real.pi/2 at h
    constructor
    · change -Real.pi/2<θ∧θ<Real.pi/2
      constructor <;> linarith [h.1,h.2,Real.pi_pos]
    · change -Real.pi/2< -θ∧-θ<Real.pi/2
      constructor <;> linarith [h.1,h.2,Real.pi_pos]
  have hd (θ : ℝ) (h : θ∈Ico 0 R) : HasDerivAt D (Real.tan θ*(B (-θ)^2-B θ^2)/4) θ := by
    have H := (actualToothPotential_derivative hn p j (hθ θ h).1).sub
      ((actualToothPotential_derivative hn p j (hθ θ h).2).comp θ (hasDerivAt_neg θ))
    convert H using 1
    · rfl
    change _= -Real.tan θ*B θ^2/4-(-Real.tan (-θ)*B (-θ)^2/4)*(-1)
    rw [Real.tan_neg]
    ring
  have hm : MonotoneOn D (Ico 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 R) (fun θ h => (hd θ h).continuousAt.continuousWithinAt)
    · intro θ h
      exact (hd θ (interior_subset h)).differentiableAt.differentiableWithinAt
    intro θ h
    have hI := interior_subset h
    rw [(hd θ hI).deriv]
    rw [interior_Ico] at h
    have hN := actualToothNormalFactor_pair hn p j hj h
    have hnP := actualToothNormalFactor_nonneg hn p j (hθ θ hI).1
    have hSq : 0≤B (-θ)^2-B θ^2 := by
      change B θ≤B (-θ) at hN
      change 0≤B θ at hnP
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0≤B (-θ)+B θ by linarith)]
    have htan : 0≤Real.tan θ := by
      have hh : θ<Real.pi/2 := h.2
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [hh,Real.pi_pos])).le
        (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [h.1,h.2,Real.pi_pos])).le
    positivity
  have hDpos : ∀ᶠ θ in 𝓝[<] R,0≤D θ := by
    filter_upwards [Ioo_mem_nhdsLT hR] with θ h
    have H := hm (show (0:ℝ)∈Ico 0 R from ⟨le_rfl,hR⟩) ⟨h.1.le,h.2⟩ h.1.le
    simpa [D] using H
  let a := toothNode n p j.castSucc
  let b := toothNode n p j.succ
  have ha0 : 0<a := by
    rw [←actual_toothNode_zero n p]
    exact (toothNode n p).strictMono (show 0<j.castSucc from hj0)
  have hbT : b<2*Real.pi := by
    rw [←actual_toothNode_last n p]
    exact (toothNode n p).strictMono (show j.succ<Fin.last (n+1) from by change j.val+1<n+1; omega)
  have hab : a<b := (toothNode n p).strictMono Fin.castSucc_lt_succ
  have hAc := (actualBoundaryPotential_derivative (n:=n) p ha0 (hab.trans hbT)).continuousAt
  have hBc := (actualBoundaryPotential_derivative (n:=n) p (ha0.trans hab) hbT).continuousAt
  have hLeft := hAc.tendsto.comp (actual_toothAngleInverse_at_left hn p j)
  have hRight := hBc.tendsto.comp (actual_toothAngleInverse_at_right hn p j)
  have hNeg : Tendsto (fun θ : ℝ => -θ) (𝓝[<] R) (𝓝[>] (-Real.pi/2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · rw [show -Real.pi/2= -R by dsimp [R]; ring]
      exact continuous_neg.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with θ h
      change -Real.pi/2< -θ
      rw [show -Real.pi/2= -R by dsimp [R]; ring]
      exact (neg_lt_neg (show θ<R from h))
  have hLim := hRight.sub (hLeft.comp hNeg)
  exact sub_nonneg.mp (ge_of_tendsto hLim hDpos)
end R552
