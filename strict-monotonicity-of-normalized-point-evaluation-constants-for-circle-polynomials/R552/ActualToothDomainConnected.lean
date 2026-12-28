module
public import R552.ActualToothDomain
public import Mathlib.Analysis.Convex.PathConnected
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothDomain_join_vertical {n : ℕ} (p : StrictExponent) {z w : ℂ}
    (hz : z∈actualToothDomain n p) (hre : w.re=z.re) (him : z.im≤w.im) :
    JoinedIn (actualToothDomain n p) z w := by
  apply JoinedIn.of_segment_subset
  rintro v ⟨a,b,ha,hb,hab,rfl⟩
  apply actual_toothDomain_upward p hz
  · simp [Complex.add_re,Complex.real_smul,Complex.mul_re,hre]
    linear_combination z.re*hab
  · simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr him), congrArg (fun t : ℝ => t*z.im) hab]

theorem actual_toothDomain_join_above {n : ℕ} (p : StrictExponent) {z w : ℂ}
    (hz : 0<z.im) (hw : 0<w.im) :
    JoinedIn (actualToothDomain n p) z w := by
  apply JoinedIn.of_segment_subset
  exact (actual_upperHalfPlane_convex.segment_subset hz hw).trans (fun v hv => actual_toothDomain_above p hv)

theorem actual_toothDomain_pathConnected (n : ℕ) (p : StrictExponent) : IsPathConnected (actualToothDomain n p) := by
  rw [isPathConnected_iff]
  refine ⟨⟨Complex.I,actual_toothDomain_above p (by norm_num)⟩,?_⟩
  intro z hz w hw
  let Y := max 1 (max z.im w.im)
  let z' : ℂ := ⟨z.re,Y⟩
  let w' : ℂ := ⟨w.re,Y⟩
  have hzY : z.im≤Y := (le_max_left _ _).trans (le_max_right _ _)
  have hwY : w.im≤Y := (le_max_right _ _).trans (le_max_right _ _)
  have hY : 0<Y := zero_lt_one.trans_le (le_max_left _ _)
  exact (actual_toothDomain_join_vertical p hz (w:=z') rfl hzY).trans
    ((actual_toothDomain_join_above p (z:=z') (w:=w') hY hY).trans
      (actual_toothDomain_join_vertical p hw (w:=w') rfl hwY).symm)
end R552
