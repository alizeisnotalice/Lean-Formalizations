module
public import R564R566.ParameterLaw
@[expose] public section
noncomputable section
open scoped BigOperators
open Set Finset MeasureTheory
namespace PTZ.R564R566
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem intAverage_fun_add (w:IntWeights) (f g:ℤ→E) :
    intAverage w (fun s=>f s+g s) = intAverage w f+intAverage w g := by
  simp [intAverage,Finsupp.sum,smul_add,sum_add_distrib]

theorem intAverage_fun_sub (w:IntWeights) (f g:ℤ→E) :
    intAverage w (fun s=>f s-g s) = intAverage w f-intAverage w g := by
  simp [intAverage,Finsupp.sum,smul_sub,sum_sub_distrib]

theorem intAverage_fun_const (w:IntWeights) (hw:IsFiniteProb w) (x:E) :
    intAverage w (fun _=>x) = x := by
  unfold intAverage Finsupp.sum
  rw [←sum_smul]
  change lawMass w • x=x
  rw [hw.2,one_smul]

theorem intAverage_fun_nonneg (w:IntWeights) (hw:IsFiniteProb w) (f:ℤ→ℝ)
    (hf:∀ s,0≤f s) : 0≤ intAverage w f := by
  unfold intAverage Finsupp.sum
  exact sum_nonneg (fun _ _=>mul_nonneg (hw.1 _) (hf _))

theorem intAverage_fun_mono (w:IntWeights) (hw:IsFiniteProb w) (f g:ℤ→ℝ)
    (h:∀ s∈w.coeff.support,f s≤g s) : intAverage w f≤ intAverage w g := by
  unfold intAverage Finsupp.sum
  apply sum_le_sum
  intro s hs
  exact mul_le_mul_of_nonneg_left (h s hs) (hw.1 s)

theorem intAverage_norm_le_average (w:IntWeights) (hw:IsFiniteProb w) (f:ℤ→E) :
    ‖intAverage w f‖≤ intAverage w (fun s=>‖f s‖) := by
  unfold intAverage Finsupp.sum
  refine (norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (hw.1 _)]
  rfl

/-- Jensen for the literal positive finite integer law. -/
theorem intAverage_jensen_square (w:IntWeights) (hw:IsFiniteProb w) (f:ℤ→E) :
    ‖intAverage w f‖^2 ≤ intAverage w (fun s=>‖f s‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (intAverage_norm_le_average w hw f) 2).trans ?_
  unfold intAverage Finsupp.sum
  have h := (convexOn_pow (𝕜:=ℝ) 2).map_sum_le
    (t:=w.coeff.support) (w:=w.coeff) (p:=fun s=>‖f s‖)
    (fun s _=>hw.1 s) hw.2 (fun s _=>norm_nonneg (f s))
  exact h

theorem intAverage_mul_right (w:IntWeights) (f:ℤ→ℂ) (z:ℂ) :
    intAverage w (fun s=>f s*z)=intAverage w f*z := by
  simp [intAverage,Finsupp.sum,Finset.sum_mul,Complex.real_smul,mul_assoc]

theorem intAverage_mul_left (w:IntWeights) (f:ℤ→ℂ) (z:ℂ) :
    intAverage w (fun s=>z*f s)=z*intAverage w f := by
  simp_rw [mul_comm z]
  exact intAverage_mul_right w f z

theorem intAverage_comm (w v:IntWeights) (f:ℤ→ℤ→E) :
    intAverage w (fun d=>intAverage v (f d)) =
      intAverage v (fun s=>intAverage w (fun d=>f d s)) := by
  unfold intAverage Finsupp.sum
  simp_rw [smul_sum,smul_smul,mul_comm]
  exact Finset.sum_comm

end PTZ.R564R566

namespace PTZ.R564R566
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem intAverage_prob_support_norm_le (w:IntWeights) (hw:IsFiniteProb w) (f:ℤ→E)
    (B:ℝ) (hb:∀ s∈w.coeff.support, ‖f s‖ ≤ B) : ‖intAverage w f‖ ≤ B := by
  refine (intAverage_norm_le_average w hw f).trans ?_
  rw [←intAverage_fun_const w hw B]
  exact intAverage_fun_mono w hw _ _ hb

theorem intAverage_congr_support (w:IntWeights) {f g:ℤ→E}
    (hf:∀ s∈w.coeff.support,f s=g s) : intAverage w f=intAverage w g := by
  unfold intAverage Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  simp only [hf s hs]

end PTZ.R564R566
