module

public import Gap.Selection.BalancedFilter
public import Gap.Selection.IntegratedDefect

@[expose] public section

open MeasureTheory

namespace YauGap.Selection

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The four responses are formed by positive powers on the common invariant
form domain. The inverse response has one extra power of the resolvent. -/
noncomputable def liftedResponse (P R : G →L[ℝ] G) (p : ℕ) (k : ℤ) (u : G) : G :=
  normalChainBalanced P.toLinearMap R.toLinearMap p
    ((p : ℤ)-k).toNat ((p : ℤ)+k).toNat u

theorem liftedResponse_step {H : Type*} [AddCommGroup H] [Module ℝ H]
    (X value : G →ₗ[ℝ] H) (P R : G →L[ℝ] G)
    (hSplit : ∀ u, P u + R u = u) (hXP : ∀ u, X (P u) = value (R u))
    (p : ℕ) (k : ℤ) (hk₁ : -(p : ℤ) ≤ k) (hk₂ : k < p) (u : G) :
    X (liftedResponse P R p k u) = value (liftedResponse P R p (k+1) u) := by
  let a := ((p : ℤ)-(k+1)).toNat
  let b := ((p : ℤ)+k).toNat
  have ha : ((p : ℤ)-k).toNat = a+1 := by dsimp [a]; omega
  have hb : ((p : ℤ)+(k+1)).toNat = b+1 := by dsimp [b]; omega
  have hComm : Function.Commute (P : G → G) (R : G → G) :=
    resolvent_commute P.toLinearMap R.toLinearMap hSplit
  simp only [liftedResponse, ha, hb, normalChainBalanced, Function.iterate_succ_apply', map_smul]
  change (4 : ℝ)^p • X (P ((P : G → G)^[a] ((R : G → G)^[b] u))) =
    (4 : ℝ)^p • value ((P : G → G)^[a] (R ((R : G → G)^[b] u)))
  rw [hXP, ← (hComm.iterate_left a) ((R : G → G)^[b] u)]

private theorem liftedResponse_defect_le
    (B : G →L[ℝ] G →L[ℝ] ℝ) (hSym : ∀ u v, B u v = B v u) (hPos : ∀ u, 0 ≤ B u u)
    (P R : G →L[ℝ] G) (hSplit : ∀ u, P u + R u = u)
    (hCross : ∀ u, 0 ≤ B (P u) (R u))
    (p : ℕ) (k : ℤ) (hk₁ : -(p : ℤ) < k) (hk₂ : k < p) (u : G) :
    B (liftedResponse P R p k u) (liftedResponse P R p k u) ≤
      (16 : ℝ)^p * B (R (P u)) (R (P u)) := by
  let C : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := B.toLinearMap₁₂
  let a := ((p : ℤ)-k-1).toNat
  let b := ((p : ℤ)+k-1).toNat
  have ha : ((p : ℤ)-k).toNat = a+1 := by dsimp [a]; omega
  have hb : ((p : ℤ)+k).toNat = b+1 := by dsimp [b]; omega
  have hContract := resolvent_defect_contract C hSym hPos P.toLinearMap R.toLinearMap hSplit hCross
  have hP := iterate_defect_contract C P (fun v => (hContract v).1)
  have hR := iterate_defect_contract C R (fun v => (hContract v).2)
  have hComm : Function.Commute (P : G → G) (R : G → G) :=
    resolvent_commute P.toLinearMap R.toLinearMap hSplit
  have hFactor : (P : G → G)^[a+1] ((R : G → G)^[b+1] u) =
      (P : G → G)^[a] ((R : G → G)^[b] (R (P u))) := by
    simp only [Function.iterate_succ_apply]
    rw [(hComm.iterate_right b) (R u), hComm]
  have h16 : ((4 : ℝ)^p)^2 = (16 : ℝ)^p := by rw [pow_right_comm]; norm_num
  change defect C (liftedResponse P R p k u) ≤ (16 : ℝ)^p * defect C (R (P u))
  unfold liftedResponse normalChainBalanced
  rw [ha, hb]
  change defect C ((4 : ℝ)^p • ((P : G → G)^[a+1] ((R : G → G)^[b+1] u))) ≤ _
  rw [hFactor, defect_smul, h16]
  exact mul_le_mul_of_nonneg_left ((hP a _).trans (hR b _)) (by positivity)

private theorem continuous_liftedResponse (P R : ℝ → G →L[ℝ] G)
    (hP : Continuous P) (hR : Continuous R) (p : ℕ) (k : ℤ) (u : G) :
    Continuous (fun t => liftedResponse (P t) (R t) p k u) := by
  have hIter (A : ℝ → G →L[ℝ] G) (hA : Continuous A) (w : ℝ → G) (hw : Continuous w)
      (a : ℕ) : Continuous (fun t => (A t : G → G)^[a] (w t)) := by
    induction a with
    | zero => exact hw
    | succ a ih =>
      simp only [Function.iterate_succ_apply']
      exact hA.clm_apply ih
  exact continuous_const.smul
    (hIter P hP _ (hIter R hR _ continuous_const ((p : ℤ)+k).toNat) ((p : ℤ)-k).toNat)

/-- Integrated defect estimate for any of the four responses. It follows
from differentiating the defect of `P u` in the negative logarithm of scale. -/
theorem liftedResponse_log_defect
    (B : G →L[ℝ] G →L[ℝ] ℝ) (hSym : ∀ u v, B u v = B v u) (hPos : ∀ u, 0 ≤ B u u)
    (P R : ℝ → G →L[ℝ] G) (hP : Continuous P) (hR : Continuous R)
    (hSplit : ∀ t u, P t u + R t u = u)
    (hCross : ∀ t u, 0 ≤ B (P t u) (R t u))
    (u : G) (hPath : ∀ t, HasDerivAt (fun s => P s u) (R t (P t u)) t)
    (p : ℕ) (k : ℤ) (hk₁ : -(p : ℤ) < k) (hk₂ : k < p) :
    let d (t : ℝ) := B (liftedResponse (P t) (R t) p k u) (liftedResponse (P t) (R t) p k u)
    Integrable d ∧ (∫ t, d t) ≤ (16 : ℝ)^p * (B u u / 2) := by
  let response (t : ℝ) := liftedResponse (P t) (R t) p k u
  let d (t : ℝ) := B (response t) (response t)
  let f (t : ℝ) := B (R t (P t u)) (R t (P t u))
  obtain ⟨hI, hBound⟩ := integrated_mixed_resolvent_defect B hSym hPos P R hSplit hCross u hPath
    (hR.clm_apply (hP.clm_apply continuous_const))
  have hIf : Integrable (fun t => (16 : ℝ)^p * f t) := hI.const_mul _
  have hContinuous : Continuous response := continuous_liftedResponse P R hP hR p k u
  have hD : Continuous d := (B.continuous.comp hContinuous).clm_apply hContinuous
  have hLe (t : ℝ) : d t ≤ (16 : ℝ)^p * f t :=
    liftedResponse_defect_le B hSym hPos (P t) (R t) (hSplit t) (hCross t) p k hk₁ hk₂ u
  have hId : Integrable d := hIf.mono' hD.aestronglyMeasurable
    (ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (hPos (response t))]; exact hLe t))
  refine ⟨hId, (integral_mono hId hIf hLe).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hBound (by positivity)

end YauGap.Selection
