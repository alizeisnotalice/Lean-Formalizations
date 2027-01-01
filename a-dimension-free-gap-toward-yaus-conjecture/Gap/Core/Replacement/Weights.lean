module
public import Gap.Core.Replacement.Calculus

/-! # Smooth logarithmic and rational truncations -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def scale (γ t P : ℝ) := t^γ*P
def fraction (r : ℝ) := r/(1+r)
def response (r : ℝ) := r/(1+r)^2
def marker (t P : ℝ) := Real.log (1+scale (1/2) t P)
def tail (t P : ℝ) := P*fraction (scale (3/4) t P)
def flux (r B a : ℝ) := a/(1+r)^2 + 3*B*fraction r
def test (B a t P : ℝ) := a*P + (3*B-a)*tail t P
def dLog (t P V : ℝ) :=
  marker t P*V + fraction (scale (1/2) t P)*(V+P/(2*t))
def dTest (B a t P V : ℝ) :=
  let r := scale (3/4) t P
  flux r B a*V + 3*B*response r*V + (3/4)*(3*B-a)*response r*P/t

theorem pos_scale {P : ℝ} (γ : ℝ) (ht : 0 < t) (hP : 0 < P) : 0 < scale γ t P :=
  mul_pos (Real.rpow_pos_of_pos ht γ) hP

theorem frac_mem {r : ℝ} (hr : 0 ≤ r) : fraction r ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hr (by positivity),(div_le_one (by positivity : 0<1+r)).mpr (by linarith)⟩

theorem resp_mem {r : ℝ} (hr : 0 ≤ r) : response r ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hr (sq_nonneg _),(div_le_one (by positivity : 0<(1+r)^2)).mpr
    (by nlinarith [sq_nonneg r])⟩

theorem scale_dt {P : ℝ → ℝ} {V : ℝ} (γ : ℝ) (ht : 0 < t) (h : HasDerivAt P V t) :
    HasDerivAt (fun v => scale γ v (P v)) (t^γ*(V+γ*P t/t)) t := by
  convert (power_deriv γ ht).mul h using 1
  · rfl
  · ring

theorem log_dt {P : ℝ → ℝ} {V : ℝ} (ht : 0 < t) (hP : 0 < P t) (h : HasDerivAt P V t) :
    HasDerivAt (fun v => P v * marker v (P v)) (dLog t (P t) V) t := by
  have hr := pos_scale (1/2) ht hP
  have hd := ((scale_dt (1/2) ht h).const_add 1).log (by linarith)
  convert h.mul hd using 1
  · rfl
  · unfold dLog fraction marker scale
    ring

theorem fraction_dt {r : ℝ → ℝ} {d : ℝ} (hr : 0 < r t) (h : HasDerivAt r d t) :
    HasDerivAt (fun u => fraction (r u)) (d/(1+r t)^2) t := by
  convert h.div (h.const_add 1) (by linarith) using 1
  · rfl
  · ring

theorem test_dt {P : ℝ → ℝ} {V : ℝ} (B a : ℝ)
    (ht : 0 < t) (hP : 0 < P t) (h : HasDerivAt P V t) :
    HasDerivAt (fun v => test B a v (P v)) (dTest B a t (P t) V) t := by
  have hr := pos_scale (3/4) ht hP
  have hd := fraction_dt (r := fun v => scale (3/4) v (P v)) hr (scale_dt (3/4) ht h)
  convert (h.const_mul a).add ((h.mul hd).const_mul (3*B-a)) using 1
  · rfl
  · dsimp only [dTest,flux,response,fraction,scale] at *
    field_simp
    ring

end YauGap.Replacement
