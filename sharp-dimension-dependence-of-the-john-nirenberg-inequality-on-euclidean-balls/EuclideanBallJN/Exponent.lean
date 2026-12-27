module

public import EuclideanBallJN.Affine
public import EuclideanBallJN.Denominators
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p q : ℝ} {Q B : Ball d} {f : Point d → ℝ}

/-- Normalized oscillation at a real exponent, centered at the ordinary mean. -/
def oscillation (p : ℝ) (B : Ball d) (f : Point d → ℝ) : ℝ :=
  (mean B fun x => |f x - mean B f| ^ p) ^ p⁻¹

def inSpace (s : Domain) (p : ℝ) (Q : Ball d) (f : Point d → ℝ) : Prop :=
  match s with
  | .parent => MemLp f (ENNReal.ofReal p) (volume.restrict Q.region)
  | .whole => ∀ B : Ball d, MemLp f (ENNReal.ofReal p) (volume.restrict B.region)

def normBound (s : Domain) (p : ℝ) (Q : Ball d) (f : Point d → ℝ) : Prop :=
  (⨆ (B : Ball d) (_ : tests s Q B), ENNReal.ofReal (oscillation p B f)) ≤ 1

def validDenom (s : Domain) (p : ℝ) (d : ℕ) (D : ℝ) : Prop :=
  ∀ (Q : Ball d) (f : Point d → ℝ), inSpace s p Q f → normBound s p Q f →
    ∀ t : ℝ, 0 < t → tail Q f t ≤ 2 * Real.exp (-t / D)

def denominator (s : Domain) (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : 0 < D) (_ : validDenom s p d D), ENNReal.ofReal D

theorem oscillation_norm (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict B.region)) :
    ENNReal.ofReal (oscillation p B f) =
      eLpNorm (fun x => f x - mean B f) (ENNReal.ofReal p) B.law := by
  have h : MemLp (fun x => f x - mean B f) (ENNReal.ofReal p) B.law :=
    B.mem_law (hf.sub (memLp_const (mean B f)))
  rw [h.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, Ball.law_integral, oscillation]

theorem oscillation_mono (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict B.region)) :
    ENNReal.ofReal (oscillation p B f) ≤ ENNReal.ofReal (oscillation q B f) := by
  have he := ENNReal.ofReal_le_ofReal hpq
  rw [oscillation_norm hp (hf.mono_exponent he), oscillation_norm (hp.trans_le hpq) hf]
  exact eLpNorm_le_eLpNorm_of_exponent_le he

theorem denominator_antitone (s : Domain) (d : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
    denominator s q d ≤ denominator s p d := by
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun ha =>
    iInf_le_of_le D (iInf_le_of_le hD (iInf_le_of_le ?_ le_rfl))
  intro Q f hf hn
  apply ha Q f
  · cases s with
    | parent => exact MemLp.mono_exponent hf (ENNReal.ofReal_le_ofReal hpq)
    | whole => exact fun B => (hf B).mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  · refine le_trans (iSup_mono fun B => iSup_mono fun hB =>
      oscillation_mono hp hpq ?_) hn
    cases s with
    | parent => exact MemLp.mono_measure (Measure.restrict_mono hB le_rfl) hf
    | whole => exact hf B

@[simp] theorem denominator_one (s : Domain) (d : ℕ) :
    denominator s 1 d = best s .one d := by
  cases s <;> simp [denominator, best, validDenom, Admissible, inSpace, space, Moment.power,
    normBound, seminorm, oscillation, osc]

@[simp] theorem denominator_two (s : Domain) (d : ℕ) :
    denominator s 2 d = best s .two d := by
  cases s <;> simp [denominator, best, validDenom, Admissible, inSpace, space, Moment.power,
    normBound, seminorm, oscillation, osc, Real.sqrt_eq_rpow, one_div]

theorem endpoint_comparison (s : Domain) (d : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    best s .two d ≤ denominator s p d ∧ denominator s p d ≤ best s .one d := by
  rw [← denominator_one, ← denominator_two]
  exact ⟨denominator_antitone s d (zero_lt_one.trans_le hp) hp',
    denominator_antitone s d zero_lt_one hp⟩

end EuclideanBallJN
