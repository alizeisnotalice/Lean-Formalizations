module
public import Gap.Core.Comparison.Mass

/-! # One-weight replacement with only the mass of the unrestricted endpoint -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

variable {η D : ℝ} {F : ℝ → Amb n → ℝ}

def movingPair (hn : 0 < n) (T : ℝ) (w : Amb n → ℝ) (F : ℝ → Amb n → ℝ) (J : Test n) :=
  average T (fun p => pair hn (p.2*Real.exp p.1) (w*F (Real.exp p.1)) w J)

theorem pair_replace_raw (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (l : ℝ)
    (hf : Charge f) (hw : Charge w) {σ : Measure (Amb n)} (he : raw w = σ) :
    pair hn l f w (exteriorLoss A) ≤
      ENNReal.ofReal (1+η) * pair hn l f w (tangentLoss A) +
        ∫⁻ x, error hn η l A f x ∂σ := by
  have hq : Measurable (Function.uncurry (fun _ : Amb n => f)) := hf.meas.comp measurable_snd
  have hh : Measurable (error hn η l A f) :=
    error_measurable hn h η measurable_const measurable_id hq
  rw [← he,raw,lintegral_withDensity_eq_lintegral_mul _ hw.meas.ennreal_ofReal hh]
  exact pair_replace hn h hη l hf hw

theorem Band.replace (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F) :
    movingPair hn T w F (exteriorLoss A) ≤
      ENNReal.ofReal (1+η) * movingPair hn T w F (tangentLoss A) +
        ENNReal.ofReal ((96/94 : ℝ)*(budget η D c C*s))*B.law univ := by
  let : IsFiniteMeasure B.law := B.finite
  have hJ := movingError_measurable hn h η hw m.hm
  have hm : Measurable (fun p => ∫⁻ x, movingError hn η A w F p x ∂B.law) :=
    hJ.lintegral_prod_right'
  unfold movingPair
  refine le_trans ?_ (add_le_add le_rfl (B.total_error hη hw he m))
  apply average_add ENNReal.ofReal_ne_top hm
  intro a ha z _
  have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _, (Real.le_log_iff_exp_le B.hT).mp ha⟩
  exact pair_replace_raw hn h hη (z*Real.exp a) (hw.mul (m.bd _ ht).charge) hw he

def constant (η D c C M : ℝ) := (96/94 : ℝ)*budget η D c C*M^2

theorem Band.replace_mass (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F) (hq : ‖weightedH2Value B.p B.q‖^2 ≤ K) :
    movingPair hn T w F (exteriorLoss A) ≤
      ENNReal.ofReal (1+η) * movingPair hn T w F (tangentLoss A) +
        ENNReal.ofReal (constant η D c C M*s*K) := by
  have hb := budget_nonneg hη (m.bd T ⟨B.hT,le_rfl⟩).hd B.hc B.hcc
  have hs := B.hs
  refine (B.replace hη hw he m).trans (add_le_add le_rfl ?_)
  apply (mul_le_mul_right (B.mass hq) _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold constant
  ring

end YauGap.Comparison
