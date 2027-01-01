module
public import Gap.Core.Comparison.Identity

/-! # The angle replacement in Proposition 7.1 with all rates and constants -/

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

theorem average_eq {G H : ℝ × ℝ → ℝ≥0∞} (hT : 0 < T)
    (h : ∀ a : ℝ, Real.exp a ∈ Ioc 0 T → ∀ z : ℝ, G (a,z) = H (a,z)) :
    average T G = average T H := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
  have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp ha⟩
  exact congrArg movingPareto (funext (h a ht))

/-- (W:11) for the two actual rotation laws, using a bounded representative
of the quartic weight. The latter is chosen before the mask and before η. -/
theorem Band.W11 (hq : ‖weightedH2Value B.p B.q‖^2 ≤ K) :
    ∃ W : Amb n → ℝ, Charge W ∧
      (∀ᵐ x ∂weighted ρ, W x = obstacleWeight b (weightedH2Value B.p B.u) x) ∧
      ∀ (D : ℝ) (F : ℝ → Amb n → ℝ), MovingMask B D F → ∀ η : ℝ, 0 < η →
        average T (fun p => ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (p.2*Real.exp p.1)
          ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n))) ≤
          ENNReal.ofReal (1+η)*average T (fun p =>
            ENNReal.ofReal (RoundNormal.angularI n hn ρ A (p.2*Real.exp p.1)
              ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n))) +
          ENNReal.ofReal (constant η D c C M*s*K) := by
  obtain ⟨W,hW,hW',hσ⟩ := B.exists_density
  refine ⟨W,hW,hW',?_⟩
  intro D F m η hη
  have hh := B.replace_mass hη ((rho_charge B.p h).mul hW) hσ m hq
  unfold movingPair at hh
  refine le_trans (le_of_eq (average_eq B.hT ?_)) (hh.trans ?_)
  · intro a ha z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p h _ (hW.mul (m.bd _ ha).charge) hW).2.symm
  · apply add_le_add _ le_rfl
    apply mul_le_mul_right
    apply le_of_eq (average_eq B.hT ?_)
    intro a ha z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p h _ (hW.mul (m.bd _ ha).charge) hW).1

end YauGap.Comparison
