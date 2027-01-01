module
public import Gap.Recovery.ActualPhaseSupportEnergy
public import Gap.Recovery.ActualPhaseP23Tail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 1500000

/-- Scaling of a nonnegative bracket by a finite constant does not need
a measurable choice of a time-dependent first-dual maximizing test. -/
theorem phase_recoveryBracket_mul_finite {ι : Type*} (J : Finset ι) (w : ι→ℝ≥0∞)
    (T : ℝ) (F : ι→ℝ→ℝ≥0∞) {a : ℝ≥0∞} (ha : a≠(⊤:ℝ≥0∞)) :
    recoveryBracket J w T (fun i t=>a*F i t)=a*recoveryBracket J w T F := by
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul' _ _ ha]
  ac_rfl

/-- The two measurable physical error components are placed first;
the first-dual cost may remain arbitrary rowwise because its existing
bound did not contain a measurable choice of test fields. -/
theorem phase_projection_bracket_upper {ι : Type*} (J : Finset ι) (w : ι→ℝ≥0∞)
    (T : ℝ) {s : ℝ} (hs : 0<s) (F E G U : ι→ℝ→ℝ≥0∞)
    (hE : ∀ i∈J,Measurable (E i)) (hG : ∀ i∈J,Measurable (G i))
    {C₀ C₁ C₂ H : ℝ≥0∞} (hC₀ : C₀≠(⊤:ℝ≥0∞)) (hC₁ : C₁≠(⊤:ℝ≥0∞)) (hC₂ : C₂≠(⊤:ℝ≥0∞))
    (hEb : recoveryBracket J w T E≤H)
    (hPoint : ∀ i∈J,F i≤ᵐ[logTime T] fun t=>
      C₀*ENNReal.ofReal s*E i t+C₁*ENNReal.ofReal s*G i t+C₂*U i t) :
    recoveryBracket J w T F/ENNReal.ofReal s≤
      C₀*H+C₁*recoveryBracket J w T G+C₂*(recoveryBracket J w T U/ENNReal.ofReal s) := by
  have hM := recoveryBracket_mono_ae J w T hPoint
  have hme (i : ι) (hi : i∈J) := (hE i hi).const_mul (C₀*ENNReal.ofReal s)
  have hmg (i : ι) (hi : i∈J) := (hG i hi).const_mul (C₁*ENNReal.ofReal s)
  have hme' : ∀ i∈J,Measurable (fun t=>C₀*ENNReal.ofReal s*E i t+C₁*ENNReal.ofReal s*G i t) :=
    fun i hi=>(hme i hi).add (hmg i hi)
  rw [recoveryBracket_add J w T (F:=fun i t=>C₀*ENNReal.ofReal s*E i t+C₁*ENNReal.ofReal s*G i t)
    (G:=fun i t=>C₂*U i t) hme',
      recoveryBracket_add J w T (F:=fun i t=>C₀*ENNReal.ofReal s*E i t) (G:=fun i t=>C₁*ENNReal.ofReal s*G i t) hme,
      recoveryBracket_const_mul _ _ _ hE,
      recoveryBracket_const_mul _ _ _ hG,phase_recoveryBracket_mul_finite _ _ _ _ hC₂] at hM
  have hp : ENNReal.ofReal s≠0 := ENNReal.ofReal_ne_zero_iff.mpr hs
  calc
    _ ≤ (C₀*ENNReal.ofReal s*recoveryBracket J w T E+
        C₁*ENNReal.ofReal s*recoveryBracket J w T G+C₂*recoveryBracket J w T U)/ENNReal.ofReal s :=
      ENNReal.div_le_div_right hM _
    _ = C₀*recoveryBracket J w T E+C₁*recoveryBracket J w T G+C₂*(recoveryBracket J w T U/ENNReal.ofReal s) := by
      simp only [div_eq_mul_inv,add_mul]
      rw [show C₀*ENNReal.ofReal s*recoveryBracket J w T E*(ENNReal.ofReal s)⁻¹=
        C₀*recoveryBracket J w T E*(ENNReal.ofReal s*(ENNReal.ofReal s)⁻¹) by ac_rfl,
        show C₁*ENNReal.ofReal s*recoveryBracket J w T G*(ENNReal.ofReal s)⁻¹=
        C₁*recoveryBracket J w T G*(ENNReal.ofReal s*(ENNReal.ofReal s)⁻¹) by ac_rfl,
        ENNReal.mul_inv_cancel hp ENNReal.ofReal_ne_top,mul_one,mul_one,mul_assoc]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hEb bot_le) le_rfl) le_rfl

/-- An arbitrary-radius eventual estimate suffices for the genuine
double limit: the target is independent of the auxiliary choices. -/
theorem phase_projection_tendsto_zero_of_small_upper {F : ℕ→ℝ≥0∞}
    (h : ∀ q : ℝ,0<q→∃ A : ℝ≥0∞,A<ENNReal.ofReal q ∧
      ∃ G : ℕ→ℝ≥0∞,Tendsto G atTop (𝓝 A) ∧ ∀ᶠ k in atTop,F k≤G k) :
    Tendsto F atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro a ha
    exact False.elim ((not_lt_of_ge bot_le) ha)
  · intro b hb
    obtain ⟨q,hq0,hqb⟩ := exists_between hb
    have hqtop : q≠(⊤:ℝ≥0∞) := ne_top_of_lt hqb
    have hqpos : 0<q.toReal := ENNReal.toReal_pos (ne_of_gt hq0) hqtop
    obtain ⟨A,hA,G,hG,hFG⟩ := h q.toReal hqpos
    rw [ENNReal.ofReal_toReal hqtop] at hA
    filter_upwards [hFG,hG.eventually_lt_const (hA.trans hqb)] with k hk hk'
    exact hk.trans_lt hk'

end YauGap.Recovery
