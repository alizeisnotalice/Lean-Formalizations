module

public import Gap.Recovery.ActualRecoveryChargeBudget
public import Gap.Recovery.ActualRecoveryForwardHeat
public import Gap.Recovery.ActualRecoveryList

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Endpoint Heat
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

/-- If the original larger cutoff has bounded scaled response and a
strictly positive physical weight level, its real local charge obeys
the literal M:26 quotient estimate on that same support. -/
theorem localRecovery_charge_quotient {η V : ι → ℝ → Amb n → ℝ}
    (hη : ∀ i,Measurable (Function.uncurry (η i))) (hV : ∀ i,Measurable (Function.uncurry (V i)))
    (i : ι) (t : ℝ) {w₀ B M : ℝ} (hw : 0 < w₀) (hB : 0 ≤ B)
    (hVb : ∀ᵐ x ∂weighted L.ρ, V i t x ∈ Icc (0:ℝ) M)
    (hCut : ∀ᵐ x ∂weighted L.ρ, η i t x ∈ Icc (0:ℝ) 1 ∧
      (0<η i t x → w₀≤V i t x ∧ |L.b i x|≤B))
    [IsProbabilityMeasure (weighted L.ρ)] :
    let g := L.localRecoveryCharge η i t
    Integrable (V i t) (weighted L.ρ) ∧ (0 ≤ᵐ[weighted L.ρ] V i t) ∧
      (∀ᵐ y ∂weighted L.ρ, V i t y=0 → g y=0) ∧
      Integrable (fun x => g x^2/V i t x) (weighted L.ρ) ∧
      (∀ᵐ x ∂weighted L.ρ, g x^2/V i t x ≤ (B^2/w₀)*(if 0<η i t x then 1 else 0)) := by
  intro g
  have hVm : Measurable (V i t) := (hV i).comp (measurable_const.prodMk measurable_id)
  have hGm : Measurable g := (L.localRecoveryCharge_measurable hη i).comp (measurable_const.prodMk measurable_id)
  have hVI : Integrable (V i t) (weighted L.ρ) :=
    Integrable.of_bound hVm.aestronglyMeasurable M (hVb.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hBound : ∀ᵐ x ∂weighted L.ρ, g x^2/V i t x ≤ (B^2/w₀)*(if 0<η i t x then 1 else 0) := by
    filter_upwards [hCut,hVb] with x hx hVx
    by_cases hPos : 0<η i t x
    · obtain ⟨hW,hQ⟩ := hx.2 hPos
      have hG : |g x| ≤ B := by
        change |η i t x*L.b i x|≤B
        rw [abs_mul,abs_of_nonneg hPos.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) hx.1.2).trans hQ
      have hG₂ := pow_le_pow_left₀ (abs_nonneg _) hG 2
      rw [sq_abs] at hG₂
      simp only [if_pos hPos,mul_one]
      exact (div_le_div_of_nonneg_right hG₂ (hw.le.trans hW)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hw hW)
    · have hz : η i t x=0 := le_antisymm (le_of_not_gt hPos) hx.1.1
      change (η i t x*L.b i x)^2/V i t x ≤ _
      simp [hz]
  refine ⟨hVI,hVb.mono fun _ h => h.1,?_,?_,hBound⟩
  · filter_upwards [hCut] with x hx hVzero
    have hz : η i t x=0 := by
      by_contra! hnz
      have hp : 0<η i t x := lt_of_le_of_ne hx.1.1 (Ne.symm hnz)
      have hh := (hx.2 hp).1
      rw [hVzero] at hh
      exact (not_lt_of_ge hh) hw
    change η i t x*L.b i x=0
    rw [hz,zero_mul]
  · apply Integrable.of_bound ((hGm.pow_const (2:ℕ)).div hVm).aestronglyMeasurable (B^2/w₀)
    filter_upwards [hBound,hVb] with x hx hVx
    change ‖g x^2/V i t x‖ ≤ B^2/w₀
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hVx.1)]
    exact hx.trans (mul_le_of_le_one_right (by positivity) (by split <;> norm_num))

/-- The combined signed-error bracket is no larger than twice the
literal nonnegative cutoff approximation error. -/
theorem localRecovery_error_bracket {η : ι → ℝ → Amb n → ℝ}
    (hη : ∀ i,Measurable (Function.uncurry (η i)))
    (hBounds : ∀ i t x, ‖x‖=Real.sqrt n → η i t x ∈ Icc (0:ℝ) 1 ∧ L.a i (t,x) ∈ Icc (0:ℝ) 1)
    (hPositive : ∀ i t x, ‖x‖=Real.sqrt n → 0<η i t x → 0≤L.f i x)
    (hAct : ∀ i t x, ‖x‖=Real.sqrt n → 0<L.a i (t,x) → η i t x=1 ∧ 0≤L.f i x)
    [IsProbabilityMeasure (weighted L.ρ)] :
    recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal ((L.localRecoveryError η i t).real univ+
        ∫ y,max (-L.localRecoveryCharge η i t y) 0 ∂weighted L.ρ)) ≤
      2*recoveryBracket L.indices L.weight L.T (fun i t => (L.localRecoveryError η i t) univ) := by
  classical
  have hMeas (i : ι) (_hi : i∈L.indices) : Measurable (fun t => (L.localRecoveryError η i t) univ) :=
    L.localRecoveryError_mass_measurable hη i
  rw [← recoveryBracket_const_mul L.indices L.weight L.T hMeas 2]
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [] with t
  have hh := (L.localRecoveryCharge_domination hη i t (c:=0) le_rfl (hBounds i t) (hPositive i t) (hAct i t)).2
  let F x := max (-L.localRecoveryCharge η i t x) 0
  have hF : 0 ≤ᵐ[weighted L.ρ] F := ae_of_all _ fun _ => le_max_right _ _
  have hI : ENNReal.ofReal (∫ y,F y ∂weighted L.ρ) ≤ L.localRecoveryError η i t univ := by
    by_cases hi : Integrable F (weighted L.ρ)
    · rw [ofReal_integral_eq_lintegral_ofReal hi hF]
      exact hh
    · rw [integral_undef hi,ENNReal.ofReal_zero]; exact bot_le
  change ENNReal.ofReal ((L.localRecoveryError η i t univ).toReal + ∫ y,F y ∂weighted L.ρ) ≤ _
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg_of_ae hF)]
  change ENNReal.ofReal ((L.localRecoveryError η i t univ).toReal)+
    ENNReal.ofReal (∫ y,F y ∂weighted L.ρ) ≤ _
  exact (add_le_add ENNReal.ofReal_toReal_le hI).trans_eq (two_mul _).symm

end RecoveryGradientList
end YauGap.Recovery
