module

public import Gap.Endpoint.WeakGraphCurrentCost

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 550000 in
/-- The unprojected differentiated phase in (P:25) allows the actual
weak marker multiplier. Its squared cost uses the fixed spatial energy
densities, before summation and cancellation of the amplitude weights. -/
theorem weak_first_projection_dual_bound (hn : 0 < n) (pair : SmoothPair ρ A)
    {s t M N K : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hM : 0 < M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (y : RoundDomain n) (ha : ContDiff ℝ ∞ a)
    (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x=ρ x*a x)
    {m : Amb n → ℝ} {dm : Amb n → Amb n} (hm : VolumeHOne m dm)
    (hmB : ∀ᵐ x ∂round n, |m x| ≤ N)
    (E : Set (Amb n)) (hE : MeasurableSet E)
    (hSupp : ∀ᵐ x ∂round n, x ∉ E → m x=0 ∧ dm x=0)
    (hMul : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (∫ x,‖dm x‖^2*‖Y x‖^2 ∂round n) ≤ K*roundFieldCost n t Y) :
    let X x := (M⁻¹*(ρ x*m x)) • A x (gradS a x)
    let Z := roundGraphCorrectedTensor A pair.2.1.continuous s y
    let G := roundH2Gradient y
    (roundTangentDualNorm n t X)^2 ≤ (M⁻¹)^2*
      (4*(K+N^2)*(∫ x in E,‖Z x‖^2 ∂round n)+
        2*s^2*N^2*t*(∫ x in E,‖G x‖^2 ∂round n)) := by
  let X x := (M⁻¹*(ρ x*m x)) • A x (gradS a x)
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s y
  let G := roundH2Gradient y
  let Z₀ := ∫ x in E,‖Z x‖^2 ∂round n
  let G₀ := ∫ x in E,‖G x‖^2 ∂round n
  let C₀ := Real.sqrt (2*(K+N^2))*Real.sqrt Z₀
  let C₁ := s*N*Real.sqrt t*Real.sqrt G₀
  have ha' : VolumeHOne a (gradS a) := by
    refine ⟨memLp_roundSupport (round_support n) ha.continuous,
      memLp_roundSupport (round_support n) (contDiff_gradS ha).continuous,
      fun _ => a,fun _ => ha,?_,?_⟩ <;> simp
  have hS : roundTangentDualNorm n t X ≤ M⁻¹*(C₀+C₁) := by
    apply Real.sSup_le
    · rintro b ⟨Y,hY,hTan,hCost,rfl⟩
      have hF := weak_graph_current_multiplier_local_cost hn pair hs ht hN hK y ha' hCharge hm
        hmB E hE hSupp hY hTan (hMul Y hY hTan)
      have he :
          (∫ x,⟪X x,Y x⟫_ℝ ∂round n) =
            M⁻¹*(∫ x,m x*⟪ρ x • A x (gradS a x),Y x⟫_ℝ ∂round n) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        unfold X
        simp only [real_inner_smul_left]
        ring
      rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hM.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
      exact hF.trans (mul_le_of_le_one_right (by
        change 0 ≤ C₀+C₁
        unfold C₀ C₁
        positivity) (by simpa using Real.sqrt_le_sqrt hCost))
    · unfold C₀ C₁
      positivity
  have hN₀ := roundTangentDualNorm_nonneg n t X
  have hSq := pow_le_pow_left₀ hN₀ hS 2
  change (roundTangentDualNorm n t X)^2 ≤ (M⁻¹)^2*
    (4*(K+N^2)*Z₀+2*s^2*N^2*t*G₀)
  refine hSq.trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    (C₀+C₁)^2 ≤ 2*C₀^2+2*C₁^2 := by nlinarith [sq_nonneg (C₀-C₁)]
    _ = _ := by
      unfold C₀ C₁
      rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(K+N^2)),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ Z₀),
        Real.sq_sqrt ht.le,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _ : 0 ≤ G₀)]
      ring

end YauGap.Endpoint
