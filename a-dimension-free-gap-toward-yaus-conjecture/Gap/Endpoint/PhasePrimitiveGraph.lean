module

public import Gap.Endpoint.RoundHeatPrimitiveGraph
public import Gap.Endpoint.RealHeatPairing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry Moving Selection Recovery
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The exact volume L² representative of a continuous source with respect
to weighted area, as a source for the round heat equation. -/
def weightedRoundLoad (hρ : Continuous ρ) {g : Amb n → ℝ} (hg : Continuous g) : RoundL2 n :=
  (memLp_roundSupport (round_support n) (hρ.mul hg)).toLp (ρ * g)

theorem weightedRoundLoad_heat_ae (hn : 0 < n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) {g : Amb n → ℝ} (hg : Continuous g) :
    roundHeatL2At hn t (weightedRoundLoad h.1.continuous hg) =ᵐ[round n]
      fun x => ∫ y, Heat.kernel n t x y * g y ∂weighted ρ := by
  let L := weightedRoundLoad h.1.continuous hg
  have hL : L =ᵐ[round n] ρ * g := MemLp.coeFn_toLp _
  have hP : roundHeatL2At hn t L = roundHeatL2 (Heat.actual_heat_kernel hn) ht L := by
    simp [roundHeatL2At, roundHeatOperator, ht]
  rw [hP]
  apply (roundHeatL2_ae (Heat.actual_heat_kernel hn) ht L).trans
  apply Eventually.of_forall
  intro x
  change heatApply (Heat.kernel n) t L x = ∫ y, Heat.kernel n t x y * g y ∂weighted ρ
  rw [heatApply_congr_ae_of_ne_zero (Heat.kernel n) ht.ne' hL, heatApply, ite_eq_right ht.ne',
    weighted_integral_eq_mul h]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp only [Pi.mul_apply]; ring

/-- The actual graph representative of (L_h=J_{ht}(ho g)/s) and
its displaced-source equation, for either real component of the phase. -/
theorem exists_round_phase_primitive (hn : 0 < n) (h : SmoothPair ρ A)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {g : Amb n → ℝ} (hg : Continuous g) :
    ∃ L : RoundDomain n,
      roundH2Value L = s⁻¹ • roundHeatL2Primitive hn ht.le
        (weightedRoundLoad h.1.continuous hg) ∧
      (fun x => s * roundH2D n L x) =ᵐ[round n]
        fun x => ρ x * g x - ∫ y, Heat.kernel n t x y * g y ∂weighted ρ := by
  let M := weightedRoundLoad h.1.continuous hg
  obtain ⟨L, hV, hD⟩ := exists_roundHeatL2Primitive_graph hn ht.le M
  refine ⟨s⁻¹ • L, ?_, ?_⟩
  · rw [map_smul,hV]
  have hDiv : s • roundH2D n (s⁻¹ • L) = M - roundHeatL2At hn t M := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hD]
  have hM : M =ᵐ[round n] ρ * g := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_smul s (roundH2D n (s⁻¹ • L)),
    Lp.coeFn_sub M (roundHeatL2At hn t M), hM, weightedRoundLoad_heat_ae hn h ht hg]
    with x hsmul hsub hLoad hHeat
  change (s • roundH2D n (s⁻¹ • L)) x = s * roundH2D n (s⁻¹ • L) x at hsmul
  change roundHeatL2At hn t M x = ∫ y, Heat.kernel n t x y * g y ∂weighted ρ at hHeat
  rw [← hsmul, hDiv, hsub, Pi.sub_apply, hLoad, hHeat]
  rfl

/-- Pair the true graph solution against an ambient smooth test, without
assuming a smooth representative of the second-order solution. -/
theorem round_phase_primitive_graph_pairing (hn : 0 < n)
    {s : ℝ} {L : RoundDomain n} {F G : Amb n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hEquation : (fun x => s * roundH2D n L x) =ᵐ[round n] G) :
    let v := smoothRoundH2 (round n) (round_support n) F hF
    s * ⟪roundH2Gradient v, roundH2Gradient L⟫_ℝ =
      ∫ x, F x * G x ∂round n := by
  let v := smoothRoundH2 (round n) (round_support n) F hF
  change s * ⟪roundH2Gradient v, roundH2Gradient L⟫_ℝ = _
  rw [← round_graph_green hn v L, L2.inner_def, ← integral_const_mul]
  have hv : roundH2Value v =ᵐ[round n] F :=
    (memLp_roundSupport (round_support n) hF.continuous).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [hv,hEquation] with x hx he
  change s * (roundH2D n L x * roundH2Value v x) = F x * G x
  rw [hx, ← he]
  ring

end YauGap.Endpoint
