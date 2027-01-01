module

public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Angular.WeakSobolevGreen

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Limit InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def physicalJetEnergy (ρ : Amb n → ℝ) (A : Amb n → End n) (hρ : Continuous ρ) (hA : Continuous A)
    (g : Lp (Amb n) 2 (round n)) : ℝ :=
  ⟪roundContinuousFiber (fun y => ρ y • A y) (hρ.smul hA) g,g⟫_ℝ

theorem physicalJetEnergy_continuous (hρ : Continuous ρ) (hA : Continuous A) :
    Continuous (physicalJetEnergy ρ A hρ hA) :=
  (roundContinuousFiber (fun y => ρ y • A y) (hρ.smul hA)).continuous.inner continuous_id

theorem physicalJetEnergy_eq_integral (hρ : Continuous ρ) (hA : Continuous A)
    (g : Lp (Amb n) 2 (round n)) :
    physicalJetEnergy ρ A hρ hA g = ∫ y, ρ y*⟪A y (g y),g y⟫_ℝ ∂round n := by
  rw [physicalJetEnergy,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [roundContinuousFiber_ae (fun y => ρ y • A y) (hρ.smul hA) g] with y hy
  rw [hy]
  change ⟪ρ y • A y (g y),g y⟫_ℝ = _
  rw [real_inner_smul_left]

/-- The continuous volume first-jet energy is exactly the original
intrinsic graph energy on the physical round H² domain. -/
theorem physicalJetEnergy_graph_eq (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) :
    physicalJetEnergy ρ A h.1.continuous h.2.1.continuous (roundH2Gradient u) =
      ⟪weightedH2L p A h.2.1.continuous u,weightedH2Value p u⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let G := roundH2Gradient (n := n)
  let E := physicalJetEnergy ρ A h.1.continuous h.2.1.continuous
  let Z := {v : RoundDomain n | E (G v) = ⟪L v,V v⟫_ℝ}
  have hZ : IsClosed Z := isClosed_eq ((physicalJetEnergy_continuous h.1.continuous h.2.1.continuous).comp G.continuous)
    (L.continuous.inner V.continuous)
  let lift (f : SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
  have hD : DenseRange lift := smoothRoundH2_denseRange (round_support n)
  change u ∈ Z
  apply (closure_minimal ?_ hZ) (hD u)
  rintro _ ⟨f,rfl⟩
  have hf := SmoothSphereTests.smooth f
  have hG : G (lift f) =ᵐ[round n] gradS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  have hL : ⟪L (lift f), V (lift f)⟫_ℝ = mixedEnergy (weighted ρ) A f.val f.val := by
    rw [mixedEnergy_eq_integral_Lop hn h hf hf, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,weightedH2Value_smooth_ae p hf]
      with y hy hl
    change ⟪L (lift f) y,V (lift f) y⟫_ℝ = _
    rw [hy,hl]
    rfl
  change physicalJetEnergy ρ A h.1.continuous h.2.1.continuous (G (lift f)) = ⟪L (lift f),V (lift f)⟫_ℝ
  rw [hL,physicalJetEnergy_eq_integral,mixedEnergy,weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards [hG,round_support n] with y hy hyS
  rw [hy]
  change ρ y*⟪A y (gradS f.val y),gradS f.val y⟫_ℝ =
    ρ y*⟪A y (gradient f.val y),gradient f.val y⟫_ℝ
  have hStress := h.2.2.2 y hyS
  have hP := DFunLike.congr_fun (proj_comp_of_admissible hStress.2.1) (gradient f.val y)
  have hA := DFunLike.congr_fun (comp_proj_of_annihilates hStress.2.1.1) (gradient f.val y)
  change proj y (A y (gradient f.val y)) = A y (gradient f.val y) at hP
  change A y (proj y (gradient f.val y)) = A y (gradient f.val y) at hA
  rw [gradS,hA,← proj_inner_swap,hP]

end YauGap.Endpoint
