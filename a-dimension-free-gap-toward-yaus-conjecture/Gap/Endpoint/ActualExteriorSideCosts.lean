module

public import Gap.Endpoint.WeakExteriorTermwise
public import Gap.Endpoint.SkewIntrinsicProducts
public import Gap.Endpoint.ActualSkewCharge

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 900000 in
/-- The original weak P22 inequality before summing. All costs on a
fixed response contain either the squared value or the squared
scaled positive Laplacian of its opposite response. -/
theorem actual_exterior_side_costs (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u v : RoundDomain n) {s B C Bu Bv : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBu : 0 ≤ Bu) (hBv : 0 ≤ Bv)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    {XU XV : Amb n → ℝ} {dXU dXV : Amb n → Amb n}
    (hXu : VolumeHOne XU dXU) (hXv : VolumeHOne XV dXV)
    (hXuB : ∀ᵐ x ∂round n, |XU x| ≤ Bu) (hXvB : ∀ᵐ x ∂round n, |XV x| ≤ Bv)
    (hXuP : ∀ᵐ x ∂round n, s*roundH2D n u x=ρ x*XU x)
    (hXvP : ∀ᵐ x ∂round n, s*roundH2D n v x=ρ x*XV x) :
    let zu := roundGraphCorrectedTensor A pair.2.1.continuous s u
    let zv := roundGraphCorrectedTensor A pair.2.1.continuous s v
    let nu := roundGraphNormalDefect A pair.2.1.continuous s u
    let nv := roundGraphNormalDefect A pair.2.1.continuous s v
    let f := roundH2Value u
    let g := roundH2Value v
    let df := roundH2Gradient u
    let dg := roundH2Gradient v
    s*(∫ x,‖wedgeComponents (df x) (dg x)‖^2 ∂round n) ≤
      (2/s)*((∫ x,(f x)^2*‖zv x‖^2+(g x)^2*‖zu x‖^2 ∂round n)+
        ∫ x,(f x)^2*‖nv x‖^2+(g x)^2*‖nu x‖^2 ∂round n)+
      2*s*(∫ x,(f x)^2*‖dg x‖^2+(g x)^2*‖df x‖^2 ∂round n)+
      4*(∫ x,(XV x)^2*weakStressEnergyDensity A df x+(f x)^2*weakStressEnergyDensity A dXV x+
        ((XU x)^2*weakStressEnergyDensity A dg x+(g x)^2*weakStressEnergyDensity A dXU x) ∂weighted ρ)+
      2*(∫ x,(f x)^2*weakStressEnergyDensity A dg x+(g x)^2*weakStressEnergyDensity A df x ∂weighted ρ) := by
  let μ := round n
  let τ := weighted ρ
  let f := roundH2Value u
  let g := roundH2Value v
  let df := roundH2Gradient u
  let dg := roundH2Gradient v
  let e x := f x*XV x-g x*XU x
  let de x := (XV x • df x+f x • dXV x)-(XU x • dg x+g x • dXU x)
  obtain ⟨he,hCharge⟩ := actual_antisymmetric_volume_charge u v hB hC hBu hBv hu hv
    hXu hXv hXuB hXvB hXuP hXvP
  have hBase := weak_exterior_termwise_cost hn p pair u v hs hB hC hu hv he hCharge
  have hf : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable _
  have hg : AEStronglyMeasurable g μ := Lp.aestronglyMeasurable _
  have hW {d : Amb n → Amb n} (hd : MemLp d 2 μ) : MemLp d 2 τ :=
    hd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hAlpha := skew_intrinsic_vector_cost pair
    (hW (memLp_round_bdd_smul hf (Lp.memLp dg) hu))
    (hW (memLp_round_bdd_smul hg (Lp.memLp df) hv))
  have hChargeCost := skew_intrinsic_charge_cost pair
    (hW (memLp_round_bdd_smul hf hXv.2.1 hu))
    (hW (memLp_round_bdd_smul hXv.1.aestronglyMeasurable (Lp.memLp df) hXvB))
    (hW (memLp_round_bdd_smul hg hXu.2.1 hv))
    (hW (memLp_round_bdd_smul hXu.1.aestronglyMeasurable (Lp.memLp dg) hXuB))
  exact hBase.trans (add_le_add (add_le_add le_rfl hChargeCost) hAlpha)

end YauGap.Endpoint
