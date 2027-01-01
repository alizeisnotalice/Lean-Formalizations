module

public import Gap.Recovery.WeakPrimitiveTimeShift
public import Gap.Recovery.ChargeShortTimeIdentity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving TensorProduct
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ}

/-- The exact short-time bivector decomposition extends to the actual
weak potential. The last term is the closed graph increment over the
full-time annulus, with its true positive-time derivative. -/
theorem actual_short_time_bivector_identity_weak (hn : 0 < n) (f : RoundL2 n)
    {t q s : ℝ} (ht : 0 < t) (hq : 0 < q) (u : Amb n → ℝ) :
    let U := roundPrimitiveGraphMap hn ht.le f
    let Q := roundPrimitiveGraphMap hn hq.le f
    let W := roundPrimitiveGraphMap hn (add_nonneg ht.le hq.le) f
    let v := fun x => Real.sqrt t • sphereBivector n x (gradS u x)
    let z := fun x => (Real.sqrt t/s) • sphereBivector n x (roundH2Gradient U x)
    let a := fun x => (Real.sqrt t/s) • sphereBivector n x (roundH2Gradient W x-roundH2Gradient U x)
    ∀ᵐ x ∂round n, v x-(Real.sqrt t/s) • sphereBivector n x (roundH2Gradient Q x) =
      v x-z x+fixedBivectorHeat n q z x-a x := by
  intro U Q W v z a
  let F := heatApply (kernel n) q (roundH2Value U)
  let c := Real.sqrt t/s
  have hF : ContDiff ℝ ∞ F :=
    round_heatApply_smooth_integrable hn hq ((Lp.memLp (roundH2Value U)).integrable (by norm_num))
  have hEq := roundPrimitiveGraphMap_graph_time_shift hn ht hq f
  change W-Q = smoothRoundH2 (round n) (round_support n) F hF at hEq
  let G := roundH2Gradient (n := n)
  have hGW : G (W-Q) =ᵐ[round n] gradS F := by
    rw [hEq]
    exact (memLp_roundSupport (round_support n) (contDiff_gradS hF).continuous).coeFn_toLp
  rw [map_sub] at hGW
  have hC (x : Amb n) : c • fixedBivectorHeat n q (fun y => sphereBivector n y (G U y)) x =
      fixedBivectorHeat n q z x := by
    unfold fixedBivectorHeat
    change c • (∫ y,kernel n q x y • sphereBivector n y (G U y) ∂round n) =
      ∫ y,kernel n q x y • (c • sphereBivector n y (G U y)) ∂round n
    simp_rw [smul_comm (kernel n q x _) c]
    exact (integral_smul _ _).symm
  filter_upwards [hGW,Lp.coeFn_sub (G W) (G Q)] with x hx hSub
  have hx' : G W x-G Q x = gradS F x := by
    rw [hSub,Pi.sub_apply] at hx
    exact hx
  have hSplit : G Q x = G U x-gradS F x+(G W x-G U x) := by rw [← hx']; abel
  have hHeat := round_heat_fixedBivector_gradient_weak hn (roundDomain_volumeHOne U) hq x
  let B := sphereBivectorCLM n x
  change B (gradS F x) = _ at hHeat
  change v x-c • B (G Q x) =
    v x-c • B (G U x)+fixedBivectorHeat n q z x-c • B (G W x-G U x)
  rw [hSplit,map_add,map_sub,smul_add,smul_sub,hHeat,hC]
  abel

end YauGap.Recovery
