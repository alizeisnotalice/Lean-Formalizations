module

public import Gap.Endpoint.ActualExteriorEnergyIdentity
public import Gap.Angular.WeakSobolevProduct
public import Gap.Endpoint.ActualResidualJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ}

/-- The weak intrinsic divergence charge for the antisymmetric pair
of original round graph functions. The displayed derivative is the
full four-term first jet. -/
theorem actual_antisymmetric_volume_charge (u v : RoundDomain n)
    {s B C Bu Bv : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hBu : 0 ≤ Bu) (hBv : 0 ≤ Bv)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    {XU XV : Amb n → ℝ} {dXU dXV : Amb n → Amb n}
    (hXu : VolumeHOne XU dXU) (hXv : VolumeHOne XV dXV)
    (hXuB : ∀ᵐ x ∂round n, |XU x| ≤ Bu) (hXvB : ∀ᵐ x ∂round n, |XV x| ≤ Bv)
    (hXuP : ∀ᵐ x ∂round n, s*roundH2D n u x=ρ x*XU x)
    (hXvP : ∀ᵐ x ∂round n, s*roundH2D n v x=ρ x*XV x) :
    let f := roundH2Value u
    let g := roundH2Value v
    let df := roundH2Gradient u
    let dg := roundH2Gradient v
    let e x := f x*XV x-g x*XU x
    let de x := (XV x • df x+f x • dXV x)-(XU x • dg x+g x • dXU x)
    VolumeHOne e de ∧ ∀ᵐ x ∂round n, s*(f x*roundH2D n v x-g x*roundH2D n u x)=ρ x*e x := by
  let f := roundH2Value u
  let g := roundH2Value v
  let df := roundH2Gradient u
  let dg := roundH2Gradient v
  let e x := f x*XV x-g x*XU x
  let de x := (XV x • df x+f x • dXV x)-(XU x • dg x+g x • dXU x)
  have hF := volumeHOne_mul_bounded (roundDomain_volumeHOne_bounded u hu) hXv hB hBv hu hXvB
  have hG := volumeHOne_mul_bounded (roundDomain_volumeHOne_bounded v hv) hXu hC hBu hv hXuB
  refine ⟨?_,?_⟩
  · have hNeg := volumeHOne_smul (-1) hG
    have hSum := volumeHOne_add hF hNeg
    refine volumeHOne_congr_ae hSum (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change f x*XV x+(-1:ℝ)*(g x*XU x)=e x
      unfold e
      ring
    · change XV x • df x+f x • dXV x+(-1:ℝ) • (XU x • dg x+g x • dXU x)=de x
      rw [neg_one_smul]
      rfl
  · filter_upwards [hXuP,hXvP] with x hU hV
    change s*(f x*roundH2D n v x-g x*roundH2D n u x)=ρ x*e x
    calc
      _ = f x*(s*roundH2D n v x)-g x*(s*roundH2D n u x) := by ring
      _ = _ := by rw [hU,hV]; unfold e; ring

end YauGap.Endpoint
