module

public import Gap.Endpoint.SkewGraphApproximation
public import Gap.Endpoint.AntisymmetricCovariantJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

/-- The L² summands of the antisymmetric product of two round H² gradients,
constructed from the same physical graph jets. -/
structure AntisymmetricRoundJet (n : ℕ) where
  value : Lp (Amb n) 2 (round n)
  hessian : Lp (TensorCoordinates n) 2 (round n)
  divergence : Lp ℝ 2 (round n)
  wedge : Lp (TensorCoordinates n) 2 (round n)

/-- Hilbert-coordinate Hessian on the physical graph. -/
def roundHessCoordinateLp (n : ℕ) :
    RoundDomain n →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  (roundContinuousFiber (fun _ => tensorCoordinatesCLM n) continuous_const).comp roundH2Hess

theorem roundHessCoordinateLp_ae (u : RoundDomain n) :
    roundHessCoordinateLp n u =ᵐ[round n] fun x => Geometry.tensorCoordinates (roundH2Hess u x) :=
  roundContinuousFiber_ae _ continuous_const (roundH2Hess u)

/-- The divergence coordinate is the positive sign convention, minus
the divergence of the antisymmetric field. The wedge is counted in both
slots and is the skew piece of the full covariant derivative. -/
def antisymmetricRoundJet (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n)) : AntisymmetricRoundJet n where
  value := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundH2Gradient v)-
    boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundH2Gradient u)
  hessian := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundHessCoordinateLp n v)-
    boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundHessCoordinateLp n u)
  divergence := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundH2D n v)-
    boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundH2D n u)
  wedge := fourthProduct wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
    (hdu.toLp (roundH2Gradient u)) (hdv.toLp (roundH2Gradient v))

theorem antisymmetricRoundJet_value_ae (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n)) :
    (antisymmetricRoundJet u v hu hv hdu hdv).value =ᵐ[round n] fun x =>
      roundH2Value u x • roundH2Gradient v x-roundH2Value v x • roundH2Gradient u x := by
  let A := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundH2Gradient v)
  let B := boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundH2Gradient u)
  filter_upwards [Lp.coeFn_sub A B,boundedRoundProduct_ae _ _ hu (roundH2Gradient v),
    boundedRoundProduct_ae _ _ hv (roundH2Gradient u)] with x hx hy hz
  change (A-B) x=_
  rw [hx,Pi.sub_apply,hy,hz]

theorem antisymmetricRoundJet_hessian_ae (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n)) :
    (antisymmetricRoundJet u v hu hv hdu hdv).hessian =ᵐ[round n] fun x =>
      Geometry.tensorCoordinates (roundH2Value u x • roundH2Hess v x-
        roundH2Value v x • roundH2Hess u x) := by
  let A := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundHessCoordinateLp n v)
  let B := boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundHessCoordinateLp n u)
  filter_upwards [Lp.coeFn_sub A B,boundedRoundProduct_ae _ _ hu (roundHessCoordinateLp n v),
    boundedRoundProduct_ae _ _ hv (roundHessCoordinateLp n u),
    roundHessCoordinateLp_ae u,roundHessCoordinateLp_ae v] with x hx hy hz hv₁ hv₂
  change (A-B) x=_
  rw [hx,Pi.sub_apply,hy,hz,hv₁,hv₂,map_sub,map_smul,map_smul]

theorem antisymmetricRoundJet_divergence_ae (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n)) :
    (antisymmetricRoundJet u v hu hv hdu hdv).divergence =ᵐ[round n] fun x =>
      roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x := by
  let A := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (roundH2D n v)
  let B := boundedRoundProduct (roundH2Value v) (Lp.aestronglyMeasurable _) hv (roundH2D n u)
  filter_upwards [Lp.coeFn_sub A B,boundedRoundProduct_ae _ _ hu (roundH2D n v),
    boundedRoundProduct_ae _ _ hv (roundH2D n u)] with x hx hy hz
  change (A-B) x=_
  rw [hx,Pi.sub_apply,hy,hz]
  rfl

theorem antisymmetricRoundJet_wedge_ae (u v : RoundDomain n) {B C : ℝ}
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hdu : MemLp (roundH2Gradient u) 4 (round n))
    (hdv : MemLp (roundH2Gradient v) 4 (round n)) :
    (antisymmetricRoundJet u v hu hv hdu hdv).wedge =ᵐ[round n] fun x =>
      wedgeComponents (roundH2Gradient u x) (roundH2Gradient v x) := by
  filter_upwards [fourthProduct_ae wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
    (hdu.toLp (roundH2Gradient u)) (hdv.toLp (roundH2Gradient v)),
    hdu.coeFn_toLp,hdv.coeFn_toLp] with x hx hy hz
  change (fourthProduct wedgeComponents 2 continuous_wedgeComponents wedgeComponents_norm_le
    (hdu.toLp (roundH2Gradient u)) (hdv.toLp (roundH2Gradient v))) x = _
  rw [hx,hy,hz]

end YauGap.Endpoint
