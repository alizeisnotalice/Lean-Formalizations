module
public import Gap.Endpoint.OverlapTimePairing
public import Gap.Endpoint.DyadicProductPairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set InnerProductSpace Geometry Endpoint
open scoped ENNReal Topology InnerProductSpace

/-- Absolute integrability and direct signed pairing with the actual
time-integrated gradient field. No replacement by an independently
selected slice representative. -/
theorem overlap_integrated_gradient_pair {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) (ν : Measure T) [SFinite μ] [SFinite ν]
    {F : X×T→V} (hF : MemLp F 2 (μ.prod ν))
    (S : Set (X×T)) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ,ν {t|(x,t)∈S}≤ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂μ.prod ν,z∉S→F z=0)
    {g : X→V} (hg : MemLp g 2 μ) :
    Integrable (fun z=>⟪g z.1,F z⟫_ℝ) (μ.prod ν) ∧
      (∫ x,⟪g x,∫ t,F (x,t) ∂ν⟫_ℝ ∂μ)=(∫ z,⟪g z.1,F z⟫_ℝ ∂μ.prod ν) := by
  have he := (Measure.quasiMeasurePreserving_fst (ν:=ν)).ae hg.coeFn_toLp
  have hI : Integrable (fun z=>⟪g z.1,F z⟫_ℝ) (μ.prod ν) := by
    refine (overlap_product_inner_integrable μ ν hF S hS hO hSupp (hg.toLp _)).congr ?_
    filter_upwards [he] with z hz
    exact congrArg (fun v : V=>⟪v,F z⟫_ℝ) hz
  have hFi := overlap_integral_ae_integrable μ ν hF S hS hO hSupp
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [hFi] with x hx
  exact (integral_inner hx (g x)).symm

end YauGap.Recovery
