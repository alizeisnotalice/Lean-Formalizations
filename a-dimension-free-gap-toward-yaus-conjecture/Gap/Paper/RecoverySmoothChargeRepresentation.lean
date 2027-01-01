module
public import Gap.Recovery.IntegrableRowChargeRecovery
public import Gap.Geometry.ChargeExtension

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}(L:RecoveryGradientList n ι){A:Amb n→End n}

def smoothCharge (hPair:SmoothPair L.ρ A):RecoveryGradientList n ι :=
  {L with
    b:=fun i=>(exists_smooth_charge hPair L.s (L.f_smooth i)).choose
    b_continuous:=fun i=>(exists_smooth_charge hPair L.s (L.f_smooth i)).choose_spec.1.continuous
    charge:=fun i=>(exists_smooth_charge hPair L.s (L.f_smooth i)).choose_spec.2}

theorem smoothCharge_b_smooth (hPair:SmoothPair L.ρ A)(i:ι):
    ContDiff ℝ ∞ ((L.smoothCharge hPair).b i):=
  (exists_smooth_charge hPair L.s (L.f_smooth i)).choose_spec.1

theorem smoothCharge_b_eq (hPair:SmoothPair L.ρ A)(i:ι){x:Amb n}(hx:‖x‖=Real.sqrt n):
    (L.smoothCharge hPair).b i x=L.b i x:=by
  apply mul_left_cancel₀ (hPair.2.2.2 x hx).1.ne'
  exact ((L.smoothCharge hPair).charge i x hx).trans (L.charge i x hx).symm

theorem smoothCharge_mass_eq (hPair:SmoothPair L.ρ A):(L.smoothCharge hPair).mass=L.mass:=rfl

theorem smoothCharge_displacement_eq (hPair:SmoothPair L.ρ A)(d r:ℝ):
    (L.smoothCharge hPair).displacement d r=L.displacement d r:=rfl

variable [MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]

def smoothCharge_band (hPair:SmoothPair L.ρ A){c C a D B:ℝ}
    (band:L.RowDisplacementBandData c C a D B):
    (L.smoothCharge hPair).RowDisplacementBandData c C a D B:=by
  refine ⟨band.center,band.center_measurable,band.amplitude,?_,band.heat_bands⟩
  intro j
  refine le_trans ?_ (band.bands j)
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [] with t
  apply add_le_add le_rfl
  apply le_of_eq
  apply lintegral_congr_ae
  have hS:∀ᵐx∂weighted L.ρ,‖x‖=Real.sqrt n:=hPair.2.2.1.2.1
  filter_upwards [(Measure.restrict_le_self.absolutelyContinuous).ae_le hS] with x hx
  rw [L.smoothCharge_b_eq hPair i hx]

theorem smoothCharge_cutoff (hPair:SmoothPair L.ρ A){g ψ β:ι→ℝ→Amb n→ℝ}
    {dψ dβ:ι→ℝ→Amb n→Amb n}{B:ℝ}
    (cut:L.WeakRecoveryCutoffData g ψ β dψ dβ B):
    (L.smoothCharge hPair).WeakRecoveryCutoffData g ψ β dψ dβ B:=by
  refine ⟨cut.cutoff,cut.buffer,cut.patch_one,?_,cut.area,cut.inner,cut.outer,cut.gradient⟩
  intro i t x hx hβ
  rw [L.smoothCharge_b_eq hPair i hx]
  exact cut.local_charge i t x hx hβ

theorem smoothCharge_forward (hPair:SmoothPair L.ρ A){g V:ι→ℝ→Amb n→ℝ}{D B:ℝ}
    (data:L.ForwardChargeData g V D B):
    (L.smoothCharge hPair).ForwardChargeData g V D B:=
  ⟨data.charge,data.budget,data.source,data.target⟩

theorem smoothCharge_original_eq (hPair:SmoothPair L.ρ A)(β:ι→ℝ→Amb n→ℝ)(p:DetectorSample ι):
    (L.smoothCharge hPair).detectorOriginal A β p=L.detectorOriginal A β p:=by
  unfold detectorOriginal correctedTensor
  congr 1
  apply integral_congr_ae
  filter_upwards [(Measure.restrict_le_self.absolutelyContinuous).ae_le (round_support n)] with x hx
  change hsSq (L.s • hessS (L.f p.1) x+ (L.ρ x*(L.smoothCharge hPair).b p.1 x) • complement A x)=_
  rw [L.smoothCharge_b_eq hPair p.1 hx]
end RecoveryGradientList
end YauGap.Recovery
