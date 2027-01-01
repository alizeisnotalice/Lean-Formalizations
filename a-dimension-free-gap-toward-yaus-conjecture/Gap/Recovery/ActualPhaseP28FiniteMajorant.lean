module
public import Gap.Recovery.ActualPhaseP28AngleMajorantTail
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Selection Heat
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 2000000

theorem recoveryBracket_ae_finite {ι:Type*}(indices:Finset ι)(w:ι→ℝ≥0∞)(T:ℝ)(G:ι→ℝ→ℝ≥0∞)
    (hG:∀i∈indices,Measurable (G i))(hw:∀i∈indices,w i≠0)
    (hB:recoveryBracket indices w T G<⊤)(i:ι)(hi:i∈indices):
    ∀ᵐt∂logTime T,G i t<⊤:=by
  classical
  have hOne:w i*(∫⁻t,G i t∂logTime T)≤recoveryBracket indices w T G:=
    by unfold recoveryBracket; exact Finset.single_le_sum (f:=fun i=>w i*(∫⁻t,G i t∂logTime T)) (fun _ _=>bot_le) hi
  have hFin:w i*(∫⁻t,G i t∂logTime T)<⊤:=hOne.trans_lt hB
  have hI:(∫⁻t,G i t∂logTime T)≠⊤:=by
    intro h
    rw [h,ENNReal.mul_top (hw i hi)] at hFin
    exact (lt_irrefl _ hFin)
  exact ae_lt_top (hG i hi) hI
end YauGap.Recovery
