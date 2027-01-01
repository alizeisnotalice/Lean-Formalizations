module
public import R604.HelperAugmentedPsiAllRadii
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal Topology FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmentedPsi_radius_nonneg_le {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(u:α→Fin q→Ambient (n+1))(f:AmbientL2 (n+1))
    {z:α}(hz:z∈E)(r:Fin s→ℝ)(hr:∀i,0≤r i):
    ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) r) f x‖≤
      augmentedPsiMaxRat Ψ E v u f x:=by
  obtain ⟨R,hR,hC⟩:=actual_augmentedPsi_all_real_radii Ψ E v u f
  filter_upwards [hC,hR z r] with x hx hRep
  rw [hRep,←hx.2]
  let rj:=fun j:ℕ=>fun i:Fin s=>r i+((j:ℝ)+1)⁻¹
  have hlim:Tendsto rj atTop (𝓝 r):=by
    apply tendsto_pi_nhds.mpr
    intro i
    have hInf:Tendsto (fun j:ℕ=>(j:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hInv:Tendsto (fun j:ℕ=>((j:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hInf
    simpa [rj] using tendsto_const_nhds.add hInv
  have hL:Tendsto (fun j=>ENNReal.ofReal ‖R z (rj j) x‖) atTop (𝓝 (ENNReal.ofReal ‖R z r x‖)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.1 z hz).continuousAt.tendsto.comp hlim).norm
  apply le_of_tendsto hL
  filter_upwards [] with j
  refine le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le (rj j) (le_iSup_of_le ?_ le_rfl)))
  intro i
  exact add_pos_of_nonneg_of_pos (hr i) (by positivity)

end
end R604
