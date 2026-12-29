module
public import R532.ActualAnnularMixedTerminalBounded

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def MixedTerminalMassBound (C:ℕ→ℝ)(c W p:ℝ)(χ:ℝ→ℂ)(J:ℝ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→
    ∀(G:AnnularGraph E),G.W≤W→∀φ:ℝ→ℝ,ActualCFJLZPhaseClass C c φ→Measurable φ→
      G.phaseCompatible φ→G.R≤64→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
        (∫u in E,‖physicalForward φ G χ f u‖)≤
          J*(volume.real E)^((1+1/p)/2)*G.R^(1/2-1/p)*physicalPNorm p f

theorem mixed_terminal_mass (C:ℕ→ℝ)(c W Q D B H p:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hp:2≤p)(hp3:p≤3)(χ:CubicCutoff D B H):
    ∃J≥0,MixedTerminalMassBound C c W p χ.χ J:=by
  obtain ⟨J,hJ,hBound⟩:=mixed_terminal_bounded_output C c W Q D B H p hC hc hW hQ hQL hD hp hp3 χ
  refine ⟨J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp hRmax f hf
  let P:=annularPhaseOfClass C c φ hc hφ
  let S:=fun n:ℕ=>E∩{u:ℝ | |G.X u|≤(n:ℝ)}
  have hSub:∀n,S n⊆E:=fun _=>inter_subset_left
  have hAbs:Measurable (fun u=>|G.X u|):=by simpa [Real.norm_eq_abs] using G.hX.norm
  have hSm:∀n,MeasurableSet (S n):=fun n=>hE.inter (hAbs measurableSet_Iic)
  have hMono:Monotone S:=by
    intro n k h u hu
    have H:|G.X u|≤(n:ℝ):=hu.2
    exact ⟨hu.1,H.trans (by exact_mod_cast h)⟩
  have hCover:(⋃n,S n)=E:=by
    ext u
    constructor
    · intro hu
      obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      exact hn.1
    · intro hu
      obtain ⟨n,hn⟩:=exists_nat_gt |G.X u|
      exact mem_iUnion.mpr ⟨n,hu,hn.le⟩
  have hI:=cubicForward_norm_integrable hVol P G D B H hD χ hφM f
  have hIL:IntegrableOn (fun u=>‖physicalForward φ G χ.χ f u‖) (⋃n,S n):=by rw[hCover];exact hI
  have HT:=tendsto_setIntegral_of_monotone hSm hMono hIL
  rw[hCover] at HT
  apply le_of_tendsto HT
  filter_upwards [] with n
  let G':=G.restrictGraph (hSub n)
  have H1:=hBound (S n) (hSm n) (ne_top_of_le_ne_top hVol (measure_mono (hSub n))) G' hGW φ hφ hφM hComp hRmax f hf n (fun u hu=>hu.2)
  change (∫u in S n,‖physicalForward φ G χ.χ f u‖)≤_ at H1
  refine H1.trans ?_
  change J*(volume.real (S n))^((1+1/p)/2)*G.R^(1/2-1/p)*physicalPNorm p f≤_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (hSub n) hVol) (by positivity)) hJ) (Real.rpow_nonneg (by linarith[G.hR]) _)) (physicalPNorm_nonneg p f)


end
end R532
