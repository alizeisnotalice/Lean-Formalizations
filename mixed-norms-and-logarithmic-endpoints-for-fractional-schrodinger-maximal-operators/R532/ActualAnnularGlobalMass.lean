module
public import R532.ActualAnnularGlobalBounded

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def CubicGlobalMassBound (C:ℕ→ℝ)(c W ε:ℝ)(χ:ℝ→ℂ)(J:ℝ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→
    ∀(G:AnnularGraph E),G.W≤W→∀φ:ℝ→ℝ,ActualCFJLZPhaseClass C c φ→Measurable φ→
      G.phaseCompatible φ→∀f:LineL2,MemLp (f:ℝ→ℂ) 3→
        (∫u in E,‖physicalForward φ G χ f u‖)≤
          J*(volume.real E)^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)

theorem cubic_global_mass_of_local (C:ℕ→ℝ)(c W Q D B H ε A:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hε:0<ε)(hε1:ε<1/20)(hA:0≤A)
    (hLocal:∀M:ℝ,CubicLocalBound C c W Q D B H ε A M)(χ:CubicCutoff D B H):
    ∃J≥0,CubicGlobalMassBound C c W ε χ.χ J:=by
  obtain ⟨J,hJ,hBound⟩:=cubic_global_bounded_output C c W Q D B H ε A hC hc hW hQ hQL hD hε hε1 hA hLocal χ
  refine ⟨J,hJ,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf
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
  have H1:=hBound (S n) (hSm n) (ne_top_of_le_ne_top hVol (measure_mono (hSub n))) G' hGW φ hφ hφM hComp f hf n (fun u hu=>hu.2)
  change (∫u in S n,‖physicalForward φ G χ.χ f u‖)≤_ at H1
  refine H1.trans ?_
  change J*(volume.real (S n))^(2/3+ε)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)≤_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (hSub n) hVol) (by linarith)) hJ) (Real.rpow_nonneg (by linarith[G.hR]) _)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _)

theorem cubic_global_sup (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃J≥0,∀(E:Set ℝ)(G:AnnularGraph E)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (hc:0<c)(f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3),∀u∈E,
      ‖physicalForward φ G χ f u‖≤J*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
  obtain ⟨D,B,H,hD,hB,hH,_,hQ⟩:=cubic_cutoff_bounds χ hχ hBand
  obtain ⟨χ₁,hχ₁⟩:=hQ D le_rfl B le_rfl H le_rfl
  obtain ⟨M,hM,hFar⟩:=cubic_general_far_integral C c hC χ hχ (by rw[←hχ₁];exact cubic_cutoff_compact χ₁) hBand
  let Q:=cubicRetainFactor C
  have hQ:0<Q:=by unfold Q cubicRetainFactor;have H:=le_max_left (1:ℝ) (C 1);linarith
  let J:=D*(2*Q)^(1/6:ℝ)+M
  have hJ:0≤J:=by unfold J;positivity
  refine ⟨J,hJ,?_⟩
  intro E G φ hφ hφM hc f hf u hu
  let f₀:=cubicGlobalRetain f (G.X u) (Q*G.R)
  let P:=annularPhaseOfClass C c φ hc hφ
  have hR:0<G.R:=by linarith[G.hR]
  have hB0:=physicalForward_sup P G χ₁.χ f₀ χ₁.band χ₁.smooth.continuous.measurable hφM D hD.le χ₁.normBound u
  rw[hχ₁] at hB0
  have hL2:=cubic_input_L2_bound f₀ (cubicGlobalRetain_mem3 f hf _ _) (G.X u) (Q*G.R) (by positivity) (cubicGlobalRetain_support f _ _)
  have hMass:cubicInputMass f₀≤cubicInputMass f:=by
    unfold f₀
    rw[cubicGlobalRetain_mass,cubicInputMass]
    exact setIntegral_le_integral (hf.integrable_norm_pow (by norm_num)) (ae_of_all _ fun _=>by positivity)
  have hL2':‖f₀‖≤(2*Q)^(1/6:ℝ)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    apply hL2.trans
    rw[show 2*(Q*G.R)=(2*Q)*G.R by ring,Real.mul_rpow (by positivity) hR.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cubicInputMass_nonneg f₀) hMass (by norm_num)) (by positivity)
  have hFar0:=hFar φ hφ G.R G.hR (G.X u) (G.planeMap u) (by simp[AnnularGraph.planeMap]; positivity) (G.hTime u hu) Q le_rfl f hf
  change ‖physicalForward φ G χ f u-physicalForward φ G χ f₀ u‖≤_ at hFar0
  let V:=∫y,cubicFarWeight G.R (G.X u) y*‖f y‖^3
  have hV:0≤V:=integral_nonneg fun y=>mul_nonneg (cubicFarWeight_nonneg _ _ _) (by positivity)
  have hV':V≤cubicInputMass f:=by
    unfold V cubicInputMass
    apply integral_mono
    · exact (cubic_weighted_holder _ (cubicFarWeight_measurable _ _) (cubicFarWeight_nonneg _ _) (cubicFarWeight_le_one _ _)
        (cubicFarWeight_integral _ _ hR).1 f hf).2.1
    · exact hf.integrable_norm_pow (by norm_num)
    · intro y
      exact mul_le_of_le_one_left (by positivity) (cubicFarWeight_le_one _ _ _)
  have hRpow:G.R^(-10/3:ℝ)≤G.R^(1/6:ℝ):=Real.rpow_le_rpow_of_exponent_le G.hR (by norm_num)
  have HF:M*G.R^(-10/3:ℝ)*V^(1/3:ℝ)≤M*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=
    mul_le_mul (mul_le_mul_of_nonneg_left hRpow hM) (Real.rpow_le_rpow hV hV' (by norm_num)) (Real.rpow_nonneg hV _) (by positivity)
  have H1:=norm_add_le (physicalForward φ G χ f₀ u) (physicalForward φ G χ f u-physicalForward φ G χ f₀ u)
  rw[show physicalForward φ G χ f₀ u+(physicalForward φ G χ f u-physicalForward φ G χ f₀ u)=physicalForward φ G χ f u by abel] at H1
  change _≤J*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ)
  apply H1.trans
  have HH:=hB0.trans (mul_le_mul_of_nonneg_left hL2' hD.le)
  exact (add_le_add HH (hFar0.trans HF)).trans_eq (by unfold J;ring)

end
end R532
