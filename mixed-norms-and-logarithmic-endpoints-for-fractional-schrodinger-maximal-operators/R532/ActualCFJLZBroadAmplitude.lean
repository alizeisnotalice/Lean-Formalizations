module
public import R532.ActualCFJLZLemma25Physical

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem actualPhaseEvolution_unit_bound (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤1)(a:ℝ)(ha:a<5/4)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)(z:Plane):
    ‖actualPhaseEvolution φ h (fun _=>1) z‖≤1:=by
  have hI:∀ᵐ ξ∂volume,(Ico (-2:ℝ) 2).indicator (physicalPhaseDensity φ h z) ξ=physicalPhaseDensity φ h z ξ:=by
    filter_upwards [hSupp] with ξ H
    rcases H with H|H
    · rw [indicator_of_mem (show ξ∈Ico (-2:ℝ) 2 from ⟨by linarith [H.1],by linarith [H.2]⟩)]
    · simp [physicalPhaseDensity,H]
  have he:actualPhaseEvolution φ h (fun _=>1) z=∫ξ in Ico (-2:ℝ) 2,physicalPhaseDensity φ h z ξ:=by
    unfold actualPhaseEvolution
    simp only [one_mul]
    rw [←integral_indicator measurableSet_Ico]
    exact integral_congr_ae (hI.mono (fun _ H=>H.symm))
  rw [he]
  have H:=frequencyIntegral_L2 (physicalPhaseDensity_memLp φ h hφ hh hLp z) (div_nonneg (by norm_num:(0:ℝ)≤1) (by positivity [Real.pi_pos]))
    (physicalPhaseDensity_energy φ h (by norm_num:0≤(1:ℝ)) (by simpa using hEn) z) (a:= -2) (b:=2) (by norm_num)
  apply H.trans
  rw [show (2:ℝ)-(-2)=4 by norm_num,←Real.sqrt_eq_rpow,show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num :0≤(2:ℝ))]
  have hπ:1≤Real.pi:=by linarith [Real.pi_gt_three]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity [Real.pi_pos])]
  linarith

theorem closedSquare_measure_bound (μ:Measure Plane)[IsFiniteMeasure μ]
    (hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s)(E:Set Plane)(o:Plane)(K:ℝ)(hK:1≤K)
    (hE:E⊆halfOpenSquare o (K^2)):μ.real E≤K^2:=by
  have hS:halfOpenSquare o (K^2)⊆closedSquare o (K^2):=Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  exact (measureReal_mono (hE.trans hS)).trans (hMu o (K^2) (one_le_pow₀ hK))

theorem actualBroadSet_mono_parameters (φ:ℝ→ℝ)(h:ℝ→ℂ)(Q:Set Plane)(K b b' γ γ':ℝ)
    (hK:1≤K)(hb:b≤b')(hb0:0≤b')(hγ:γ'≤γ)
    (C C':ℕ→ℝ)(hC:∀j,C' j≤C j):
    actualBroadSet φ h Q K b γ C⊆actualBroadSet φ h Q K b' γ' C':=by
  intro z hz
  refine ⟨hz.1,?_⟩
  intro m r hm
  have hR:r≤K^(-b):=hm.scaleUpper.trans (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
  have hP:∀j,C' j*K^j≤C j*K^j:=fun j=>mul_le_mul_of_nonneg_right (hC j) (pow_nonneg (by linarith) _)
  have hm':ActualBroadTest K b C m r:=⟨hm.smooth,hm.support,hm.scaleLower,hR,
    fun j x=>(hm.derivativeSup j x).trans (hP j),fun j=>⟨(hm.derivativeL1 j).1,(hm.derivativeL1 j).2.trans (hP j)⟩⟩
  have hr:0<r:=(inv_pos.mpr (by linarith:0<K)).trans_le hm.scaleLower
  have hr1:r≤1:=hm.scaleUpper.trans (Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith))
  exact (hz.2 _ _ hm').trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr1 hγ) (norm_nonneg _))

end R532.CFJLZSelection
