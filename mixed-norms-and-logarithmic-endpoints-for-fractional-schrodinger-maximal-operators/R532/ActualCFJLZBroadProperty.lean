module
public import R532.ActualCFJLZInductionNumeric

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def CFJLZBroadProperty (D:ℝ)(Cphase:ℕ→ℝ)(c:ℝ):Prop:=
  ∀a∈Ioo (1:ℝ) (5/4),∀γstar>0,∃γ∈Ioc (0:ℝ) γstar,∃b∈Ioo (0:ℝ) 1,
    ∃Cb>0,∃Ctest:ℕ→ℝ,(∀j,0<Ctest j)∧ActualBroadBound a D γ b Cb Cphase Ctest c

theorem broadBound_param_mono (a a' D γ b Cb:ℝ)(Cphase C C':ℕ→ℝ)(c:ℝ)
    (ha:a≤a')(hb:0≤b)(hC':∀j,0≤C' j)(hC:∀j,C j≤C' j)
    (h:ActualBroadBound a' D γ b Cb Cphase C c):
    ActualBroadBound a D γ b Cb Cphase C' c:=by
  intro K hK o μ _ hMu φ f hφM hφ hf hLp hSupp
  have hSupp':∀ᵐ ξ∂volume,ξ∈Icc (-a') a'∨f ξ=0:=hSupp.mono (fun ξ H=>H.imp_left (fun H=>⟨by linarith [H.1],by linarith [H.2]⟩))
  have hOld:=h K hK o μ hMu φ f hφM hφ hf hLp hSupp'
  have hSub:=actualBroadSet_mono_parameters φ f (halfOpenSquare o (K^2)) K b b γ γ (by linarith) le_rfl hb le_rfl C' C hC
  have hI:=actualPhaseEvolution_cube_integrable φ f hφM hf (compact_frequency_integrable f hLp hSupp) μ
  have hInt:=setIntegral_mono_set hI.integrableOn (ae_of_all _ (fun _=>pow_nonneg (norm_nonneg _) _)) (Eventually.of_forall hSub)
  exact (Real.rpow_le_rpow (integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)) hInt (by norm_num:(0:ℝ)≤2/3)).trans hOld

theorem actual_broad_property_base (Cphase:ℕ→ℝ)(c:ℝ):CFJLZBroadProperty 2 Cphase c:=by
  intro a ha γstar hγ
  let Ctest:ℕ→ℝ:=fun _=>1
  refine ⟨γstar,⟨hγ,le_rfl⟩,1/2,by norm_num,1,by norm_num,Ctest,fun _=>by norm_num [Ctest],?_⟩
  exact unitBroadBound_homogeneous a 2 γstar (1/2) 1 Cphase Ctest c (fun _=>by norm_num [Ctest]) (by norm_num)
    (actual_unit_broad_base a γstar (1/2) ha.2 Cphase Ctest c (fun _=>by norm_num [Ctest]))

theorem actual_broad_property_monotone {D D':ℝ}(hD:D≤D')(Cphase:ℕ→ℝ)(c:ℝ)
    (h:CFJLZBroadProperty D Cphase c):CFJLZBroadProperty D' Cphase c:=by
  intro a ha γstar hγ
  obtain ⟨γ,hγ',b,hb,Cb,hCb,Ctest,hC,hB⟩:=h a ha γstar hγ
  refine ⟨γ,hγ',b,hb,Cb,hCb,Ctest,hC,?_⟩
  intro K hK o μ _ hMu φ f hφM hφ hf hLp hS
  exact (hB K hK o μ hMu φ f hφM hφ hf hLp hS).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hD) hCb.le)
      (integral_nonneg (fun _=>sq_nonneg _)))

theorem BroadFixedParameters.v_lt_c0 {D₀:ℝ}(P:BroadFixedParameters D₀):P.v<P.c₀:=by
  have H:P.e=P.c₀/100:=by rw [P.he,P.hc₀];rfl
  linarith [P.v_small,P.c₀_pos]

theorem BroadFixedParameters.v_small_absolute {D₀:ℝ}(hD₀':D₀<1/10)(P:BroadFixedParameters D₀):P.v<1:=by
  linarith [P.v_lt_c0,P.c₀_small]

end R532.CFJLZSelection
