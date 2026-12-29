module
public import R532.ActualAnnularPhysicalTests

@[expose] public section
namespace R532
open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Interval
noncomputable section

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

theorem localTestSet_norm (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)(U:Set ℝ)(hU:MeasurableSet U)
    (hVol:volume U≠⊤)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (w:AnnularL2 (volume.restrict (Ioc a b)))(hw:w∈P.localTestSet G χ U):
    ‖w‖≤(B*Real.sqrt (volume.real (Ioc a b)))*volume.real U:=by
  obtain ⟨lo,hi,h,hlo,hhi,hh,hBounds,hH,hp,rfl⟩:=hw
  let μ:=volume.restrict U
  let ν:=volume.restrict (Ioc a b)
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hVol.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  have H:=annularAdjointLp_norm μ ν (P.intervalTest G χ lo hi) h
    (P.intervalTest_measurable G χ lo hi hχ hφ hlo hhi) hh B hB
    (P.intervalTest_bound G χ lo hi B hB hχB) hH
  exact H.trans_eq (by simp [μ,ν,Measure.real];ring)

theorem localTestSet_cross (P:AnnularPhase a b)(G:AnnularGraph E)(χ dA:ℝ→ℂ)
    (hab:a≤b)(hLen:b-a≤4)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B D K:ℝ)(hB:0≤B)(hD:0≤D)(hK:1≤K)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSup:∀x∈Icc a b,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (U V:Set ℝ)(hU:MeasurableSet U)(hV:MeasurableSet V)(hUV:volume U≠⊤∧volume V≠⊤)
    (hSep:∀u∈U,∀v∈V,K^2≤G.distance u v)
    (w z:AnnularL2 (volume.restrict (Ioc a b)))
    (hw:w∈P.localTestSet G χ U)(hz:z∈P.localTestSet G χ V):
    |inner ℝ w z|≤((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)*
      volume.real U*volume.real V:=by
  obtain ⟨lo,hi,h,hlo,hhi,hh,hBounds,hH,hp,rfl⟩:=hw
  obtain ⟨lo',hi',g,hlo',hhi',hg,hBounds',hG,hp',rfl⟩:=hz
  let μ:=volume.restrict U
  let ρ:=volume.restrict V
  let ν:=volume.restrict (Ioc a b)
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hUV.1.lt_top⟩
  haveI:IsFiniteMeasure ρ:=⟨by simpa [ρ] using hUV.2.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  let k:=P.intervalTest G χ lo hi
  let l:=P.intervalTest G χ lo' hi'
  let C:ℝ:=(16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B
  have hC:0≤C:=by dsimp[C];positivity
  have hK0:0<K:=by linarith
  have Hcross:∀ᵐ u∂μ,∀ᵐ v∂ρ,‖∫ξ,k u ξ*conj (l v ξ)∂ν‖≤C/K:=by
    filter_upwards [ae_restrict_mem hU] with u hu
    filter_upwards [ae_restrict_mem hV] with v hv
    have H:=hSep u hu v hv
    have H1:1≤G.distance u v:=by nlinarith
    have hS:K≤Real.sqrt (G.distance u v):=by
      rw[←Real.sqrt_sq hK0.le]
      exact Real.sqrt_le_sqrt H
    exact (P.intervalTest_gram_decay G χ dA hab hLen hA hdA hDA B hB hSup
      lo hi lo' hi' u v (hBounds u).1 (hBounds u).2 (hBounds' v).1 (hBounds' v).2 H1).trans
        (div_le_div_of_nonneg_left hC hK0 hS)
  have H:=annular_cross_gram_bound μ ρ ν k l h g
    (P.intervalTest_measurable G χ lo hi hχ hφ hlo hhi)
    (P.intervalTest_measurable G χ lo' hi' hχ hφ hlo' hhi') hh hg D (C/K) hD (div_nonneg hC hK0.le)
    (P.intervalTest_bound G χ lo hi D hD hχD)
    (P.intervalTest_bound G χ lo' hi' D hD hχD) hH hG Hcross
  rw[annularLp_inner]
  refine (Complex.abs_re_le_norm _).trans (H.trans_eq ?_)
  simp [μ,ρ,Measure.real,C]

end AnnularPhase
end
end R532
