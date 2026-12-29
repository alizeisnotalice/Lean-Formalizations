module
public import R532.ActualAnnularTensor

@[expose] public section
namespace R532
open Set MeasureTheory Function
open scoped ENNReal NNReal ComplexConjugate Interval
noncomputable section

namespace AnnularPhase
variable {a b a' b':ℝ} {E:Set ℝ}

/-- Literal separated-factor L² estimate (eq:bilinear2) squared, on
every finite output restriction. The product is the true continuous
tensor-frequency integral, not an abstract bilinear operator. -/
theorem graph_bilinear2_square (P:AnnularPhase a b)(Q:AnnularPhase a' b')(G:AnnularGraph E)
    (hab:a≤b)(ha'b':a'≤b')(r M c:ℝ)(hr:0<r)(hr1:r≤1)(hLen:b-a≤r)(hLen':b'-a'≤4)
    (hM:1≤M)(hc:0<c)(hP:P.M≤M)(hQ:Q.M≤M)
    (hSep:∀x∈Icc a b,∀y∈Icc a' b',c≤|P.dphi x-Q.dphi y|)
    (χ ψ dA dA':ℝ→ℂ)(hχ:Measurable χ)(hψ:Measurable ψ)
    (hφ:Measurable P.phi)(hφ':Measurable Q.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (hA':ContinuousOn (cutoffSquare ψ) (Icc a' b'))(hdA':ContinuousOn dA' (Icc a' b'))
    (hDA':∀x∈Icc a' b',HasDerivAt (cutoffSquare ψ) (dA' x) x)
    (B C D:ℝ)(hB:0≤B)(hC:0≤C)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hψD:∀ξ,‖ψ ξ‖≤D)
    (hSup:∀x∈Icc a b,‖cutoffSquare χ x‖≤B)(hSup':∀x∈Icc a' b',‖cutoffSquare ψ x‖≤B)
    (hVar:variation (cutoffSquare χ) dA a b≤B)(hVar':variation (cutoffSquare ψ) dA' a' b'≤B)
    (hC0:B≤C)
    (hC₁:(20+10*Real.sqrt ((2*P.M+1)/P.c))*B≤C)
    (hC₂:(20+10*Real.sqrt ((2*Q.M+1)/Q.c))*B≤C)
    (hC₃:4/annularSeparationConstant M c*B≤C)
    (U:Set ℝ)(hU:MeasurableSet U)(hUE:U⊆E)(hVol:volume U≠⊤)
    (g f:ℝ→ℂ)(hg:Measurable g)(hf:Measurable f)
    (hg2:MemLp g 2 (volume.restrict (Ioc a b)))(hf2:MemLp f 2 (volume.restrict (Ioc a' b'))):
    ∫x in U,‖annularFiniteForward (volume.restrict (Ioc a b)) (P.frequencyKernel G χ) g x*
      annularFiniteForward (volume.restrict (Ioc a' b')) (Q.frequencyKernel G ψ) f x‖^2 ≤
      (8*C^2*(Real.sqrt G.W)^3*Real.sqrt r)*
        ((∫ξ in Ioc a b,‖g ξ‖^2)*(∫ξ in Ioc a' b',‖f ξ‖^2)):=by
  let μ:=volume.restrict U
  let ν:=volume.restrict (Ioc a b)
  let ρ:=volume.restrict (Ioc a' b')
  let k:=P.frequencyKernel G χ
  let l:=Q.frequencyKernel G ψ
  let K:=annularTensorKernel k l
  let H:=annularTensorInput g f
  let C0:=C^2*(Real.sqrt G.W)^3
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hVol.lt_top⟩
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  haveI:IsFiniteMeasure ρ:=by dsimp[ρ];infer_instance
  have hkM:Measurable (uncurry k):=P.frequencyKernel_measurable G χ hχ hφ
  have hlM:Measurable (uncurry l):=Q.frequencyKernel_measurable G ψ hψ hφ'
  have hKM:Measurable (uncurry K):=annularTensor_measurable k l hkM hlM
  have hHM:Measurable H:=(hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have hH2:MemLp H 2 (ν.prod ρ):=annularTensor_memLp ν ρ g f hg hf hg2 hf2
  have hKB:∀x z,‖K x z‖≤D^2:=by
    intro x z
    unfold K annularTensorKernel
    rw[norm_mul]
    change ‖P.frequencyKernel G χ x z.1‖*‖Q.frequencyKernel G ψ x z.2‖≤D^2
    rw[frequencyKernel_norm,frequencyKernel_norm,pow_two]
    exact mul_le_mul (hχD _) (hψD _) (norm_nonneg _) hD
  let L:=fun u v=>P.graphKernel G (cutoffSquare χ) u v*Q.graphKernel G (cutoffSquare ψ) u v
  have hLM:Measurable (fun p:ℝ×ℝ=>L p.1 p.2):=
    (P.graphKernel_measurable G hab _ (hχ.mul (Complex.continuous_conj.measurable.comp hχ)) hφ).mul
      (Q.graphKernel_measurable G ha'b' _ (hψ.mul (Complex.continuous_conj.measurable.comp hψ)) hφ')
  have hL:∀u v,actualFiniteGramKernel (ν.prod ρ) K u v=L u v:=by
    intro u v
    unfold K L
    rw[annularTensor_gram]
    exact congrArg₂ (·*·) (P.frequencyKernel_gram G χ hab u v) (Q.frequencyKernel_gram G ψ ha'b' u v)
  have hOff:∀u∈U,∀v∈U,u≠v→‖L u v‖≤C0*annularBilinearRow r u v:=by
    intro u hu v hv huv
    have hDist:=G.distance_pos u v (hUE hu) (hUE hv) huv
    have H:=P.separated_product_bound Q hab ha'b' r M c hr hr1 hLen hLen' hM hc hP hQ hSep
      (cutoffSquare χ) dA (cutoffSquare ψ) dA' hA hdA hDA hA' hdA' hDA' B C hB hC hSup hSup' hVar hVar'
      hC0 hC₁ hC₂ hC₃ (G.X u-G.X v) (G.T u-G.T v) hDist
    change ‖L u v‖≤C^2*min (r/Real.sqrt (G.distance u v)) (1/(G.distance u v*Real.sqrt (G.distance u v))) at H
    exact H.trans ((mul_le_mul_of_nonneg_left (G.distance_bilinear_envelope r u v hr.le (hUE hu) (hUE hv) huv) (sq_nonneg C)).trans_eq (by dsimp[C0];ring))
  have hRev:∀u∈U,∀v∈U,u≠v→‖L u v‖≤C0*annularBilinearRow r v u:=by
    intro u hu v hv huv
    have H:=hOff u hu v hv huv
    unfold annularBilinearRow actualPowerRow at H ⊢
    rwa[abs_sub_comm]
  have hC0N:0≤C0:=by dsimp[C0];positivity
  rw[show 8*C^2*(Real.sqrt G.W)^3*Real.sqrt r=8*C0*Real.sqrt r by dsimp[C0];ring]
  change (∫x,‖annularFiniteForward ν k g x*annularFiniteForward ρ l f x‖^2∂μ) ≤
    (8*C0*Real.sqrt r)*((∫ξ,‖g ξ‖^2∂ν)*(∫ξ,‖f ξ‖^2∂ρ))
  simp_rw[←annularTensor_forward ν ρ k l g f,←annularTensor_norm_square ν ρ g f]
  change ∫x,‖annularFiniteForward (ν.prod ρ) K H x‖^2∂μ≤
    (8*C0*Real.sqrt r)*(∫ξ,‖H ξ‖^2∂(ν.prod ρ))
  apply annularForward_L2 μ (ν.prod ρ) K H hKM hHM hH2 (D^2) _ (sq_nonneg _) (by positivity) hKB
  intro h hh D' hD' hH'
  apply annular_finite_gram_schur μ (ν.prod ρ) K h hKM hh (D^2) D' (sq_nonneg _) hD' hKB hH' _ (by positivity)
  simp_rw[hL]
  exact annular_bilinear_row_schur hU hUE G L hLM C0 r hC0N hr hOff hRev
    (fun u=>ENNReal.ofReal ‖h u‖) hh.norm.ennreal_ofReal

end AnnularPhase
end
end R532
