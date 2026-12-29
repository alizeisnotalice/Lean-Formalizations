module
public import R532.CFJLZ36.FrequencyPair

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_pair_bound {α s σ q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0<σ)(hσ':σ<α/2)
    (hq:2<q)(hInterp:s-σ=(1-2/q)*(α/2-σ))(hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal q) p]:
    ∃C>0,∀T:ℝ→ℝ,Measurable T→(∀y,|T y| ≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→∀f:GlideSchwartz,
      ‖∫y,(starRingEnd ℂ (g y))*actualEndpointMultiplier α s 0 0 0 (T y) y f‖ₑ≤
        (ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal q) volume)*eLpNorm f p volume:=by
  obtain ⟨C,hC,H⟩:=cumulativeAdjoint_bound hα hα1 hs hσ hσ' hq hInterp hWeak
  refine ⟨C,hC,?_⟩
  intro T hT hTb g hg hI B hB hb f
  have hLim:=cumulative_pair_tendsto hα hs.le hT hg hI f
  have hNorm:Continuous (fun z:ℂ=>‖z‖ₑ):=continuous_enorm
  refine le_of_tendsto (hNorm.continuousAt.tendsto.comp hLim) (Eventually.of_forall (fun J=>?_))
  have hMeas:Measurable (cumulativeAdjoint α s J T g):=by
    unfold cumulativeAdjoint truncatedAdjoint
    let F:=fun z:ℝ×ℝ=>actualSmoothTruncatedKernel actualEndpointCutoff 4 (freqN J) α s 0 0 0 (-T z.2) (z.1-z.2)*g z.2
    have hF:Measurable F:=(truncatedKernel_measurable hα _ actualEndpointCutoff_smooth.continuous _ _ _
      ((hT.comp measurable_snd).neg) (measurable_fst.sub measurable_snd)
      (by positivity [zero_lt_one.trans_le (freqN_ge_one J)])).mul (hg.comp measurable_snd)
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right (f:=fun x y=>F (x,y)) hF.stronglyMeasurable).measurable.const_mul _
  have hCj:Measurable (fun x=>starRingEnd ℂ (cumulativeAdjoint α s J T g x)):=Complex.continuous_conj.measurable.comp hMeas
  have he:eLpNorm (fun x=>starRingEnd ℂ (cumulativeAdjoint α s J T g x)) (ENNReal.ofReal q) volume=
      eLpNorm (cumulativeAdjoint α s J T g) (ENNReal.ofReal q) volume:=by
    apply le_antisymm
    · exact eLpNorm_mono hCj.aestronglyMeasurable (fun x=>by rw [Complex.norm_conj])
    · exact eLpNorm_mono hMeas.aestronglyMeasurable (fun x=>by rw [Complex.norm_conj])
  refine (shortDual_integral_bound (p:=ENNReal.ofReal q) (q:=p) hCj.aestronglyMeasurable f.continuous.aestronglyMeasurable).trans ?_
  rw [he]
  exact mul_le_mul_left (H J T hT hTb g hg hI B hB hb) _

/-- Real exponents and the actual conjugate exponent map, preserving
the precise order displayed in Proposition 3.6. -/
theorem dualExponent {p:ℝ}(hp:1<p)(hp2:p<2):
    let q:=p/(p-1)
    2<q ∧ Real.HolderConjugate p q ∧ ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p):=by
  dsimp only
  have hp0:0<p:=by linarith
  have hd:0<p-1:=by linarith
  have hq:2<p/(p-1):=(lt_div_iff₀ hd).2 (by linarith)
  have H:Real.HolderConjugate p (p/(p-1)):=by
    rw [Real.holderConjugate_iff]
    refine ⟨hp,?_⟩
    field_simp [hp0.ne',hd.ne'];ring
  exact ⟨hq,H,H.symm.ennrealOfReal⟩

end
end R532.CFJLZ36
