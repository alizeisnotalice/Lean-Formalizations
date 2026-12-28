module
public import R545.ActualFejerProbability
public import R545.ActualCompactFourierLipschitz

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 8000000

theorem actualChirpFourier_vertical_tendsto {d:ℕ}(hd:0<d)
    (a:SchwartzMap (EVec d) ℝ)(t₀:ℝ):
    Tendsto (fun s:ℝ=>actualChirpFourier a (t₀-s) (0:EVec d)) atTop (𝓝 0):=by
  obtain ⟨C,hC,H⟩:=actualChirpFourier_weighted a (α:=0) le_rfl (by positivity)
  have hp:0<(d:ℝ)/2:=by
    have h:0<(d:ℝ):=by exact_mod_cast hd
    positivity
  have hT:Tendsto (fun s:ℝ=>t₀-s) atTop atBot:=by
    apply tendsto_atBot.2
    intro b
    filter_upwards[eventually_ge_atTop (t₀-b)] with t ht
    linarith
  have hAbs:Tendsto (fun s:ℝ=>|t₀-s|) atTop atTop:=tendsto_abs_atBot_atTop.comp hT
  have hMax:Tendsto (fun s:ℝ=>max 1 |t₀-s|) atTop atTop:=
    tendsto_atTop_mono (fun _=>le_max_right _ _) hAbs
  have hBound:Tendsto (fun s:ℝ=>C*(max 1 |t₀-s|)^(-(d:ℝ)/2)) atTop (𝓝 0):=by
    have hh: Tendsto (fun s:ℝ=>(max 1 |t₀-s|)^(-(d:ℝ)/2)) atTop (𝓝 0):=by
      simpa [neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop hp).comp hMax
    simpa using tendsto_const_nhds.mul hh
  apply squeeze_zero_norm' _ hBound
  exact Eventually.of_forall fun s=>by simpa [neg_div] using H (t₀-s) (0:EVec d)

theorem actual_normalFejer_vertical_tendsto {d:ℕ}(hd:0<d)(M:ℕ)(N:ℝ):
    Tendsto (fun s:ℝ=>fourierMeasure ((normalFejerLaw (d:=d) M N).map (paraboloidMap (d:=d))) (graphAppend 0 s))
      atTop (𝓝 0):=by
  let a:=fixedFejerCutoff d
  let μ:=fejerMeasure a M N
  let W:=((μ univ)⁻¹).toReal
  have H(i j:Fin M):Tendsto (fun s:ℝ=>actualChirpFourier a (N*((i:ℝ)-(j:ℝ))-s) (0:EVec d)) atTop (𝓝 0):=
    actualChirpFourier_vertical_tendsto hd a _
  have hSum:Tendsto (fun s:ℝ=>∑i:Fin M,∑j:Fin M,actualChirpFourier a (N*((i:ℝ)-(j:ℝ))-s) (0:EVec d)) atTop
    (𝓝 (∑i:Fin M,∑j:Fin M,(0:ℂ))):=
    tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>H i j))
  have hh:=tendsto_const_nhds.mul (hSum.div_const (M:ℂ)) (f:=fun _ : ℝ=>(W:ℂ))
  convert hh using 1
  · funext t
    rw[normalFejerLaw,Measure.map_smul _ (paraboloidMap_continuous d).measurable.aemeasurable,fourierMeasure_smul,
      actual_fejer_lift_transform a (fixedFejerCutoff_nonneg d)]
  · simp

structure ActualFejerBlock (d:ℕ)(α C:ℝ) where
  M:ℕ
  N:ℝ
  hM:4≤M
  hN:1≤N
  prob:IsProbabilityMeasure (normalFejerLaw (d:=d) M N)
  base:∀ξ:EVec d,(1+‖ξ‖)^α*‖fourierMeasure (normalFejerLaw M N) ξ‖≤C
  peak:∀l:ℕ,2*l≤M→(fourierMeasure ((normalFejerLaw (d:=d) M N).map (paraboloidMap (d:=d)))
    (graphAppend 0 (N*l))).re≥1/8
  tail:Tendsto (fun s:ℝ=>fourierMeasure ((normalFejerLaw (d:=d) M N).map (paraboloidMap (d:=d))) (graphAppend 0 s))
    atTop (𝓝 0)

def ActualFejerBlock.radius {d:ℕ}{α C:ℝ}(X:ActualFejerBlock d α C):ℝ:=2*X.N*(X.M:ℝ)
def ActualFejerBlock.law {d:ℕ}{α C:ℝ}(X:ActualFejerBlock d α C):Measure (EVec d):=
  normalFejerLaw X.M X.N

/-- For each prescribed subcritical power β', an actual finite positive
block has arbitrarily large spacing and arbitrarily large excess peak count
at that power. All blocks share a base decay constant and compact support. -/
theorem actual_fejer_good_blocks {d:ℕ}(hd:0<d){α:ℝ}(hα:0<α)(hαd:α<(d:ℝ)/2):
    ∃C>0,∀β':ℝ,0<β'→β' < min ((d:ℝ)/2-α) 1→∀Nmin:ℝ,1≤Nmin→∀T:ℝ,0<T→
      ∃X:ActualFejerBlock d α C,Nmin≤X.N∧T*X.radius^β'≤X.M:=by
  let a:=fixedFejerCutoff d
  let I:=fixedFejerMass d
  have hI:0<I:=fixedFejerMass_pos d
  obtain ⟨C₀,hC₀,H⟩:=actualChirpFourier_weighted a hα.le hαd.le
  let C:=2*(C₀+I/8)/I
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,fun β' hβ' hβ'lt Nmin hNmin T hT=>?_⟩
  let b:=min ((d:ℝ)/2-α) 1
  have hb:0<b:=lt_min (by linarith) zero_lt_one
  let β:ℝ:=(β'+b)/2
  let γ:ℝ:=(β+b)/2
  let δ:ℝ:=(γ/β-1)/2
  have hβ:0<β:=by dsimp[β];positivity
  have hβlt:β'<β:=by dsimp[β];linarith
  have hβb:β<b:=by dsimp[β];linarith
  have hβ1:β<1:=hβb.trans_le (min_le_right _ _)
  have hγ:0<γ:=by dsimp[γ];positivity
  have hγb:γ<b:=by dsimp[γ];linarith
  have hγ1:γ<1:=hγb.trans_le (min_le_right _ _)
  have hβγ:β<γ:=by dsimp[γ];linarith
  have hδ:0<δ:=by
    dsimp[δ]
    have h:1<γ/β:=(lt_div_iff₀ hβ).mpr (by simpa using hβγ)
    linarith
  have hGap:β*(1+δ)<γ:=by
    dsimp[δ]
    field_simp[hβ.ne'] <;> nlinarith [mul_pos hβ (sub_pos.mpr hβγ)]
  have hγgap:γ≤(d:ℝ)/2-α:=hγb.le.trans (min_le_left _ _)
  obtain ⟨K,hK,Herr⟩:=actual_fejer_offdiag_error a (fixedFejerCutoff_nonneg d)
    hα.le hγ hγ1 hδ hγgap
  obtain ⟨M,hM,N,hN,hError,hRatio⟩:=actual_fejer_scale_choice hβ hβ1 hβ' hβlt hγ hδ hGap hK.le
    hNmin (show 0<I/8 by positivity) hT
  have H0:∀ξ:EVec d,(1+‖ξ‖)^α*‖actualChirpFourier a 0 ξ‖≤C₀:=by
    intro ξ;simpa using H 0 ξ
  obtain ⟨hProb,hBase,hPeak⟩:=actual_normalFejerLaw_good (show 0<M by omega) N hC₀ H0
    (fun l hl ξ=>(Herr M (by omega) N (hNmin.trans hN) l hl ξ).trans hError)
  exact ⟨⟨M,N,hM,hNmin.trans hN,hProb,hBase,hPeak,actual_normalFejer_vertical_tendsto hd M N⟩,hN,hRatio⟩

end
end R545.Actual
