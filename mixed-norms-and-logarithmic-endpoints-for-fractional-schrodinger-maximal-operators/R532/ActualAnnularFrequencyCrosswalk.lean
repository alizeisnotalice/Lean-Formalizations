module
public import R532.ActualAnnularFrequencyRep

@[expose] public section
namespace R532.AnnularPhase
open MeasureTheory Set Filter R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {a b:ℝ}{E:Set ℝ}

theorem frequencyRep_interval (P:AnnularPhase a b)(G:AnnularGraph E)
    (χ:ℝ→ℂ)(g:AnnularL2 (volume.restrict (Ioc a b)))(u l r:ℝ):
    ∫ξ in Ioc l r,physicalPhaseDensity P.phi (annularFrequencyRep g χ) (G.planeMap u) ξ=
      annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ (fun _=>l) (fun _=>r)) g u /(2*(Real.pi:ℂ)):=by
  unfold annularFiniteForward
  rw[←integral_div]
  rw[←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have H:∀ᵐ ξ∂volume,ξ∈Ioc a b→ (Lp.memLp g).aestronglyMeasurable.mk g ξ=g ξ:=
    ae_imp_of_ae_restrict (Lp.memLp g).aestronglyMeasurable.ae_eq_mk.symm
  filter_upwards [H] with ξ h
  by_cases h1:ξ∈Ioc a b <;> by_cases h2:ξ∈Ioc l r <;>
    simp [h1,h2,annularFrequencyRep,intervalTest,frequencyKernel,physicalPhaseDensity,
      AnnularGraph.planeMap,actualPhaseExp,phase,h]
  rw[mul_comm Complex.I]
  ring

theorem frequencyRep_dyadic (P:AnnularPhase a b)(G:AnnularGraph E)
    (χ:ℝ→ℂ)(g:AnnularL2 (volume.restrict (Ioc a b)))(u:ℝ)(j k:ℕ):
    annularFreqIntegral (physicalPhaseDensity P.phi (annularFrequencyRep g χ) (G.planeMap u)) j k=
      annularFiniteForward (volume.restrict (Ioc a b))
      (P.intervalTest G χ (fun _=>annularFreqLeft j k) (fun _=>annularFreqLeft j (k+1))) g u /(2*(Real.pi:ℂ)):=by
  unfold annularFreqIntegral annularFreqCell
  rw[Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ:=volume))]
  exact P.frequencyRep_interval G χ g u _ _

theorem frequencyRep_full (P:AnnularPhase a b)(G:AnnularGraph E)
    (χ:ℝ→ℂ)(g:AnnularL2 (volume.restrict (Ioc a b)))(u:ℝ):
    actualPhaseEvolution P.phi (annularFrequencyRep g χ) (fun _=>1) (G.planeMap u)=
      annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ (fun _=>a) (fun _=>b)) g u /(2*(Real.pi:ℂ)):=by
  unfold actualPhaseEvolution
  simp only [one_mul]
  rw[←P.frequencyRep_interval G χ g u a b,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by by_cases hx:ξ∈Ioc a b <;> simp [hx,physicalPhaseDensity,annularFrequencyRep]
end
end R532.AnnularPhase
