module

public import Gap.Moving.MovingScoreMeasurable
public import Gap.Moving.ActualTimeAbsorption

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat

set_option maxHeartbeats 2000000 in
theorem measurable_lineComplement {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {e f : X → V} (he : Measurable e) (hf : Measurable f) :
    Measurable (fun x => lineComplement (e x) (f x)) := by
  simp_rw [lineComplement_apply]
  have hInner : Measurable (fun x => ⟪e x,f x⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ) : Continuous (fun z : V × V => ⟪z.1,z.2⟫_ℝ)).measurable.comp
      (he.prodMk hf)
  have hS : Measurable (fun x => ⟪e x,f x⟫_ℝ • e x) := hInner.smul he
  exact hf.sub hS

set_option maxHeartbeats 3600000 in
/-- Borel representative of the true positive-time normal-score
primitive, with the same fixed line at every inner heat time. -/
theorem averagedWeakScore_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A)
    {W : Amb n → ℝ} (hW : AEMeasurable W (weighted ρ)) :
    Measurable (fun z : MovingLinePoint n => ∫ l in Ioc z.1 (cutoffTime z.1),
      movingHeatTimeDensity z.1 l*weakMovingHeatedAngle n (weighted ρ) A W l z.2.1 z.2.2) ∧
    ∃ N : MovingLinePoint n → Amb n ⊗[ℝ] Amb n, Measurable N ∧
      ∀ t > 0, ∀ x e, N (t,x,e) = averagedWeakNormal n (weighted ρ) A W t (cutoffTime t) x e := by
  let τ := weighted ρ
  obtain ⟨hAngle,N,hN,hNE⟩ := weak_moving_scores_measurable hn pair hW
  let J := {p : MovingLinePoint n × ℝ | p.1.1 < p.2 ∧ p.2 ≤ cutoffTime p.1.1}
  have hJ : MeasurableSet J := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 11/12)).measurable.comp measurable_fst.fst))
  let D := fun p : MovingLinePoint n × ℝ => movingHeatTimeDensity p.1.1 p.2
  have hD : Measurable D := by unfold D movingHeatTimeDensity; fun_prop
  let Scal := fun p : MovingLinePoint n × ℝ => weakMovingHeatedAngle n τ A W p.2 p.1.2.1 p.1.2.2
  have hScal : Measurable Scal := hAngle.comp (measurable_snd.prodMk measurable_fst.snd)
  let F := fun p : MovingLinePoint n × ℝ => D p*Scal p
  have hF : Measurable F := hD.mul hScal
  have hK (z : MovingLinePoint n) : MeasurableSet (Ioc z.1 (cutoffTime z.1)) := measurableSet_Ioc
  constructor
  · have hh := (hF.indicator hJ).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hh.measurable using 1
    funext z
    rw [← integral_indicator (hK z)]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by
      change (Ioc z.1 (cutoffTime z.1)).indicator (fun l => D (z,l)*Scal (z,l)) l =
        J.indicator F (z,l)
      have he : (z,l) ∈ J ↔ l ∈ Ioc z.1 (cutoffTime z.1) := Iff.rfl
      by_cases hl : l ∈ Ioc z.1 (cutoffTime z.1)
      · rw [indicator_of_mem hl,indicator_of_mem (he.mpr hl)]
      · rw [indicator_of_notMem hl,indicator_of_notMem (fun ha => hl (he.mp ha))]
  · let K := fun p : MovingLinePoint n × ℝ => (p.2,p.1.2.1)
    let e₀ := fun p : MovingLinePoint n × ℝ => p.1.2.2
    let V := fun p : MovingLinePoint n × ℝ => (D p*p.2) • lineComplement (e₀ p) (N (K p))
    have hKm : Measurable K := measurable_snd.prodMk measurable_fst.snd.fst
    have he : Measurable e₀ := measurable_fst.snd.snd
    have hKN : Measurable (N ∘ K) := hN.comp hKm
    have hFN : Measurable (fun p : MovingLinePoint n × ℝ => lineComplement (e₀ p) (N (K p))) :=
      measurable_lineComplement he hKN
    have hV : Measurable V := (hD.mul measurable_snd).smul hFN
    let H := J.indicator V
    let Q : MovingLinePoint n → Amb n ⊗[ℝ] Amb n :=
      fun z => ∫ l, H (z,l) ∂(volume : Measure ℝ)
    have hH : Measurable H := hV.indicator hJ
    have hHs : StronglyMeasurable H := hH.stronglyMeasurable
    have hQi : StronglyMeasurable Q :=
      StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) hHs
    have hQ : Measurable Q := hQi.measurable
    refine ⟨Q,hQ,?_⟩
    intro t ht x e
    unfold Q averagedWeakNormal
    rw [← integral_indicator (hK (t,x,e))]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by
      change J.indicator V ((t,x,e),l) =
        (Ioc t (cutoffTime t)).indicator
          (fun l => (movingHeatTimeDensity t l*l) •
            lineComplement e (normalScoreVector n τ A W l x)) l
      have he : ((t,x,e),l) ∈ J ↔ l ∈ Ioc t (cutoffTime t) := Iff.rfl
      by_cases hl : l ∈ Ioc t (cutoffTime t)
      · rw [indicator_of_mem hl,indicator_of_mem (he.mpr hl)]
        unfold V K e₀
        rw [hNE l (ht.trans hl.1) x]
      · rw [indicator_of_notMem hl,indicator_of_notMem (fun ha => hl (he.mp ha))]

end YauGap.Moving
