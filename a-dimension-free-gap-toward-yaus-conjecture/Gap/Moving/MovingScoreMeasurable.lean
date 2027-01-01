module

public import Gap.Moving.MovingTimeContinuity
public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace Function
open scoped TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Endpoint YauGap.Geometry YauGap.Recovery

scoped instance movingTensorMeasurableSpace (n : ℕ) : MeasurableSpace (Amb n ⊗[ℝ] Amb n) :=
  borel _

scoped instance movingTensorBorelSpace (n : ℕ) : BorelSpace (Amb n ⊗[ℝ] Amb n) :=
  ⟨rfl⟩

abbrev MovingLinePoint (n : ℕ) := ℝ × (Amb n × (Amb n ⊗[ℝ] Amb n))

theorem lineComplement_eval_continuous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Continuous (fun p : V × V => lineComplement p.1 p.2) := by
  simp_rw [lineComplement_apply]
  exact continuous_snd.sub ((continuous_fst.inner continuous_snd).smul continuous_fst)

set_option maxHeartbeats 1100000 in
/-- Joint Borel realization of the angular and normal score integrands
of the genuine fixed weak obstacle weight. -/
theorem weak_moving_scores_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {W : Amb n → ℝ}
    (hW : AEMeasurable W (weighted ρ)) :
    Measurable (fun z : MovingLinePoint n => weakMovingHeatedAngle n (weighted ρ) A W z.1 z.2.1 z.2.2) ∧
    ∃ N : ℝ × Amb n → Amb n ⊗[ℝ] Amb n, Measurable N ∧
      ∀ l > 0, ∀ x, N (l,x) = normalScoreVector n (weighted ρ) A W l x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let W₀ := hW.mk W
  have hW₀ : Measurable W₀ := hW.measurable_mk
  have hEq : W =ᵐ[τ] W₀ := hW.ae_eq_mk
  let G := fun z : (MovingLinePoint n) × Amb n => projectedLineGap n A z.1.2.2 z.2
  have hG : Continuous G := by
    have he : Continuous (fun z : MovingLinePoint n × Amb n => lineTensor z.1.2.2) :=
      ((TensorProduct.mkL ℝ _ _).continuous.comp continuous_fst.snd.snd).clm_apply continuous_fst.snd.snd
    have hy : Continuous (fun z : MovingLinePoint n × Amb n => (Real.sqrt (n:ℝ))⁻¹ • z.2) :=
      (continuous_const (y := (Real.sqrt (n:ℝ))⁻¹)).smul continuous_snd
    exact continuous_const.sub (he.inner (𝕜 := ℝ)
      (continuous_bivectorTensor (Heat.basis n) hy ((continuous_complement pair.2.1.continuous).comp continuous_snd)))
  let K := fun z : MovingLinePoint n × Amb n => kernel n z.1.1 z.1.2.1 z.2
  have hK : Measurable K :=
    (measurable_round_kernel n).comp (by fun_prop : Measurable (fun z : MovingLinePoint n × Amb n =>
      (z.1.1,z.1.2.1,z.2)))
  have hAng := ((hK.mul (hW₀.comp measurable_snd)).mul hG.measurable).stronglyMeasurable.integral_prod_right'
    (ν := τ)
  constructor
  · convert hAng.measurable using 1
    funext z
    apply integral_congr_ae
    exact hEq.mono (fun y hy => by
      change kernel n z.1 z.2.1 y*W y*projectedLineGap n A z.2.2 y =
        kernel n z.1 z.2.1 y*W₀ y*projectedLineGap n A z.2.2 y
      rw [hy])
  · let Q := fun z : (ℝ × Amb n) × Amb n => roundGradKernel (kernel n z.1.1) (z.2,z.1.2)
    let J := {z : (ℝ × Amb n) × Amb n | 0 < z.1.1}
    let Q₀ := J.piecewise Q (fun _ => 0)
    have hJ : MeasurableSet J := measurableSet_lt measurable_const measurable_fst.fst
    let j := fun z : (ℝ × Amb n) × Amb n => (z.2,z.1.1,z.1.2)
    have hj : Continuous j := by unfold j; fun_prop
    have hQ : ContinuousOn Q J := by
      change ContinuousOn ((fun (r : Amb n × (ℝ × Amb n)) =>
        roundGradKernel (kernel n r.2.1) (r.1,r.2.2)) ∘ j) J
      exact (kernel_spatial_grad_smooth hn).continuousOn.comp hj.continuousOn
        (fun _ hz => ⟨mem_univ _,hz,mem_univ _⟩)
    have hQ₀ : Measurable Q₀ := hQ.measurable_piecewise continuous_const.continuousOn hJ
    have hB : Measurable (fun z : (ℝ × Amb n) × Amb n => (complement A z.2) (Q₀ z)) :=
      (show Continuous (fun z : End n × Amb n => z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
        (((continuous_complement pair.2.1.continuous).measurable.comp measurable_snd).prodMk hQ₀)
    let P := fun z : (ℝ × Amb n) × Amb n => W₀ z.2 • sphereBivector n z.2 (complement A z.2 (Q₀ z))
    have hP : Measurable P := (hW₀.comp measurable_snd).smul
      ((sphereBivector_continuous (n := n) continuous_fst continuous_snd :
        Continuous (fun z : Amb n × Amb n => sphereBivector n z.1 z.2)).measurable.comp
          (measurable_snd.prodMk hB))
    let N := fun z : ℝ × Amb n => -(∫ y, P (z,y) ∂τ)
    refine ⟨N,hP.stronglyMeasurable.integral_prod_right'.measurable.neg,?_⟩
    intro l hl x
    unfold N normalScoreVector
    congr 1
    apply integral_congr_ae
    filter_upwards [hEq] with y hy
    have hQeq : Q₀ ((l,x),y) = gradS (kernel n l x) y := by
      unfold Q₀
      rw [piecewise_eq_of_mem J Q _ (show ((l,x),y) ∈ J from hl)]
      have hSym : (fun z => kernel n l z x) = kernel n l x := funext (fun z => kernel_symm l z x)
      change gradS (fun z => kernel n l z x) y = _
      rw [hSym]
    change W₀ y • sphereBivector n y (complement A y (Q₀ ((l,x),y))) = _
    rw [hQeq,← hy]

end YauGap.Moving
