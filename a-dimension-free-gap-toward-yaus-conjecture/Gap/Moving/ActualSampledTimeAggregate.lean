module

public import Gap.Moving.ActualTimeSpatialAbsorption
public import Gap.Angular.ActualW16ProfilePoint

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2600000 in
/-- The integrated time identity for the full finite spherical normal law. -/
theorem actual_sampled_time_aggregate {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    {ι : Type*} [Fintype ι]
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
    (hrm : ∀ i, Measurable (fun x => r x i)) (hνm : ∀ i, Measurable (fun x => ν x i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0) :
    let S := {x : Amb n | ‖x‖ = Real.sqrt n}
    let σ := B.law.comap (Subtype.val : S → Amb n)
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let E w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale h s
        (Real.exp w) x.val (sphereBivector n x.val (ν x i))).1
    let F w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale h s
        (Real.exp w) x.val (sphereBivector n x.val (ν x i))).2
    let z := Real.log T
    IntegrableOn (fun w => ∑ i, ∫ x,E w x i ∂σ) (Iic z) ∧
    IntegrableOn (fun w => ∑ i, ∫ x,F w x i ∂σ) (Iic z) ∧
    (1/1600:ℝ)*(∫ w in Iic z,∑ i,∫ x,E w x i ∂σ) ≤
      ∫ w in Iic z,∑ i,∫ x,F w x i ∂σ := by
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let σ := B.law.comap (Subtype.val : S → Amb n)
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let z := Real.log T
  let e (i : ι) (x : S) := sphereBivector n x.val (ν x i)
  let E w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).1
  let F w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).2
  have hrr (i : ι) (x : S) : r x i ∈ Icc (0:ℝ) 1 :=
    ⟨(hr x).1 i,(Finset.single_le_sum (fun j _ => (hr x).1 j) (Finset.mem_univ i)).trans_eq (hr x).2⟩
  have hem (i : ι) : Measurable (e i) := by
    let j : S → Amb n × Amb n := fun x => (x.val,ν x i)
    have hj : Measurable j :=
      (measurable_subtypeVal : Measurable (Subtype.val : S → Amb n)).prodMk (hνm i)
    have hk := sphereBivector_continuous (n := n) (f := (Prod.fst : Amb n × Amb n → Amb n))
      (g := (Prod.snd : Amb n × Amb n → Amb n)) continuous_fst continuous_snd
    have hkm : Measurable (fun y : Amb n × Amb n => sphereBivector n y.1 y.2) := hk.measurable
    have hjm : Measurable ((fun y : Amb n × Amb n => sphereBivector n y.1 y.2) ∘ j) := hkm.comp hj
    exact hjm
  have he (i : ι) (x : S) : ‖e i x‖ = 1 :=
    norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
  have hA (i : ι) :
      IntegrableOn (fun w => ∫ x,E w x i ∂σ) (Iic z) ∧
      IntegrableOn (fun w => ∫ x,F w x i ∂σ) (Iic z) ∧
      (1/1600:ℝ)*(∫ w in Iic z,∫ x,E w x i ∂σ) ≤ ∫ w in Iic z,∫ x,F w x i ∂σ :=
    actual_time_spatial_absorption_integrable B hc hcc hT₁ hCut hSmall (hem i) (he i) (hrm i) (hrr i)
  have hE : IntegrableOn (fun w => ∑ i, ∫ x,E w x i ∂σ) (Iic z) :=
    integrable_finsetSum _ fun i _ => (hA i).1
  have hF : IntegrableOn (fun w => ∑ i, ∫ x,F w x i ∂σ) (Iic z) :=
    integrable_finsetSum _ fun i _ => (hA i).2.1
  refine ⟨hE,hF,?_⟩
  change (1/1600:ℝ)*(∫ w in Iic z,∑ i,∫ x,E w x i ∂σ) ≤
    ∫ w in Iic z,∑ i,∫ x,F w x i ∂σ
  rw [integral_finsetSum _ (fun i _ => (hA i).1),integral_finsetSum _ (fun i _ => (hA i).2.1),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hA i).2.2

end YauGap.Moving
