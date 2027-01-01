module

public import Gap.Endpoint.RetainedMarker
public import Gap.Endpoint.ObstacleDefectBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection
open scoped ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual base positive marker in (P:10), with its physical `L²`
representative. -/
def positiveObstacleMarker (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (θ : ℝ)
    (u : RoundDomain n) : Lp ℝ 2 (weighted ρ) :=
  obstacleValueResolvent hn p h hs (half_pos hε)
    (Lp.posPart (weightedH2Value p u-Lp.const 2 (weighted ρ) (2*θ)))

/-- Retain the actual base obstacle marker, with the exact amplitude,
positive-part resolvent, obstacle value and majorant constraints in (P:10).
The errors are the physical signed obstacle residuals and mask mass error. -/
theorem physical_obstacle_retained_marker (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε θ XBound K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hθ : 0 ≤ θ) (hK : 0 < K)
    (hδ : 2*θ+(ε/2)*XBound ≤ 1/16)
    (indices : Finset ℕ) (a M : Amb n → ℝ) (ha : Measurable a) (hM : Measurable M)
    (q uPos uNeg : ℕ → RoundDomain n)
    (hZPos : ∀ i ∈ indices, ∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (q i-uPos i) x)
    (hZNeg : ∀ i ∈ indices, ∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (-q i-uNeg i) x)
    (hX : ∀ i ∈ indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤ XBound) :
    let V := weightedH2Value p
    let F := fun i => positiveObstacleMarker hn p h hs hε θ (uPos i)
    let B i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}
    let Y i := {x | x ∈ B i ∧ 1/2 ≤ F i x ∧ 1/2 ≤ V (uPos i) x ∧ M x ≤ K*amplitudeLevel i}
    let E i x := |V (q i) x-a x/amplitudeLevel i|+V (q i-uPos i) x+V (-q i-uNeg i) x
    let w i := ENNReal.ofReal (amplitudeLevel i)^2
    (∀ i ∈ indices, MeasurableSet (Y i)) ∧
    (∑ i ∈ indices, w i*(weighted ρ) (B i)) ≤ (∑ i ∈ indices, w i*(weighted ρ) (Y i)) +
      64*(∑ i ∈ indices, w i*∫⁻ x in B i, ENNReal.ofReal ((E i x)^2) ∂weighted ρ) +
        ENNReal.ofReal (K⁻¹)^2*(∫⁻ x, ENNReal.ofReal ((M x)^2) ∂weighted ρ) := by
  let τ := weighted ρ
  let V := weightedH2Value p
  let P := obstacleValueResolvent hn p h hs (half_pos hε)
  let F i := positiveObstacleMarker hn p h hs hε θ (uPos i)
  let gp i := Lp.posPart (V (uPos i)-Lp.const 2 τ (2*θ))
  let gm i := Lp.posPart (V (uNeg i)-Lp.const 2 τ (2*θ))
  have hPos (f : RoundDomain n) (hf : ∀ᵐ x ∂τ, 0 ≤ obstacleZ p h s ε f x) :
      ∀ᵐ x ∂τ, 0 ≤ V f x := by
    have hZ : ∀ᵐ x ∂τ, obstacleZ p h s ε (-f) x ≤ 0 := by
      rw [map_neg]
      filter_upwards [hf,Lp.coeFn_neg (obstacleZ p h s ε f)] with x hxf hxn
      rw [hxn]
      exact neg_nonpos.mpr hxf
    have hZ' := obstacleZ_nonpos_implies_value_nonpos hn p h hs.le hε.le hZ
    change ∀ᵐ x ∂τ, V (-f) x ≤ 0 at hZ'
    rw [map_neg] at hZ'
    filter_upwards [hZ',Lp.coeFn_neg (V f)] with x hxf hxn
    rw [hxn] at hxf
    exact neg_nonpos.mp hxf
  have hPoint (i : ℕ) (hi : i ∈ indices) : ∀ᵐ x ∂τ,
      0 ≤ V (q i-uPos i) x ∧ 0 ≤ V (-q i-uNeg i) x ∧
      V (uPos i) x = V (q i) x-V (q i-uPos i) x ∧
      V (q i) x-(2*(V (q i-uPos i) x+V (-q i-uNeg i) x)+1/16) ≤ F i x := by
    have hApprox := (actual_signed_obstacle_resolvent_error hn p h hs hε hθ (q i) (uPos i) (uNeg i)
      (hZPos i hi) (hZNeg i hi) (hX i hi)).2
    have hNonneg : 0 ≤ gm i := (Lp.coeFn_nonneg _).mp (by
      filter_upwards [Lp.coeFn_posPart (V (uNeg i)-Lp.const 2 τ (2*θ))] with x hx
      rw [hx]
      exact le_max_right _ _)
    have hCut : gp i-gm i ≤ gp i := sub_le_self _ hNonneg
    have hUp := obstacleValueResolvent_mono hn p h hs (half_pos hε) ((Lp.coeFn_le _ _).mpr hCut)
    have hSub : V (q i-uPos i) =ᵐ[τ] fun x => V (q i) x-V (uPos i) x := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hApprox,hUp,hSub,hPos (q i-uPos i) (hZPos i hi),
      hPos (-q i-uNeg i) (hZNeg i hi)] with x happ hup hsub hpos hneg
    change |P (gp i-gm i) x - V (q i) x| ≤
      2*(V (q i-uPos i) x+V (-q i-uNeg i) x)+2*θ+(ε/2)*XBound at happ
    change P (gp i-gm i) x ≤ F i x at hup
    change V (q i-uPos i) x = V (q i) x-V (uPos i) x at hsub
    exact ⟨hpos,hneg,by linarith only [hsub],by linarith only [(abs_le.mp happ).1,hδ,hup]⟩
  exact retained_marker_mass_lower τ indices a M (fun i => ⇑(V (q i))) (fun i => ⇑(V (uPos i)))
    (fun i => ⇑(F i)) (fun i => ⇑(V (q i-uPos i))) (fun i => ⇑(V (-q i-uNeg i))) ha hM
    (fun i _ => (Lp.stronglyMeasurable (V (q i))).measurable)
    (fun i _ => (Lp.stronglyMeasurable (V (uPos i))).measurable)
    (fun i _ => (Lp.stronglyMeasurable (F i)).measurable)
    (fun i _ => (Lp.stronglyMeasurable (V (q i-uPos i))).measurable)
    (fun i _ => (Lp.stronglyMeasurable (V (-q i-uNeg i))).measurable) hK hPoint

end YauGap.Endpoint
