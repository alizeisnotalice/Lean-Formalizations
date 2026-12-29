module
public import R532.ActualCFJLZProjectionLargeViolation

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

/-- One selected test cannot violate on the stated mass. Its conclusion
is the exact signed power comparison; the independent two-ends incidence
theorem is the sole external numerical input. -/
theorem projection_bad_test_power_high_count {α:Type}(μ:Measure Plane)[IsFiniteMeasure μ]
    (Pairs:Finset α)(E:α → Set Plane)(hE:∀i ∈ Pairs,MeasurableSet (E i))(v:α → ℝ)
    (P:Set Plane)(hP:MeasurableSet P)(hSub:∀i ∈ Pairs,E i⊆P)
    {K H S r R V U D₀ D₁ D₂ C d η δ₀ cInc D F e κ:ℝ}
    (hK:0<K)(hH:0<H)(hS:1 ≤ S)(hr:0<r)(hR:0 ≤ R)(hU:0<U)
    (hD₀:0<D₀)(hD₁:0<D₁)(hD₂:0<D₂)(hC:0<C)(hδ₀:0<δ₀)(hcInc:0<cInc)(hD:0<D)
    (hF:1 ≤ F)(hFδ:1 ≤ F*δ₀)(hM:0<μ.real P)
    (hV:∀i ∈ Pairs,|v i| ≤ V)(m:ℕ)(hm:1+V ≤ m)
    (hBound:∀i,∀z ∈ E i,|z.1| ≤ R∧|z.2| ≤ R)
    (hTotal:∑i ∈ Pairs,μ.real (E i) ≤ D₀*U*μ.real P)
    (hUp:∀z ∈ P,((Pairs.filter (fun i=>z ∈ E i)).card:ℝ) ≤ D₁*U)
    (B:ℝ)(hB:B=K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*C*S^(-d/2))
    (hBad:U*μ.real P/D₂ ≤ ∫z,((projectionBadPairs Pairs μ E v S r B z).card:ℝ)∂μ)
    (hInc:CFJLZIncidenceAt d η V (δ₀/S) cInc)
    (hGrowth:∀Q:GridIndex,∀P'⊆P,MeasurableSet P' → ∀y ρ,δ₀/S ≤ ρ → ρ ≤ 1 → 
      normalizedSquareMeasure μ (gridOrigin (0,0) (S^2*r) Q) (S^2*r)
        (P'∩gridSquare (0,0) (S^2*r) Q) (physicalEuclideanBall y ρ) ≤ ENNReal.ofReal (C*ρ^d))
    (hSep:∀z ∈ P,∀i ∈ projectionBadPairs Pairs μ E v S r B z,
      ∀j ∈ projectionBadPairs Pairs μ E v S r B z,i≠j → 10*(δ₀/S) ≤ |v i-v j|)
    (hCount:∀z ∈ P,∀x y:ℝ,δ₀/S ≤ y-x → y-x ≤ 1 → 
      (((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i ∈ Icc x y)).card:ℝ) ≤ 
        (D*H^κ)*((y-x)/(δ₀/S))^(min d (2-d)))
    (hEnds:∀z ∈ P,U/(2*D₂) ≤ ((projectionBadPairs Pairs μ E v S r B z).card:ℝ) → ∀x y:ℝ,δ₀/S ≤ y-x → y-x ≤ 1 → 
      (((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i ∈ Icc x y)).card:ℝ) ≤ 
        ((projectionBadPairs Pairs μ E v S r B z).card:ℝ)*(δ₀/S)^(-η^3)*(y-x)^η):
    let L₁:=2*D₂
    let L₂:=2*D₂*D₁*(F*(((2*(m:ℝ)+1)^2*5)*D₀))
    (cInc*δ₀^(2*η-d/2)*D^(-1/2:ℝ))*K^(2*e)*S^(-2*η)*U*μ.real P/(L₁^(3/2:ℝ)*L₂) ≤ U*μ.real P :=by
  dsimp
  let M:=μ.real P
  let L₁:=2*D₂
  let L₂:=2*D₂*D₁
  let C₀:=F*(((2*(m:ℝ)+1)^2*5)*D₀)
  have hM':0<M:=hM
  have hS0:0<S:=by linarith
  have hF0:0<F:=by linarith
  have hB0:0<B:=by rw [hB];positivity
  have hL₁:0<L₁:=by unfold L₁;positivity
  have hL₂:0<L₂:=by unfold L₂;positivity
  have hC₀:0<C₀:=by unfold C₀;positivity
  obtain ⟨P₂,hP₂,hP₂sub,hP₂mass,hP₂count⟩:=projection_large_bad_set Pairs μ E hE v S r B P hP
    hSub (mul_pos hD₁ hU) (by positivity : 0<U*M/D₂) hM hUp hBad
  have hCountLow:∀z ∈ P₂,U/L₁ ≤ ((projectionBadPairs Pairs μ E v S r B z).card:ℝ):=by
    intro z hz
    have hh:=hP₂count z hz
    change U*M/D₂/(2*M) ≤ _ at hh
    convert hh using 1
    unfold L₁
    field_simp [hM'.ne',hD₂.ne']
  have hP₂mass':M/L₂ ≤ μ.real P₂:=by
    apply le_trans _ hP₂mass
    change M/L₂ ≤ U*M/D₂/(2*(D₁*U))
    unfold L₂
    field_simp [hD₁.ne',hD₂.ne',hU.ne']
    exact le_rfl
  have hFδ':1/S ≤ F*(δ₀/S):=by rw [show F*(δ₀/S)=F*δ₀/S by ring];exact div_le_div_of_nonneg_right hFδ hS0.le
  have hI:=projection_violation_incidence μ Pairs E v hS hr hR hB0.le hV m hm hBound P₂ hP₂
    (div_pos hδ₀ hS0) hcInc hC (div_pos hU hL₁)
    (mul_pos hD (Real.rpow_pos_of_pos hH _)) hF hFδ' hInc
    (fun Q y ρ hρ hρ'=>hGrowth Q P₂ hP₂sub hP₂ y ρ hρ hρ') hCountLow
    (fun z hz=>hSep z (hP₂sub hz)) (fun z hz=>hCount z (hP₂sub hz)) (fun z hz=>hEnds z (hP₂sub hz) (hCountLow z hz))
  have hcoef:0 ≤ B*cInc*(δ₀/S)^(2*η-d/2)*(D*H^κ)^(-1/2:ℝ)*(U/L₁)^(3/2:ℝ):=by positivity
  have hMassI:B*cInc*(δ₀/S)^(2*η-d/2)*(D*H^κ)^(-1/2:ℝ)*(U/L₁)^(3/2:ℝ)*(M/L₂)/C ≤ C₀*U*M:=by
    calc
      _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP₂mass' hcoef) hC.le
      _ ≤ _:=hI
      _ ≤ F*(((2*(m:ℝ)+1)^2*5)*(D₀*U*M)):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTotal (by positivity)) hF0.le
      _=_:=by unfold C₀;ring
  rw [hB,projection_incidence_scalar_identity hK hH hS0 hU hM hC hD hδ₀ hL₁ hL₂] at hMassI
  change _/(L₁^(3/2:ℝ)*(L₂*C₀)) ≤ U*M
  rw [←mul_assoc,←div_div]
  exact (div_le_div_of_nonneg_right hMassI hC₀.le).trans_eq (by field_simp [hC₀.ne'])

end R532.CFJLZSelection
