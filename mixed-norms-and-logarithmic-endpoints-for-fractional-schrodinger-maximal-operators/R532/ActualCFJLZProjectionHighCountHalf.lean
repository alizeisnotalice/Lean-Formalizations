module
public import R532.ActualCFJLZProjectionHighCountMass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

/-- The factor one half in the sum of retained masses of (2.19)--(2.20).
The supplied incidence callback is the actual Lemma 2.3; the slope
counts and normalization hypotheses have their independent concrete
producers. All other averaging, witness selection and continuous radius
rounding occur inside this theorem. -/
theorem projection_retains_half_of_incidence_high_count (CLog n d η e δ₀ cInc D:ℝ)
    (hCL:0 ≤ CLog)(hη:0 ≤ η)(hδ:0<δ₀)(hcInc:0<cInc)(hD:0<D)(hGap:2*η<2*e):
    ∀ᶠK:ℝ in atTop,∀{α:Type}(μ:Measure Plane)[IsFiniteMeasure μ]
      (Pairs:Finset α)(E:α → Set Plane)(hE:∀i ∈ Pairs,MeasurableSet (E i))(v:α → ℝ)
      (P:Set Plane)(hP:MeasurableSet P)(hSub:∀i ∈ Pairs,E i⊆P)
      (H S R R₀ V U D₀ D₁ Dloss F κ B₁ B₂:ℝ)(N:ℕ)(m:ℕ)
      (hH:0<H)(hS:1 ≤ S)(hSK:S ≤ K)(hR:1 ≤ R)(hR₀:0 ≤ R₀)
      (hU:0<U)(hD₀:0<D₀)(hD₁:0<D₁)(hLoss:0<Dloss)(hF:1 ≤ F)(hFδ:1 ≤ F*δ₀)
      (hM:0<μ.real P)(hV:∀i ∈ Pairs,|v i| ≤ V)(hm:1+V ≤ m)
      (hBound:∀i,∀z ∈ E i,|z.1| ≤ R₀∧|z.2| ≤ R₀)
      (hTotal:∑i ∈ Pairs,μ.real (E i) ≤ D₀*U*μ.real P)
      (hLower:U*μ.real P/Dloss ≤ ∑i ∈ Pairs,μ.real (E i))
      (hUp:∀z ∈ P,((Pairs.filter (fun i=>z ∈ E i)).card:ℝ) ≤ D₁*U)
      (hLog:let D₂:=2*(N+2:ℝ)*Dloss
        (2*D₂)^(3/2:ℝ)*(2*D₂*D₁*(F*(((2*(m:ℝ)+1)^2*5)*D₀))) ≤ CLog*(Real.log K)^n)
      (C:Option ℝ → ℝ)
      (hTests:∀q ∈ projectionTests R N,0<C q ∧ projectionTestBound B₁ B₂ q=
        K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*C q*S^(-(q.elim d (fun _=>1))/2))
      (hInc₁:CFJLZIncidenceAt 1 η V (δ₀/S) cInc)
      (hInc₂:CFJLZIncidenceAt d η V (δ₀/S) cInc)
      (hGrowth:∀q ∈ projectionTests R N,∀Q:GridIndex,∀P'⊆P,MeasurableSet P' → ∀y ρ,δ₀/S ≤ ρ → ρ ≤ 1 → 
        normalizedSquareMeasure μ (gridOrigin (0,0) (S^2*projectionTestRadius R q) Q) (S^2*projectionTestRadius R q)
          (P'∩gridSquare (0,0) (S^2*projectionTestRadius R q) Q) (physicalEuclideanBall y ρ) ≤ 
            ENNReal.ofReal (C q*ρ^(q.elim d (fun _=>1))))
      (hSep:∀q ∈ projectionTests R N,∀z ∈ P,∀i ∈ projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z,
        ∀j ∈ projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z,i≠j → 10*(δ₀/S) ≤ |v i-v j|)
      (hCount:∀q ∈ projectionTests R N,∀z ∈ P,∀x y:ℝ,δ₀/S ≤ y-x → y-x ≤ 1 → 
        (((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).filter (fun i=>-v i ∈ Icc x y)).card:ℝ) ≤ 
          (D*H^κ)*((y-x)/(δ₀/S))^(min (q.elim d (fun _=>1)) (2-q.elim d (fun _=>1))))
      (hEnds:∀q ∈ projectionTests R N,∀z ∈ P,U/(2*(2*(N+2:ℝ)*Dloss)) ≤ ((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).card:ℝ) → ∀x y:ℝ,δ₀/S ≤ y-x → y-x ≤ 1 → 
        (((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).filter (fun i=>-v i ∈ Icc x y)).card:ℝ) ≤ 
          ((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).card:ℝ)*(δ₀/S)^(-η^3)*(y-x)^η),
      (∑i ∈ Pairs,μ.real (E i))/2 ≤ 
        ∑i ∈ Pairs,μ.real (projectionRetained (μ.restrict (E i)) (v i) S R B₁ B₂ N (E i)) :=by
  have hNo₁:=projection_incidence_scalar_impossible CLog n 1 η e δ₀ cInc D hCL hη hδ hcInc hD hGap
  have hNo₂:=projection_incidence_scalar_impossible CLog n d η e δ₀ cInc D hCL hη hδ hcInc hD hGap
  filter_upwards [hNo₁,hNo₂,eventually_ge_atTop (1:ℝ)] with K hNo₁ hNo₂ hK α μ _ Pairs E hE v P hP hSub H S R R₀ V U D₀ D₁ Dloss F κ B₁ B₂ N m hH hS hSK hR hR₀ hU hD₀ hD₁ hLoss hF hFδ hM hV hm hBound hTotal hLower hUp hLog C hTests hInc₁ hInc₂ hGrowth hSep hCount hEnds
  by_contra! hFail
  have hUpos:0<U*μ.real P/Dloss:=by positivity
  obtain ⟨q,hq,hBad⟩:=projection_choose_large_violation Pairs μ E hE v S R B₁ B₂ N hUpos hLower hFail
  let D₂:=2*(N+2:ℝ)*Dloss
  have hD₂:0<D₂:=by unfold D₂;positivity
  have hBad':U*μ.real P/D₂ ≤ ∫z,((projectionBadPairs Pairs μ E v S (projectionTestRadius R q) (projectionTestBound B₁ B₂ q) z).card:ℝ)∂μ:=by
    convert hBad using 1
    unfold D₂
    rw [div_div]
    congr 1
    ring
  have hInc:CFJLZIncidenceAt (q.elim d (fun _=>1)) η V (δ₀/S) cInc:=by
    cases q
    · exact hInc₂
    · exact hInc₁
  have hr:0<projectionTestRadius R q:=lt_of_lt_of_le (by norm_num) (projectionTests_properties hR N q hq).1
  have hScalar:=projection_bad_test_power_high_count μ Pairs E hE v P hP hSub (by linarith:0<K) hH hS hr hR₀ hU
    hD₀ hD₁ hD₂ (hTests q hq).1 hδ hcInc hD hF hFδ hM hV m hm hBound hTotal hUp
    (projectionTestBound B₁ B₂ q) (hTests q hq).2 hBad' hInc (hGrowth q hq) (hSep q hq) (hCount q hq) (hEnds q hq)
  dsimp at hScalar hLog
  have hL₁:0<2*D₂:=by positivity
  have hL₂:0<2*D₂*D₁*(F*(((2*(m:ℝ)+1)^2*5)*D₀)):=by positivity
  have hS0:0<S:=by linarith
  cases q with
  | none =>
    exact hNo₂ S U (μ.real P) _ _ hS0 hSK hU hM hL₁ hL₂ hLog hScalar
  | some r =>
    exact hNo₁ S U (μ.real P) _ _ hS0 hSK hU hM hL₁ hL₂ hLog hScalar

end R532.CFJLZSelection
