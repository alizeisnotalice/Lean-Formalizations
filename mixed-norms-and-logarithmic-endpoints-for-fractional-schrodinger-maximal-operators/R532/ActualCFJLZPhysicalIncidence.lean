module
public import R532.ActualCFJLZIncidenceInterface

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Exact physical-to-unit-square crosswalk. The intercept is shifted
by the same affine change as the measure, and the frequency list is
evaluated at the true inverse image point. -/
theorem actual_physical_incidence {α:Type}
    (μ:Measure Plane)[IsFiniteMeasure μ](o:Plane){K H D d C:ℝ}
    (hK:2 ≤ K)(hH:0<H)(hHK:H ≤ K)(hD:2 ≤ D)(hd:0 ≤ d)(hC:0<C)
    (E B:Set Plane)(hE:MeasurableSet E)(hB:MeasurableSet B)(hBE:B⊆E)
    (hEsub:E⊆halfOpenSquare o (K^2))
    (hGrowth:∀c l,K  ≤  l → l ≤ K^2 → μ.real (E∩closedSquare c l) ≤ C*(l/K^2)^d)
    {η V δ cInc β A u F:ℝ}(hInc:CFJLZIncidenceAt d η V δ cInc)
    (hδ:0<δ)(hδD:1/H ≤ D*δ)(hβ:0 ≤ β)(hβd:β ≤ min d (2-d))(hηβ:η ≤ β)
    (hA:0<A)(hu:0<u)(hF:1 ≤ F)(hTwo:A ≤ u*δ^(-η^3))
    (v intercept:α → ℝ)(L:Plane → Finset α)(Bank:Finset α)
    (hList:∀z∈B,L z⊆Bank ∧ u ≤ (L z).card)
    (hLine:∀z∈B,∀t∈L z,|v t| ≤ V ∧ |z.1-z.2*v t-intercept t| ≤ F*δ*K^2)
    (hSep:∀z∈B,∀t∈L z,∀s∈L z,t≠s → 10*δ ≤ |v t-v s|)
    (hSlope:∀z∈B,∀x y:ℝ,δ  ≤  y-x → y-x ≤ 1 → 
      (((L z).filter (fun t=>v t∈Icc x y)).card:ℝ) ≤ A*(y-x)^β):
    cInc*δ^(2*η-d/2)*(A*δ^β)^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real B)/(C*D^d)  ≤ 
      F*(Bank.card:ℝ) :=by
  have hK0:0<K:=by linarith
  have hS:0<K^2:=sq_pos_of_pos hK0
  let N:=normalizedSquareMeasure μ o (K^2) B
  let P:=normalizedSquareSet o (K^2) B
  let b:=fun t=>(intercept t-o.1+o.2*v t)/K^2
  let L':Plane → Finset α:=fun z=>L (denormalizeSquare o (K^2) z)
  have hP:MeasurableSet P:=normalizedSquareSet_measurable o _ hB
  have hSub:P⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1:=normalizedSquareSet_sub o hS (hBE.trans hEsub)
  have hND:0<C*D^d:=mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  have hSlopeC:0<A*δ^β:=mul_pos hA (Real.rpow_pos_of_pos hδ _)
  have hGrowthN:∀ (y:Plane) (r:ℝ), δ  ≤  r → r ≤ 1 → N (physicalEuclideanBall y r) ≤ 
      ENNReal.ofReal ((C*D^d)*r^d):=by
    intro y r hr hr1
    exact normalizedSquare_frostman μ o hK hH hHK hD hd hC.le E B hE hB hBE hEsub hGrowth y
      (hδD.trans (mul_le_mul_of_nonneg_left hr (by linarith))) hr1
  have hLineN:∀z∈P,∀t∈L' z,|v t| ≤ V ∧ |z.1-z.2*v t-b t| ≤ F*δ:=by
    intro z hz t ht
    have hh:=hLine (denormalizeSquare o (K^2) z) hz t ht
    refine ⟨hh.1,?_⟩
    have hEq:z.1-z.2*v t-b t=
        ((denormalizeSquare o (K^2) z).1-(denormalizeSquare o (K^2) z).2*v t-intercept t)/(K^2):=by
      unfold b denormalizeSquare
      dsimp
      field_simp [hS.ne']
      ring
    rw [hEq,abs_div,abs_of_pos hS,div_le_iff₀ hS]
    exact hh.2
  have hWin (z:Plane)(hz:z∈P)(x y:ℝ)(hx:δ  ≤  y-x)(hy:y-x ≤ 1):
      (((L' z).filter (fun t=>v t∈Icc x y)).card:ℝ)  ≤  (A*δ^β)*((y-x)/δ)^(min d (2-d)) ∧
      (((L' z).filter (fun t=>v t∈Icc x y)).card:ℝ)  ≤  ((L' z).card:ℝ)*δ^(-η^3)*(y-x)^η :=
    slope_window_incidence_bounds hδ hβ hβd hηβ hA.le hu.le hTwo
      (hList _ hz).2 hx hy (hSlope _ hz x y hx hy)
  have Hinc:=hInc N P hP hSub (C*D^d) u (A*δ^β) F hND hu hSlopeC hF hGrowthN v b L' Bank
    (fun z hz=>hList _ hz) hLineN (fun z hz=>hSep _ hz)
    (fun z hz x y hx hy=>(hWin z hz x y hx hy).1)
    (fun z hz x y hx hy=>(hWin z hz x y hx hy).2)
  have hEq:N.real P=μ.real B:=by
    unfold Measure.real
    rw [normalizedSquareMeasure_total μ o hS hB]
  rw [hEq] at Hinc
  exact Hinc

end R532.CFJLZSelection
