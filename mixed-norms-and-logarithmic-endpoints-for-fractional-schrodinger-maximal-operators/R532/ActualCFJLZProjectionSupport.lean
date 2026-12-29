module
public import R532.ActualCFJLZPairSlopeControl

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def projectionGeomConstant (δ₀:ℝ):ℝ:=max 4 (1/δ₀)

theorem projectionGeomConstant_bounds {δ₀:ℝ}(hδ:0<δ₀):
    4≤projectionGeomConstant δ₀∧1≤projectionGeomConstant δ₀*δ₀:=by
  refine ⟨le_max_left _ _,?_⟩
  have H:=mul_le_mul_of_nonneg_right (le_max_right 4 (1/δ₀)) hδ.le
  rw [one_div,inv_mul_cancel₀ hδ.ne'] at H
  simpa [projectionGeomConstant,one_div] using H

def projectionPhysicalC (δ₀ Cg H S M ζ d:ℝ)(q:Option ℝ):ℝ:=
  q.elim (Cg*M*H^ζ*(projectionGeomConstant δ₀)^d) (fun r=>projectionGeomConstant δ₀*S^2*r)

def projectionPhysicalB1 (δ₀ K H S U κ e:ℝ):ℝ:=
  projectionGeomConstant δ₀*(K^(2*e)*H^(κ/2)*S^(3/2:ℝ)*U^(-1/2:ℝ))

def projectionPhysicalB2 (δ₀ Cg K H S U M κ ζ d e:ℝ):ℝ:=
  (Cg*(projectionGeomConstant δ₀)^d)*(K^(2*e)*H^(ζ+κ/2)*M*S^(-d/2)*U^(-1/2:ℝ))

theorem projectionPhysicalB_positive {δ₀ Cg K H S U M κ ζ d e:ℝ}
    (hδ:0<δ₀)(hCg:0<Cg)(hK:0<K)(hH:0<H)(hS:0<S)(hU:0<U)(hM:0<M):
    0<projectionPhysicalB1 δ₀ K H S U κ e ∧ 0<projectionPhysicalB2 δ₀ Cg K H S U M κ ζ d e:=by
  have hD:0<projectionGeomConstant δ₀:=by linarith [(projectionGeomConstant_bounds hδ).1]
  unfold projectionPhysicalB1 projectionPhysicalB2
  exact ⟨by positivity,by positivity⟩

theorem physicalProjection_tests_identity {δ₀ Cg K H S U M κ ζ d e:ℝ}
    (hδ:0<δ₀)(hCg:0<Cg)(hK:0<K)(hH:0<H)(hS:0<S)(hU:0<U)(hM:0<M)
    (q:Option ℝ)(hq:∀r,q=some r→0<r):
    0<projectionPhysicalC δ₀ Cg H S M ζ d q∧
    projectionTestBound (projectionPhysicalB1 δ₀ K H S U κ e) (projectionPhysicalB2 δ₀ Cg K H S U M κ ζ d e) q=
      K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*projectionPhysicalC δ₀ Cg H S M ζ d q*S^(-(q.elim d (fun _=>1))/2):=by
  have hD:0<projectionGeomConstant δ₀:=by linarith [(projectionGeomConstant_bounds hδ).1]
  cases q with
  | none=>
    dsimp [projectionPhysicalC,projectionTestBound,projectionPhysicalB2]
    refine ⟨by positivity,?_⟩
    rw [Real.rpow_add hH]
    ring
  | some r=>
    have hr:=hq r rfl
    dsimp [projectionPhysicalC,projectionTestBound,projectionPhysicalB1]
    refine ⟨by positivity,?_⟩
    have hPow:S^2*S^(-(1:ℝ)/2)=S^(3/2:ℝ):=by
      rw [←Real.rpow_natCast,←Real.rpow_add hS]
      congr 1
      norm_num
    rw [show K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*(projectionGeomConstant δ₀*S^2*r)*S^(-(1:ℝ)/2)=
      K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*projectionGeomConstant δ₀*r*(S^2*S^(-(1:ℝ)/2)) by ring,hPow]
    ring

/-- Exact normalized Frostman data for both tests of (2.19),(2.20)
derived from actual original spatial 1-growth and actual (2.9). -/
theorem physicalProjection_growth (μ:Measure Plane)[IsFiniteMeasure μ]
    (P:Set Plane)(hP:MeasurableSet P)(o:Plane){K H S d ζ Cg δ₀:ℝ}
    (hK:2≤K)(hH:0<H)(hS:1≤S)(hSK:S≤K)(hd:0≤d)(hCg:0<Cg)(hδ:0<δ₀)
    (hSub:P⊆halfOpenSquare o (K^2))
    (hL:∀c l,1≤l→μ.real (closedSquare c l)≤l)
    (hD:∀c l,K≤l→l≤K^2→μ.real (P∩closedSquare c l)≤
      Cg*μ.real P*H^ζ*(l/K^2)^d)
    (N:ℕ)(q:Option ℝ)(hq:q∈projectionTests (2*(K/S)^2) N)
    (Q:GridIndex)(P':Set Plane)(hP':P'⊆P)(hP'M:MeasurableSet P')
    (y:Plane)(ρ:ℝ)(hρ:δ₀/S≤ρ)(hρ1:ρ≤1):
    normalizedSquareMeasure μ (gridOrigin (0,0) (S^2*projectionTestRadius (2*(K/S)^2) q) Q)
      (S^2*projectionTestRadius (2*(K/S)^2) q)
      (P'∩gridSquare (0,0) (S^2*projectionTestRadius (2*(K/S)^2) q) Q)
      (physicalEuclideanBall y ρ) ≤ ENNReal.ofReal (projectionPhysicalC δ₀ Cg H S (μ.real P) ζ d q*ρ^(q.elim d (fun _=>1))):=by
  have hK0:0<K:=by linarith
  have hS0:0<S:=by linarith
  have hR:1≤2*(K/S)^2:=by
    have H:1≤K/S:=(le_div_iff₀ hS0).mpr (by simpa using hSK)
    nlinarith
  let D:=projectionGeomConstant δ₀
  have hD4:4≤D:=(projectionGeomConstant_bounds hδ).1
  have hD1:1≤D*δ₀:=(projectionGeomConstant_bounds hδ).2
  have hD0:0<D:=by linarith
  have hδS:=div_pos hδ hS0
  cases q with
  | none=>
    let W:=S^2*(2*(K/S)^2)
    have hW:W=2*K^2:=by unfold W;field_simp <;> ring
    change normalizedSquareMeasure μ (gridOrigin (0,0) W Q) W (P'∩gridSquare (0,0) W Q) (physicalEuclideanBall y ρ) ≤ _
    have hW0:0<W:=by rw [hW];positivity
    have h1:1/K≤D*(δ₀/S):=by
      calc
        _≤1/S:=one_div_le_one_div_of_le hS0 hSK
        _≤(D*δ₀)/S:=div_le_div_of_nonneg_right hD1 hS0.le
        _=_:=by ring
    have h2:2*W/K^2≤D:=by rw [hW,show 2*(2*K^2)/K^2=4 by field_simp <;> ring];exact hD4
    have H:=projection_frost_dimension μ o (gridOrigin (0,0) W Q) hK hW0 hD0 hδS h1 h2 hd
      (show 0≤Cg*μ.real P*H^ζ by positivity [measureReal_nonneg (μ:=μ) (s:=P)]) P
      (P'∩gridSquare (0,0) W Q) hP (hP'M.inter (gridSquare_measurable _ _ _))
      (inter_subset_left.trans hP') hSub hD y hρ
    exact H
  | some r=>
    have hr:1≤r:=(projectionTests_properties hR N (some r) hq).1
    let W:=S^2*r
    change normalizedSquareMeasure μ (gridOrigin (0,0) W Q) W (P'∩gridSquare (0,0) W Q) (physicalEuclideanBall y ρ) ≤ _
    have hW0:0<W:=by unfold W;positivity
    have h1:1≤D*(δ₀/S)*W:=by
      have hSr:1≤S*r:=by nlinarith
      have H:=mul_le_mul hD1 hSr (by norm_num) (by positivity)
      have HH:1≤D*δ₀*(S*r):=by simpa using H
      exact HH.trans_eq (by unfold W;field_simp <;> ring)
    have H:=projection_frost_linear μ hL (gridOrigin (0,0) W Q) hW0 (by linarith:2≤D) hδS h1
      (P'∩gridSquare (0,0) W Q) (hP'M.inter (gridSquare_measurable _ _ _)) y hρ
    simpa [projectionPhysicalC,projectionGeomConstant,D,W,Real.rpow_one,mul_assoc] using H

end R532.CFJLZSelection
