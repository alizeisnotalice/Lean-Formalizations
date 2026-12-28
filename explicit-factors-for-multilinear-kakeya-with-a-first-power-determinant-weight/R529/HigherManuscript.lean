module
public import R529.HigherAssembly

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Literal Section 8 theorem. All input densities, all positive finite
BL data with common almost-everywhere set, all translated affine planes,
and every regular algebraic portion are quantified. The nonnegative
integrals and best BL constant are in ENNReal; every factor has finite
values and the uniform constant is finite. -/
theorem actual_manuscript_higher :
    ∃ C:ℕ→ℝ→ℝ≥0∞,(∀n q,1<q→0<C n q ∧ C n q<∞) ∧
      ∀n:ℕ,0<n→∀F:Coord n→ℝ,
      Integrable F volume→(∀ᵐx ∂(volume:Measure (Coord n)),0≤F x)→(∫x,F x)=1→
      ∃G:∀k:ℕ,Coord n×Plane n k→ℝ≥0∞,
      (∀k,Measurable (G k)) ∧ (∀k p,G k p<∞) ∧
      (∀k,0<k→∀(E:Plane n k)(y:Space n),(∫⁻x in affinePlaneSet E y,G k (x.ofLp,E) ∂μHE[k])≤1) ∧
      (∀k m,0<k→∀(hm:m+k=n)(Q:Fin m→Poly n)(S:Set (Space n)),S⊆polynomialRegular Q→
        (∫⁻x in S,G k (x.ofLp,tangentPlane (polynomialFiberMap Q) hm x) ∂μHE[k])≤
          ((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)) ∧
      (∀ᵐx ∂(volume:Measure (Coord n)),∀m:ℕ,∀k:Fin m→ℕ,∀E:∀i:Fin m,Plane n (k i),∀p:Fin m→ℝ,
        (∀i,0<k i)→(∀i,0<p i)→1<∑i,p i→∑i,p i*((n:ℝ)-(k i:ℝ))=n→
        ENNReal.ofReal (F x)^((∑i,p i)-1)*(blConstant E p)⁻¹≤
          C n (∑i,p i)*∏i,G (k i) (x,E i)^(p i)):=by
  let C:=fun n q=>1+higherFinalConstant n q
  refine ⟨C,fun n q hq=>⟨by dsimp [C];positivity,ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,higherFinalConstant_finite n hq⟩⟩,?_⟩
  intro n hn F hF hnon hmass
  let r:Residual n:={
    value:=fun x=>max (F x) 0
    nonneg:=fun x=>le_max_right _ _
    integrable:=by
      apply hF.congr
      filter_upwards [hnon] with x hx
      exact (max_eq_left hx).symm}
  have he:r.value=ᵐ[volume]F:=by
    filter_upwards [hnon] with x hx
    exact max_eq_left hx
  have hr:∫x,r.value x=1:=(integral_congr_ae he).trans hmass
  obtain ⟨G,hG,hfin,hplane,halg,hBL⟩:=actual_higher_factorization_nonneg hn r hr
  refine ⟨G,hG,hfin,hplane,?_,?_⟩
  · intro k m hk hm Q S hS
    exact (lintegral_mono_set hS).trans (halg k m hk hm Q)
  · filter_upwards [he,hBL] with x hx hpt
    intro m k E p hk hp hq hscale
    have H:=hpt m k E p hk hp hq hscale
    rw [hx] at H
    exact H.trans (mul_le_mul' (le_add_of_nonneg_left (by norm_num)) le_rfl)

end
end R529
