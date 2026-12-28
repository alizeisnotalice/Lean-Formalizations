module
public import R529.AreaMultiplicity
public import R529.FiberPolynomialCount

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset Matrix
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n m k d:ℕ}

def targetRadius (p:RowSample n d)(R:ℝ):ℝ:=if p.1=0 then 1 else R

def targetBox (p:Fin k→RowSample n d)(R:ℝ):Set (Space k):=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i=>Set.Icc (-targetRadius (p i) R) (targetRadius (p i) R))

lemma targetBox_measurable (p:Fin k→RowSample n d)(R:ℝ):MeasurableSet (targetBox p R):=
  (MeasurableSet.univ_pi (fun i=>measurableSet_Icc)).preimage
    (PiLp.continuous_ofLp 2 (fun _:Fin k=>ℝ)).measurable

lemma targetBox_volume (p:Fin k→RowSample n d){R:ℝ}(hR:0≤R):
    volume (targetBox p R)=∏i,ENNReal.ofReal (2*targetRadius (p i) R):=by
  unfold targetBox
  rw [(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage (MeasurableSet.univ_pi (fun i=>measurableSet_Icc)).nullMeasurableSet,
    volume_pi_pi]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Real.volume_Icc]
  congr 1
  ring

lemma ae_nonzero_coordinates (k:ℕ):
    ∀ᵐ t ∂(volume:Measure (Space k)),∀i,t i≠0:=by
  have h:∀ i:Fin k,∀ᵐ t:Coord k ∂volume,t i≠0:=by
    intro i
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _:Fin k=>(volume:Measure ℝ)) i 0
  have H:∀ᵐ t:Coord k ∂volume,∀i,t i≠0:=ae_all_iff.mpr h
  exact (PiLp.volume_preserving_ofLp (Fin k)).quasiMeasurePreserving.ae H

def polynomialRegular (Q:Fin m→Poly n):Set (Space n):=
  {x|polynomialFiberMap Q x=0 ∧ x∈regularDomain (polynomialFiberMap Q)}

lemma polynomialRegular_measurable (Q:Fin m→Poly n):MeasurableSet (polynomialRegular Q):=by
  change MeasurableSet ({x|polynomialFiberMap Q x=0}∩regularDomain (polynomialFiberMap Q))
  apply MeasurableSet.inter
  · exact (measurableSet_singleton (0:Space m)).preimage (polynomialFiberMap_smooth Q).continuous.measurable
  · exact (regularDomain_open (polynomialFiberMap Q) ((polynomialFiberMap_smooth Q).of_le (by simp))).measurableSet

def rowGate (A:RadialMatrix n d)(p:Fin k→RowSample n d)(x:Space n):Prop:=
  ∀ i,(p i).1=0→|rowComponent A (p i) x|≤1

lemma rowGate_measurable (A:RadialMatrix n d)(hA:IsUnit A)(p:Fin k→RowSample n d):
    MeasurableSet {x|rowGate A p x}:=by
  have he:{x|rowGate A p x}=⋂i:Fin k, {x|(p i).1=0→|rowComponent A (p i) x|≤1}:=by
    ext x; simp [rowGate]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases h:(p i).1=0
  · simpa [h] using measurableSet_le (continuous_abs.measurable.comp (rowComponent_smooth A hA (p i)).continuous.measurable) (measurable_const (a:=(1:ℝ)))
  · simp [h]

lemma projectedDet_row_smul (E:Plane n k)(u:Fin k→Space n)(c:Fin k→ℝ)(hc:∀i,0≤c i):
    projectedDet E (fun i=>c i•u i)=(∏i,c i)*projectedDet E u:=by
  rw [projectedDet_frame,projectedDet_frame]
  have H:frameEntries (fun i=>c i•u i) (planeFrame E)=
      Matrix.diagonal c*frameEntries u (planeFrame E):=by
    ext i j
    simp [frameEntries,Matrix.diagonal_mul,real_inner_smul_left]
  rw [H,Matrix.det_mul,Matrix.det_diagonal,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun i _=>hc i)]

def rowMultiplierConst (a:ℝ)(p:RowSample n d):ℝ:=if p.1=0 then 1 else a

lemma sampleRow_scale (A:RadialMatrix n d)(a:ℝ)(x:Coord n)(p:RowSample n d):
    sampleRow A a x p=rowMultiplierConst a p•sampleRow A 1 x p:=by
  obtain ⟨tag,z,Z⟩:=p
  refine Fin.cases ?_ (fun j=>?_) tag
  · simp [sampleRow_zero,rowMultiplierConst]
  · simp [sampleRow_succ,rowMultiplierConst]

/-- The genuine fixed-parameter area count, including all zero target
hyperplanes only through their actual Lebesgue nullity. -/
theorem actual_fixed_sample_area (hm:m+k=n)(Q:Fin m→Poly n)
    (A:RadialMatrix n d)(hA:IsUnit A)(p:Fin k→RowSample n d)
    (S:Set (Space n))(hS:MeasurableSet S)(hSub:S⊆polynomialRegular Q)
    (R:ℝ)(hR:0≤R)(hRad:∀x∈S,‖x‖≤R):
    let T:=S∩{x|rowGate A p x}
    (∫⁻x in T,ENNReal.ofReal (projectedDet (tangentPlane (polynomialFiberMap Q) hm x)
      (fun i=>sampleRow A 1 x.ofLp (p i))) ∂μHE[k])≤
      (2:ℝ≥0∞)^(k+1)*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)*
        ((∏i:Fin k,(rowDegree (p i)+1):ℕ):ℝ≥0∞)*volume (targetBox p R):=by
  let V:=polynomialFiberMap Q
  let U:=rowComponentMap A p
  let T:=S∩{x|rowGate A p x}
  have hTm:MeasurableSet T:=hS.inter (rowGate_measurable A hA p)
  have hTG:∀x∈T,U x∈targetBox p R:=by
    intro x hx
    change ∀i∈(Set.univ:Set (Fin k)),U x i∈Set.Icc (-targetRadius (p i) R) (targetRadius (p i) R)
    intro i _
    by_cases h:(p i).1=0
    · have hh:=hx.2 i h
      simpa [targetRadius,h,U,rowComponentMap] using abs_le.mp hh
    · have hco:|U x i|≤R:=by
        obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr h
        have he:U x i=x j:=by simp [U,rowComponentMap,rowComponent,←hj]
        rw [he]
        exact (PiLp.norm_apply_le x j).trans (hRad x hx.1)
      simpa [targetRadius,h] using abs_le.mp hco
  have hMh:∀ᵐ t ∂(volume:Measure (Space k)),t∈targetBox p R→
      ({x|x∈T ∧ 0<tangentJacobian V U hm x ∧ U x=t}:Set (Space n)).encard≤
        ((∏i:Fin m,((Q i).totalDegree+1))*(∏i:Fin k,(rowDegree (p i)+1)):ℕ):=by
    filter_upwards [ae_nonzero_coordinates k] with t ht _
    apply (Set.encard_le_encard ?_).trans (actual_row_preimage_count hm Q A hA p t (fun i _=>ht i))
    intro x hx
    exact ⟨(hSub hx.1.1).1,(tangentJacobian_positive_iff V U hm (hSub hx.1.1).2).mp hx.2.1,hx.2.2⟩
  have H:=actual_regular_fiber_area V U ((polynomialFiberMap_smooth Q).of_le (by simp))
    (rowComponentMap_smooth A hA p) hm T hTm
    (fun x hx=>(hSub hx.1).2) (fun x hx=>(hSub hx.1).1) (targetBox p R)
    (targetBox_measurable p R) hTG
    ((∏i:Fin m,((Q i).totalDegree+1))*(∏i:Fin k,(rowDegree (p i)+1))) hMh
  change _≤_ at H
  simp only [Nat.cast_mul] at H
  have he:∀x,tangentJacobian V U hm x=projectedDet (tangentPlane V hm x)
      (fun i=>sampleRow A 1 x.ofLp (p i)):=by intro x;rw [tangentJacobian,jacRows_component A hA]
  simp_rw [he] at H
  simpa only [mul_assoc] using H

lemma row_factor_numeric (p:RowSample n d){R a:ℝ}(hR:0≤R)(ha:0≤a)(hd:0<d)(hsize:2*R*a≤d):
    ENNReal.ofReal (rowMultiplierConst a p)*(rowDegree p+1:ℕ)*ENNReal.ofReal (2*targetRadius p R)
      ≤ENNReal.ofReal (6*(d:ℝ)):=by
  have hD:1≤(d:ℝ):=by exact_mod_cast hd
  have h1:0≤rowMultiplierConst a p:=by by_cases h:p.1=0<;>simp [rowMultiplierConst,h,ha]
  have h2:0≤targetRadius p R:=by by_cases h:p.1=0<;>simp [targetRadius,h,hR]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul h1,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h:p.1=0
  · simp [rowMultiplierConst,rowDegree,targetRadius,h]
    push_cast
    linarith
  · simp [rowMultiplierConst,rowDegree,targetRadius,h]
    nlinarith

end
end R529
