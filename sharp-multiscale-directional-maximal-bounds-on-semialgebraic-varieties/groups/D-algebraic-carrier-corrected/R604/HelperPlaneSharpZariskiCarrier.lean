module
public import R604.PublicPaperVocabulary
public import R604.HelperPlanePluckerRealPoints
public import R604.ActualPlaneSharpLower
@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlaneSlopeZariskiCarrier

theorem actualPlaneSlopeZariskiCarrier_contains {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    actualPlaneSlopeCarrier e s⊆actualPlaneSlopeZariskiCarrier e s:=by
  rintro P ⟨z,hz,hP,hJ⟩
  let J:=actualSlopeMatrix e s z
  let q:=actualPluckerVector J
  have hQ:pluckerChartMatrix e q=J:=pluckerChartMatrix_actual e J hJ.2.1
  refine Set.mem_iUnion.mpr ⟨e,q,⟨actualSlopeProjectiveZariski_contains e s hz,?_⟩,?_,hP,?_⟩
  · rw [actualPluckerVector_coord]
    unfold actualPlucker
    rw [hJ.2.1,Matrix.det_one]
  · rw [hQ]
  · rw [hQ];exact hJ

theorem actualPlaneSlopeZariskiCarrier_real_point {n d k:ℕ}(hd:0<d)(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {q:Ambient (pluckerCount n d)}(hq:q∈actualSlopeProjectiveZariski e s)(hq0:q≠0):
    ∃P∈actualPlaneSlopeZariskiCarrier e s,∃ b:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,
      ActualPlaneGraphChart P b J∧∃r:ℝ,r≠0∧q=r•actualPluckerVector J:=by
  obtain ⟨b,P,r,hr,hP,J,hJ,hEq⟩:=actual_zariski_plucker_real_point hd e s hq hq0
  exact ⟨P,Set.mem_iUnion.mpr ⟨b,hP⟩,b,J,hJ,r,hr,hEq⟩

theorem actualPlaneSlopeZariskiCarrier_exact {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)(P:PlaneMatrix n):
    P∈actualPlaneSlopeZariskiCarrier e s↔IsPlaneProjection d P ∧
    ∃b:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,
      ActualPlaneGraphChart P b J∧ actualPluckerVector J∈actualSlopeProjectiveZariski e s:=by
  constructor
  · intro h
    obtain ⟨b,q,hq,hQ,hP,hJ⟩:=Set.mem_iUnion.mp h
    exact ⟨hP,b,pluckerChartMatrix b q,hJ,by rw [←hQ];exact hq.1⟩
  · rintro ⟨hP,b,J,hJ,hZ⟩
    have hQ:=pluckerChartMatrix_actual b J hJ.2.1
    refine Set.mem_iUnion.mpr ⟨b,actualPluckerVector J,⟨hZ,?_⟩,?_,hP,?_⟩
    · rw [actualPluckerVector_coord]; unfold actualPlucker; rw [hJ.2.1,Matrix.det_one]
    · rw [hQ]
    · rw [hQ];exact hJ

theorem actualPlaneSlopeZariskiCarrier_spec {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (hs:∀l:Fin k,∀i:Fin d,(s l).2≠e i):
    ∃D:ℕ,PlaneCarrier d k D (actualPlaneSlopeZariskiCarrier e s):=by
  let Z:=actualSlopeProjectiveZariski e s
  obtain ⟨⟨D,hD⟩,hCone,hDim⟩:=actualSlopeProjectiveZariski_spec e s
  have hEach:=fun b:Fin d↪Fin n=>actualPlanePluckerChartCarrier_spec Z hD hCone hDim b
  choose E A hAS hAD hA using fun b:Fin d↪Fin n=>(hEach b).1
  let B:=SAExpr.neg (SAExpr.fixedAll (fun b:Fin d↪Fin n=>SAExpr.neg (A b)))
  have hImage:flattenPlane '' actualPlaneSlopeZariskiCarrier e s=
      ⋃ b:Fin d↪Fin n,flattenPlane '' actualPlanePluckerChartCarrier Z b:=by
    unfold actualPlaneSlopeZariskiCarrier
    rw [Set.image_iUnion]
  have hB:B.denotation=flattenPlane '' actualPlaneSlopeZariskiCarrier e s:=by
    rw [hImage]
    ext x
    change B.holds x↔_
    unfold B
    rw [SAExpr.holds,SAExpr.fixedAll_exact]
    simp only [SAExpr.holds,not_forall,not_not,Set.mem_iUnion]
    exact exists_congr fun b=>show x∈(A b).denotation ↔ _ from by rw [hA b]
  refine ⟨max B.size B.degree,?_,⟨B,le_max_left _ _,le_max_right _ _,hB⟩,?_,?_⟩
  · intro P hP
    exact (actualPlaneSlopeZariskiCarrier_exact e s P).mp hP |>.1
  · obtain ⟨f,hI⟩:=(actualPlaneSlopeCarrier_dimension e s hs).1
    refine ⟨f,hI.mono (interior_mono (Set.image_mono (Set.image_mono (actualPlaneSlopeZariskiCarrier_contains e s))))⟩
  · apply realDimensionLE_of_dimH_le
    rw [hImage,dimH_iUnion]
    exact iSup_le fun b=>actual_semialgebraic_dimH_le ⟨A b,hAS b,hAD b,hA b⟩ (hEach b).2

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlaneSharpZariskiCarrier

theorem actualPlaneSharpZariskiCarrier_spec (a c k:ℕ)(h:k≤(a+1)*c):
    ∃D:ℕ,PlaneCarrier (a+1) k D (actualPlaneSharpZariskiCarrier a c k h):=
  actualPlaneSlopeZariskiCarrier_spec _ _ (actualPlaneFreeSlots_nonpivot a c k h)

theorem actualPlaneSharpZariskiCarrier_lower (a c k:ℕ)(h:k≤(a+1)*c):
    ∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→
      C*ENNReal.ofReal (directionalPhi (min k c) N)≤
        worstSubsetNorm (actualPlaneSharpZariskiCarrier a c k h) N (planeMaximal (a+1)) 2:=by
  obtain ⟨C,hC,hCf,hL⟩:=actual_plane_sharp_lower_aux a c k h
  refine ⟨C,hC,hCf,fun N hN=>(hL N hN).trans ?_⟩
  unfold worstSubsetNorm
  refine iSup_le fun V=>iSup_le fun hSub=>iSup_le fun hCard=>?_
  have H: (↑V:Set (PlaneMatrix (a+(1+c))))⊆actualPlaneSharpZariskiCarrier a c k h:=
    hSub.trans (actualPlaneSlopeZariskiCarrier_contains _ _)
  exact le_iSup_of_le V (le_iSup_of_le H (le_iSup_of_le hCard le_rfl))

end
end R604
