module
public import R564R566.ConvergencePathExpansion
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace PTZ.R564R566

universe convU

def directionPrefixWeight (i:ℕ) (e:DirectionPrefix i) : ℝ :=
  ∏ j:Fin (i+2),directionWeight (convergenceTable j.val) (e j)

theorem prefixRows_measurable (i:ℕ) : Measurable (prefixRows i) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply j.val

theorem directionPrefix_singleton (i:ℕ) (e:DirectionPrefix i) :
    ((directionPathMeasure.map (prefixRows i)).real {e})=directionPrefixWeight i e := by
  rw [Measure.real,Measure.map_apply (prefixRows_measurable i) (MeasurableSet.singleton e)]
  let S : ∀j:ℕ,Set (convRows (convergenceTable j)) := fun j=>if h:j < i+2 then {e ⟨j,h⟩} else univ
  have he : prefixRows i ⁻¹' ({e}:Set (DirectionPrefix i))=(↑(range (i+2)):Set ℕ).pi S := by
    ext p
    constructor
    · intro hp
      have h : prefixRows i p=e := mem_singleton_iff.mp hp
      intro j hj
      have hj':j < i+2 := mem_range.mp hj
      rw [show S j={e ⟨j,hj'⟩} by simp [S,hj']]
      exact mem_singleton_iff.mpr (congrFun h ⟨j,hj'⟩)
    · intro hp
      apply mem_singleton_iff.mpr
      funext j
      have hh:=hp j.val (mem_range.mpr j.isLt)
      rw [show S j.val={e j} by simp [S,j.isLt]] at hh
      exact mem_singleton_iff.mp hh
  rw [he,directionPathMeasure,Measure.infinitePi_pi directionMeasure]
  · rw [←Fin.prod_univ_eq_prod_range (fun j=>directionMeasure j (S j)),ENNReal.toReal_prod]
    unfold directionPrefixWeight directionWeight
    apply prod_congr rfl
    intro j hj
    rw [show S j.val={e j} by simp [S,j.isLt],directionMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  · intro j hj
    simp [S,mem_range.mp hj]

theorem directionPrefix_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (i:ℕ) (F:DirectionPrefix i→E) :
    ∫p,F (prefixRows i p) ∂directionPathMeasure=∑e,directionPrefixWeight i e • F e := by
  have hMeas : Measurable (prefixRows i) := prefixRows_measurable i
  have hf : StronglyMeasurable F := (SimpleFunc.ofFinite F).stronglyMeasurable
  haveI : IsProbabilityMeasure (directionPathMeasure.map (prefixRows i)) :=
    (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance
  have hFI : Integrable F (directionPathMeasure.map (prefixRows i)) := by
    exact Integrable.of_finite
  rw [←integral_map hMeas.aemeasurable hf.aestronglyMeasurable,integral_fintype hFI]
  simp_rw [directionPrefix_singleton]

theorem jointOffsetWeight_false_product (i:ℕ) (u:ℝ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    jointOffsetWeight i false u a =
      (∏ j:Fin (i+2),masterWeight (convergenceTable j.val) u (a.1.1 j))*
      earlierBlankWeight i u a.1.2*recentBlankWeight i u a.2 := by
  unfold jointOffsetWeight offsetWeight effectiveWeight previousWeight terminalWeight
  have he : (∏ j:Fin (i+2),masterWeight (convergenceTable j.val) u (a.1.1 j)) =
      (∏ j:Fin (i+1),masterWeight (convergenceTable j.val) u ((Fin.init a.1.1) j))*
        masterWeight (convergenceTable (i+1)) u (a.1.1 (Fin.last (i+1))) := Fin.prod_univ_castSucc _
  rw [he]
  rfl

def pathCombineEquiv (i:ℕ) :
    (DirectionPrefix i×((MultiplierPrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i)) ≃
      (OffsetSample.{convU} i×RecentBlank.{convU} i) where
  toFun z:=((combineEffective i z.2.1.1 z.1,z.2.1.2),z.2.2)
  invFun a:=((fun j=>(a.1.1 j).2),((fun j=>(a.1.1 j).1,a.1.2),a.2))
  left_inv z:=by rcases z with ⟨e,⟨⟨m,b⟩,s⟩⟩;rfl
  right_inv a:=by rcases a with ⟨⟨e,b⟩,s⟩;rfl

theorem pathCombine_weight (i:ℕ) (u:ℝ)
    (z:DirectionPrefix i×((MultiplierPrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i)) :
    jointOffsetWeight i false u (pathCombineEquiv.{convU} i z)=
      directionPrefixWeight i z.1*pathSampleWeight.{convU} i u z.2 := by
  rw [jointOffsetWeight_false_product]
  simp_rw [masterWeight_factor]
  unfold pathCombineEquiv directionPrefixWeight pathSampleWeight pathMultiplierWeight
  simp only [Equiv.coe_fn_mk,combineEffective]
  rw [prod_mul_distrib]
  ring

theorem pathAverage_literal {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P:ℕ→ℕ) (i:ℕ) (q:ℤ) (u:ℝ) (F:ℤ→E) :
    ∫p,intAverage ((pathParameterLaw.{convU} P p).sigma u 0 (i+1) ((orderPosition P (i+1):ℤ)*q)) F ∂directionPathMeasure =
      ∑a,jointOffsetWeight.{convU} i false u a • F (sampledTime.{convU} P i q a) := by
  simp_rw [pathSigma_expect]
  rw [directionPrefix_integral i (fun e=>∑a,pathSampleWeight.{convU} i u a • F (pathSampleTime.{convU} P i q e a))]
  simp_rw [smul_sum,smul_smul]
  rw [←Fintype.sum_prod_type (f:=fun z:DirectionPrefix i×((MultiplierPrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i)=>(directionPrefixWeight i z.1*pathSampleWeight.{convU} i u z.2) • F (pathSampleTime.{convU} P i q z.1 z.2))]
  rw [←Fintype.sum_equiv (pathCombineEquiv.{convU} i)
    (fun z=>jointOffsetWeight i false u (pathCombineEquiv.{convU} i z) • F (sampledTime.{convU} P i q (pathCombineEquiv.{convU} i z))) _
      (fun _=>rfl)]
  apply sum_congr rfl
  intro z hz
  rw [pathCombine_weight]
  rfl

end PTZ.R564R566
