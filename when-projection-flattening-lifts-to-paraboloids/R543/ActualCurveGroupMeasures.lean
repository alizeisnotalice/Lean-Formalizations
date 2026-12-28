module

public import R543.ActualNormalizedBox
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def goodCurveSet {d:ℕ}(D:ℝ→ EVec d)(a b u:ℝ):Set (Fin d→ℝ) :=
  {z| (∀i,z i∈Icc a b) ∧ u ≤ |LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap|}

theorem curveDet_measurable {d:ℕ}(D:ℝ→ EVec d)(hD:Measurable D):
    Measurable (fun z:Fin d→ℝ=>LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap) :=by
  simp_rw [columnMap_det,Module.Basis.det_apply]
  apply (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ→ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun z:Fin d→ℝ=>D (z j) i)
  exact (PiLp.continuous_apply 2 _ i).measurable.comp (hD.comp (measurable_pi_apply j))

theorem goodCurveSet_measurable {d:ℕ}(D:ℝ→ EVec d)(hD:Measurable D)(a b u:ℝ):
    MeasurableSet (goodCurveSet D a b u) :=by
  have h1:MeasurableSet {z:Fin d→ℝ|∀i,z i∈Icc a b}:=by
    have he:Set.univ.pi (fun _:Fin d=>Icc a b)={z|∀i,z i∈Icc a b}:=by
      ext z
      exact Set.mem_univ_pi
    rw [←he]
    exact MeasurableSet.univ_pi (fun _=>measurableSet_Icc)
  exact h1.inter (measurableSet_le measurable_const (curveDet_measurable D hD).abs)

def goodCurveMeasure {d:ℕ}(μ:Measure ℝ)(g D:ℝ→ EVec d)(a b u:ℝ):Measure (EVec d) :=
  ((Measure.pi (fun _:Fin d=>μ)).restrict (goodCurveSet D a b u)).map (curveSum g)

def badCurveMeasure {d:ℕ}(μ:Measure ℝ)(g D:ℝ→ EVec d)(a b u:ℝ):Measure (EVec d) :=
  ((Measure.pi (fun _:Fin d=>μ)).restrict (goodCurveSet D a b u)ᶜ).map (curveSum g)

instance goodCurveMeasure_finite {d:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](g D:ℝ→ EVec d)(a b u:ℝ):
    IsFiniteMeasure (goodCurveMeasure μ g D a b u):=by unfold goodCurveMeasure;infer_instance

instance badCurveMeasure_finite {d:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](g D:ℝ→ EVec d)(a b u:ℝ):
    IsFiniteMeasure (badCurveMeasure μ g D a b u):=by unfold badCurveMeasure;infer_instance

theorem curveGroup_split {d:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](g D:ℝ→ EVec d)
    (hg:Measurable g)(hD:Measurable D)(a b u:ℝ):
    measurePower (μ.map g) d=goodCurveMeasure μ g D a b u+badCurveMeasure μ g D a b u :=by
  rw [←curveSum_map_power μ g hg]
  unfold goodCurveMeasure badCurveMeasure
  rw [←Measure.map_add _ _ (curveSum_measurable g hg),Measure.restrict_add_restrict_compl (goodCurveSet_measurable D hD a b u)]

theorem badCurveMeasure_mass {d:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](g D:ℝ→ EVec d)
    (hg:Measurable g)(hD:Measurable D)(a b u:ℝ)(hμ:μ (Icc a b)ᶜ=0):
    badCurveMeasure μ g D a b u univ ≤ (Measure.pi (fun _:Fin d=>μ)) {z| |LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap| < u} :=by
  let P:=Measure.pi (fun _:Fin d=>μ)
  unfold badCurveMeasure
  rw [Measure.map_apply (curveSum_measurable g hg) MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hsub:(goodCurveSet D a b u)ᶜ ⊆ {z:Fin d→ℝ|∀i,z i∈Icc a b}ᶜ ∪
      {z| |LinearMap.det (columnMap (fun i=>D (z i))).toLinearMap| < u} :=by
    intro z hz
    simp only [goodCurveSet,mem_compl_iff,mem_setOf_eq,not_and_or,not_le,mem_union] at *
    exact hz
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [repeatedPi_supported _ measurableSet_Icc hμ d,zero_add]))

def normalizedBoxLaw {d:ℕ}(ν:Measure ℝ){g D:ℝ→ EVec d}{a b r u C:ℝ}
    {I:Fin d→ Fin (curveCellCount a b r)}(X:PhysicalNormalizedBox g D a b r u C I):Measure (EVec d):=
  (Measure.pi (fun _:Fin d=>ν)).map (perturbedProduct X.E)

instance normalizedBoxLaw_probability {d:ℕ}(ν:Measure ℝ)[IsProbabilityMeasure ν]{g D:ℝ→ EVec d}{a b r u C:ℝ}
    {I:Fin d→ Fin (curveCellCount a b r)}(X:PhysicalNormalizedBox g D a b r u C I):
    IsProbabilityMeasure (normalizedBoxLaw ν X):=by unfold normalizedBoxLaw;infer_instance

theorem curveGroup_domination {d:ℕ}(hd:0< d)(μ ν:Measure ℝ)[IsFiniteMeasure μ][IsProbabilityMeasure ν](hDom:μ ≤ ν)
    (g D:ℝ→ EVec d)(hg:Measurable g)(hD:Measurable D){a b r u C:ℝ}(hr:0< r)
    (X:∀I:Fin d→ Fin (curveCellCount a b r),PhysicalNormalizedBox g D a b r u C I):
    goodCurveMeasure μ g D a b u ≤ ∑I:Fin d→ Fin (curveCellCount a b r),affineMeasure (normalizedBoxLaw ν (X I)) (X I).v (X I).A :=by
  let P:=Measure.pi (fun _:Fin d=>μ)
  let Q:=Measure.pi (fun _:Fin d=>ν)
  let K:=goodCurveSet D a b u
  let H:=curveSum (n:=d) g
  have hH:Measurable H:=curveSum_measurable g hg
  have hK:MeasurableSet K:=goodCurveSet_measurable D hD a b u
  apply Measure.le_iff.mpr
  intro S hS
  unfold goodCurveMeasure
  rw [Measure.map_apply hH hS,Measure.restrict_apply (hH hS),Measure.finsetSum_apply _ _]
  have hSub:H⁻¹' S∩K ⊆ ⋃I:Fin d→ Fin (curveCellCount a b r),H⁻¹' S∩K∩curveBox a b r I :=by
    intro z hz
    obtain ⟨I,hI⟩:=curveBox_cover hr z hz.2.1
    exact mem_iUnion.mpr ⟨I,⟨hz,hI⟩⟩
  refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro I hi
  let Y:=X I
  let F:=fun z:Fin d→ℝ=>Y.v+Y.A (perturbedProduct Y.E z)
  have hF:Measurable F:=measurable_const.add (Y.A.continuous.measurable.comp (perturbedProduct_continuous hd Y.E Y.lip).measurable)
  have hSub':H⁻¹' S∩K∩curveBox a b r I⊆F⁻¹' S :=by
    intro z hz
    have hh:=Y.agrees z hz.2 hz.1.2.2
    change Y.v+Y.A (perturbedProduct Y.E z)∈S
    rw [←hh]
    exact hz.1.1
  refine (measure_mono hSub').trans ?_
  have hP: P ≤ Q:=repeatedPi_mono hDom d
  refine (hP _).trans_eq ?_
  unfold affineMeasure normalizedBoxLaw
  rw [Measure.map_map (by fun_prop) (perturbedProduct_continuous hd Y.E Y.lip).measurable]
  change Q (F⁻¹' S)=(Measure.map F Q) S
  rw [Measure.map_apply hF hS]

end
end R543.Actual
