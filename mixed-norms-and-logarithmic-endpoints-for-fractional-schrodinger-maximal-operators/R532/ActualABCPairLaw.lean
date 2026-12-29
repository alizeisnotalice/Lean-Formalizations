module
public import R532.ActualABCLawInputs

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

def abcPosCell (d:ℝ)(p:GridPoint):Measure ℂ:=
  abcProductCell (d/4) (d*(p.1:ℝ)/4) (d*(p.2:ℝ)/4)
def abcNegCell (d:ℝ)(p:GridPoint):Measure ℂ:=
  abcProductCell (d/4) (d*(p.1:ℝ)/4) (-(d*(p.2:ℝ)/4))
def abcPairCell (d:ℝ)(q:ABCQuad):Measure (ℂ × ℂ):=
  (abcPosCell d (q.2.1,q.1.1)).prod (abcNegCell d (q.2.2,q.1.2))

theorem abcPairCell_probability {d:ℝ}(hd:0<d)(q:ABCQuad):IsProbabilityMeasure (abcPairCell d q):=by
  letI := abcProductCell_probability (show 0<d/4 by positivity) (d*(q.2.1:ℝ)/4) (d*(q.1.1:ℝ)/4)
  letI := abcProductCell_probability (show 0<d/4 by positivity) (d*(q.2.2:ℝ)/4) (-(d*(q.1.2:ℝ)/4))
  unfold abcPairCell abcPosCell abcNegCell
  infer_instance

def abcReorder (p:ABCQuad):ABCQuad:=((p.1.2,p.2.2),(p.1.1,p.2.1))
def abcUnreorder (q:ABCQuad):ABCQuad:=((q.2.1,q.1.1),(q.2.2,q.1.2))
theorem abcReorder_inv (p:ABCQuad):abcUnreorder (abcReorder p)=p:=by rcases p with ⟨⟨a,b⟩,⟨c,e⟩⟩;rfl
theorem abcUnreorder_inv (q:ABCQuad):abcReorder (abcUnreorder q)=q:=by rcases q with ⟨⟨a,b⟩,⟨c,e⟩⟩;rfl
theorem abcReorder_inj:Function.Injective abcReorder:=fun _ _ h=>by
  simpa only [abcReorder_inv] using congrArg abcUnreorder h
theorem abcReorder_image (X Y:Finset ℤ):
    (((X×ˢY)×ˢ(X×ˢY)).image abcReorder)=(Y×ˢY)×ˢ(X×ˢX):=by
  ext q
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    simp only [Finset.mem_product,abcReorder] at hp ⊢
    tauto
  · intro h
    refine Finset.mem_image.mpr ⟨abcUnreorder q,?_,abcUnreorder_inv q⟩
    simp only [Finset.mem_product,abcUnreorder] at h ⊢
    tauto

/-- Exact product of the signed laws is a uniform mixture on the
original complete quadruple index roster. -/
theorem abcPairLaw_mixture {d:ℝ}(hd:0<d)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty):
    (abcPosLaw d X Y).prod (abcNegLaw d X Y)=
      abcMixture ((Y×ˢY)×ˢ(X×ˢX)) (abcPairCell d):=by
  unfold abcPosLaw abcNegLaw
  have hq:0<d/4:=by positivity
  rw [abcProductSmear_mixture hq X Y hX hY,abcProductSmear_mixture hq X Y hX hY]
  change (abcMixture (X×ˢY) (abcPosCell d)).prod (abcMixture (X×ˢY) (abcNegCell d))=_
  rw [abcMixture_prod _ _ (hX.product hY) (hX.product hY) (abcPosCell d) (abcNegCell d)
    (fun p=>show IsProbabilityMeasure (abcPosCell d p) from abcProductCell_probability hq _ _) (fun p=>show IsProbabilityMeasure (abcNegCell d p) from abcProductCell_probability hq _ _)]
  rw [←abcReorder_image X Y]
  unfold abcMixture
  rw [Finset.card_image_of_injective _ abcReorder_inj,
    Finset.sum_image (fun _ _ _ _ h=>abcReorder_inj h)]
  congr 1

def abcCellRect (d x y:ℝ):Set ℂ:=abcRect (x-d/4) (x+d/4) (y-d/4) (y+d/4)

theorem abcProductCell_full {d:ℝ}(hd:0<d)(x y:ℝ):
    abcProductCell d x y (abcCellRect d x y)=1:=by
  letI := abcCell_probability hd x
  letI := abcCell_probability hd y
  have hx:abcCell d x (Icc (x-d/4) (x+d/4))=1:=by
    have H:=measure_add_measure_compl (μ:=abcCell d x) (s:=Icc (x-d/4) (x+d/4)) measurableSet_Icc
    rw [abcCell_support hd x,add_zero,measure_univ] at H
    exact H
  have hy:abcCell d y (Icc (y-d/4) (y+d/4))=1:=by
    have H:=measure_add_measure_compl (μ:=abcCell d y) (s:=Icc (y-d/4) (y+d/4)) measurableSet_Icc
    rw [abcCell_support hd y,add_zero,measure_univ] at H
    exact H
  unfold abcProductCell abcCellRect
  rw [Measure.map_apply abcComplex_measurable (abcRect_measurable _ _ _ _)]
  change (abcCell d x).prod (abcCell d y) (Icc (x-d/4) (x+d/4)×ˢIcc (y-d/4) (y+d/4))=1
  rw [Measure.prod_prod,hx,hy,mul_one]

def abcPairRect (d:ℝ)(q:ABCQuad):Set (ℂ × ℂ):=
  abcCellRect (d/4) (d*(q.2.1:ℝ)/4) (d*(q.1.1:ℝ)/4) ×ˢ
  abcCellRect (d/4) (d*(q.2.2:ℝ)/4) (-(d*(q.1.2:ℝ)/4))

theorem abcPairRect_measurable (d:ℝ)(q:ABCQuad):MeasurableSet (abcPairRect d q):=
  (abcRect_measurable _ _ _ _).prod (abcRect_measurable _ _ _ _)

theorem abcPairCell_full {d:ℝ}(hd:0<d)(q:ABCQuad):
    abcPairCell d q (abcPairRect d q)=1:=by
  have hq:0<d/4:=by positivity
  letI := abcProductCell_probability hq (d*(q.2.1:ℝ)/4) (d*(q.1.1:ℝ)/4)
  letI := abcProductCell_probability hq (d*(q.2.2:ℝ)/4) (-(d*(q.1.2:ℝ)/4))
  unfold abcPairCell abcPairRect abcPosCell abcNegCell
  rw [Measure.prod_prod,abcProductCell_full hq,abcProductCell_full hq,mul_one]

end
end R532.OS29
