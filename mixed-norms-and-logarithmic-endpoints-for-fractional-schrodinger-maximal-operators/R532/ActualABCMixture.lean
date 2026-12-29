module
public import R532.ActualABCSmearSupport

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

def abcMixture {ι Ω:Type*}[MeasurableSpace Ω](S:Finset ι)(m:ι→Measure Ω):Measure Ω :=
  ((S.card:ℝ≥0∞)⁻¹) • ∑i∈S,m i

theorem abcMixture_probability {ι Ω:Type*}[MeasurableSpace Ω](S:Finset ι)(hS:S.Nonempty)
    (m:ι→Measure Ω)(hm:∀i∈S,IsProbabilityMeasure (m i)):
    IsProbabilityMeasure (abcMixture S m):=by
  constructor
  unfold abcMixture
  rw [smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i hi=>(hm i hi).measure_univ),Finset.sum_const,nsmul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hS.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem abcMixture_prod {ι κ Ω Ξ:Type*}[MeasurableSpace Ω][MeasurableSpace Ξ]
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(m:ι→Measure Ω)(n:κ→Measure Ξ)
    (hm:∀i,IsProbabilityMeasure (m i))(hn:∀j,IsProbabilityMeasure (n j)):
    (abcMixture S m).prod (abcMixture T n)=abcMixture (S×ˢT) (fun p=>(m p.1).prod (n p.2)):=by
  letI := abcMixture_probability S hS m (fun i _=>hm i)
  letI := abcMixture_probability T hT n (fun j _=>hn j)
  letI (i:ι):IsProbabilityMeasure (m i):=hm i
  letI (j:κ):IsProbabilityMeasure (n j):=hn j
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.prod_prod]
  simp only [abcMixture,smul_apply,smul_eq_mul,Measure.finsetSum_apply,Measure.prod_prod,
    Finset.card_product,Nat.cast_mul,Finset.sum_product]
  rw [ENNReal.mul_inv]
  rotate_left
  all_goals try simp
  rw [show (S.card:ℝ≥0∞)⁻¹*(∑i∈S,m i U)*((T.card:ℝ≥0∞)⁻¹*∑j∈T,n j V)=
      (S.card:ℝ≥0∞)⁻¹*(T.card:ℝ≥0∞)⁻¹*((∑i∈S,m i U)*(∑j∈T,n j V)) by ac_rfl]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem abcMixture_map {ι Ω Ξ:Type*}[MeasurableSpace Ω][MeasurableSpace Ξ]
    (S:Finset ι)(m:ι→Measure Ω)(f:Ω→Ξ)(hf:Measurable f):
    Measure.map f (abcMixture S m)=abcMixture S (fun i=>Measure.map f (m i)):=by
  unfold abcMixture
  rw [Measure.map_smul _ hf.aemeasurable,Measure.map_finset_sum hf.aemeasurable]

def abcProductCell (d x y:ℝ):Measure ℂ :=
  Measure.map abcComplex ((abcCell d x).prod (abcCell d y))

theorem abcProductCell_probability {d:ℝ}(hd:0<d)(x y:ℝ):IsProbabilityMeasure (abcProductCell d x y):=by
  letI:=abcCell_probability hd x
  letI:=abcCell_probability hd y
  unfold abcProductCell
  exact (Measure.isProbabilityMeasure_map_iff abcComplex_measurable.aemeasurable).2 inferInstance

theorem abcProductSmear_mixture {ι κ:Type*}{d:ℝ}(hd:0<d)(S:Finset ι)(T:Finset κ)
    (hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ):
    abcProductSmear d S T f g=abcMixture (S×ˢT) (fun p=>abcProductCell d (f p.1) (g p.2)):=by
  unfold abcProductSmear
  change Measure.map abcComplex ((abcMixture S (fun i=>abcCell d (f i))).prod (abcMixture T (fun j=>abcCell d (g j))))=_
  rw [abcMixture_prod S T hS hT _ _ (fun i=>abcCell_probability hd _) (fun j=>abcCell_probability hd _),
    abcMixture_map _ _ _ abcComplex_measurable]
  rfl

end
end R532.OS29
