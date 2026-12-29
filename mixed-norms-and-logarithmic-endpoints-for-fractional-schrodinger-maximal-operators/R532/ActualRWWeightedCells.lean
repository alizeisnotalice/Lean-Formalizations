module
public import R532.ActualRWTubeGeometry
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def rwGridMeasure:Measure (ℝ×ℝ):=(volume.restrict (Ioc (0:ℝ) 1)).prod volume

def rwPointField (P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ)(z:ℝ×ℝ):ℝ:=
  ∑p∈P,(rwCellInterior δ p).indicator (fun _=>w p) z

theorem rwCellInterior_measurable (δ:ℝ)(p:ℤ×ℤ):MeasurableSet (rwCellInterior δ p):=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem rwCell_coord_unique {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}{z:ℝ×ℝ}
    (hp:z∈rwCell δ p)(ht:z∈rwCell δ t):p=t:=by
  have H(a b:ℤ)(x:ℝ)(ha:x∈Ico (δ*a) (δ*((a:ℝ)+1)))
      (hb:x∈Ico (δ*b) (δ*((b:ℝ)+1))):a=b:=by
    have h1:(a:ℝ)<(b:ℝ)+1:=lt_of_mul_lt_mul_left (ha.1.trans_lt hb.2) hδ.le
    have h2:(b:ℝ)<(a:ℝ)+1:=lt_of_mul_lt_mul_left (hb.1.trans_lt ha.2) hδ.le
    have h1':a<b+1:=by exact_mod_cast h1
    have h2':b<a+1:=by exact_mod_cast h2
    omega
  exact Prod.ext (H _ _ _ hp.1 ht.1) (H _ _ _ hp.2 ht.2)

theorem rwCellInterior_mass {δ:ℝ}(hδ:0<δ)(p:ℤ×ℤ)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    rwGridMeasure (rwCellInterior δ p)=ENNReal.ofReal (δ^2):=by
  have h0:0≤δ*p.1:=(hP (rwCell_lower_mem hδ p)).1.1
  have hX:Ioo (δ*p.1) (δ*((p.1:ℝ)+1))⊆Ioc (0:ℝ) 1:=by
    intro x hx
    have hz:(x,δ*p.2)∈rwCell δ p:=⟨⟨hx.1.le,hx.2⟩,(rwCell_lower_mem hδ p).2⟩
    exact ⟨h0.trans_lt hx.1,(hP hz).1.2.le⟩
  unfold rwGridMeasure rwCellInterior
  rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hX,
    Real.volume_Ioo,Real.volume_Ioo]
  rw [show δ*((p.1:ℝ)+1)-δ*p.1=δ by ring,
    show δ*((p.2:ℝ)+1)-δ*p.2=δ by ring,←ENNReal.ofReal_mul hδ.le,sq]

theorem rwPointField_measurable (P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ):
    Measurable (rwPointField P w δ):=by
  unfold rwPointField
  exact Finset.measurable_sum _ (fun p _=>measurable_const.indicator (rwCellInterior_measurable δ p))

theorem rwPointField_nonneg (P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(δ:ℝ)
    (hw:∀p∈P,0≤w p)(z:ℝ×ℝ):0≤rwPointField P w δ z:=by
  apply Finset.sum_nonneg
  intro p hp
  exact Set.indicator_nonneg (fun _ _=>hw p hp) _

theorem rwPointField_at_cell {δ:ℝ}(hδ:0<δ){P:Finset (ℤ×ℤ)}(w:ℤ×ℤ→ℝ)
    {p:ℤ×ℤ}(hp:p∈P){z:ℝ×ℝ}(hz:z∈rwCellInterior δ p):
    rwPointField P w δ z=w p:=by
  unfold rwPointField
  rw [Finset.sum_eq_single p,Set.indicator_of_mem hz]
  · intro q hq hqp
    apply Set.indicator_of_notMem
    intro hzq
    exact hqp (rwCell_coord_unique hδ (rwCellInterior_subset δ q hzq) (rwCellInterior_subset δ p hz))
  · exact fun h=>False.elim (h hp)

theorem rwPointField_sq {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)(z:ℝ×ℝ):
    (rwPointField P w δ z)^2=rwPointField P (fun p=>w p^2) δ z:=by
  by_cases h:∃p∈P,z∈rwCellInterior δ p
  · obtain ⟨p,hp,hz⟩:=h
    rw [rwPointField_at_cell hδ w hp hz,rwPointField_at_cell hδ (fun p=>w p^2) hp hz]
  · push_neg at h
    have H(v:ℤ×ℤ→ℝ):rwPointField P v δ z=0:=by
      unfold rwPointField
      exact Finset.sum_eq_zero (fun p hp=>Set.indicator_of_notMem (h p hp) _)
    rw [H w,H (fun p=>w p^2)]
    norm_num

theorem rwPointField_integrable {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    Integrable (rwPointField P w δ) rwGridMeasure:=by
  unfold rwPointField
  apply integrable_finsetSum
  intro p hp
  apply IntegrableOn.integrable_indicator _ (rwCellInterior_measurable δ p)
  exact integrableOn_const (hs:=by rw [rwCellInterior_mass hδ p (hP p hp)]; exact ENNReal.ofReal_ne_top) (hC:=by simp)

theorem rwPointField_integral {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    (∫z,rwPointField P w δ z ∂rwGridMeasure)=δ^2*∑p∈P,w p:=by
  unfold rwPointField
  have hInt(p:ℤ×ℤ)(hp:p∈P):Integrable ((rwCellInterior δ p).indicator (fun _=>w p)) rwGridMeasure:=by
    apply IntegrableOn.integrable_indicator _ (rwCellInterior_measurable δ p)
    exact integrableOn_const (hs:=by rw [rwCellInterior_mass hδ p (hP p hp)]; exact ENNReal.ofReal_ne_top) (hC:=by simp)
  rw [integral_finsetSum _ hInt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_indicator_const _ (rwCellInterior_measurable δ p)]
  simp [Measure.real,rwCellInterior_mass hδ p (hP p hp),ENNReal.toReal_ofReal (sq_nonneg δ)]

theorem rwPointField_L2 {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    MemLp (rwPointField P w δ) 2 rwGridMeasure∧
      (∫z,(rwPointField P w δ z)^2 ∂rwGridMeasure)=δ^2*∑p∈P,w p^2:=by
  have he:(fun z=>(rwPointField P w δ z)^2)=rwPointField P (fun p=>w p^2) δ:=
    funext (rwPointField_sq hδ P w)
  constructor
  · apply (memLp_two_iff_integrable_sq (rwPointField_measurable P w δ).aestronglyMeasurable).2
    rw [he]
    exact rwPointField_integrable hδ P _ hP
  · rw [he]
    exact rwPointField_integral hδ P _ hP

end
end R532
