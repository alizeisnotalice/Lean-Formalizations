module
public import R532.ActualRWAllRich

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem rwCellInterior_mass_strip {δ:ℝ}(hδ:0<δ)(p:ℤ×ℤ)
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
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

theorem rwPointField_integrable_strip {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    Integrable (rwPointField P w δ) rwGridMeasure:=by
  unfold rwPointField
  apply integrable_finsetSum
  intro p hp
  apply IntegrableOn.integrable_indicator _ (rwCellInterior_measurable δ p)
  exact integrableOn_const (hs:=by rw [rwCellInterior_mass_strip hδ p (hP p hp)]; exact ENNReal.ofReal_ne_top) (hC:=by simp)

theorem rwPointField_integral_strip {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    (∫z,rwPointField P w δ z ∂rwGridMeasure)=δ^2*∑p∈P,w p:=by
  unfold rwPointField
  have hInt(p:ℤ×ℤ)(hp:p∈P):Integrable ((rwCellInterior δ p).indicator (fun _=>w p)) rwGridMeasure:=by
    apply IntegrableOn.integrable_indicator _ (rwCellInterior_measurable δ p)
    exact integrableOn_const (hs:=by rw [rwCellInterior_mass_strip hδ p (hP p hp)]; exact ENNReal.ofReal_ne_top) (hC:=by simp)
  rw [integral_finsetSum _ hInt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_indicator_const _ (rwCellInterior_measurable δ p)]
  simp [Measure.real,rwCellInterior_mass_strip hδ p (hP p hp),ENNReal.toReal_ofReal (sq_nonneg δ)]

theorem rwPointField_L2_strip {δ:ℝ}(hδ:0<δ)(P:Finset (ℤ×ℤ))(w:ℤ×ℤ→ℝ)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ (Set.univ:Set ℝ)):
    MemLp (rwPointField P w δ) 2 rwGridMeasure∧
      (∫z,(rwPointField P w δ z)^2 ∂rwGridMeasure)=δ^2*∑p∈P,w p^2:=by
  have he:(fun z=>(rwPointField P w δ z)^2)=rwPointField P (fun p=>w p^2) δ:=
    funext (rwPointField_sq hδ P w)
  constructor
  · apply (memLp_two_iff_integrable_sq (rwPointField_measurable P w δ).aestronglyMeasurable).2
    rw [he]
    exact rwPointField_integrable_strip hδ P _ hP
  · rw [he]
    exact rwPointField_integral_strip hδ P _ hP

end
end R532
