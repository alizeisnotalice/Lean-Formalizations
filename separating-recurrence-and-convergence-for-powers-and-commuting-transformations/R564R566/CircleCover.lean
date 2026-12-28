module
public import R564R566.CircleGrid
public import R564R566.PollardTriple
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Pointwise
open Set MeasureTheory Finset Filter Topology

namespace PTZ.R564R566

def circlePairSet (U V C : Set UnitAddCircle) : Set (UnitAddCircle×UnitAddCircle) :=
  {z|z.1∈U ∧ z.2∈V ∧ -(z.1+z.2)∈C}

theorem circlePairSet_measurable {U V C : Set UnitAddCircle}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hC : MeasurableSet C) :
    MeasurableSet (circlePairSet U V C) :=
  (measurable_fst hU).inter ((measurable_snd hV).inter
    ((measurable_fst.add measurable_snd).neg hC))

theorem compact_triple_separation {U V C : Set UnitAddCircle} (hU : IsCompact U)
    (hV : IsCompact V) (hC : IsCompact C) {ξ : UnitAddCircle} (hξ : ξ∉U+V+C) :
    ∃ δ>0,∀ u∈U,∀ v∈V,∀ c∈C,δ≤dist ξ (u+v+c) := by
  let f : (UnitAddCircle×UnitAddCircle)×UnitAddCircle→UnitAddCircle := fun z=>z.1.1+z.1.2+z.2
  let K := (U×ˢV)×ˢC
  have hK : IsCompact K := (hU.prod hV).prod hC
  have hf : Continuous f := by unfold f; fun_prop
  have himage : f '' K = U+V+C := by
    ext z; constructor
    · rintro ⟨⟨⟨u,v⟩,c⟩,⟨⟨hu,hv⟩,hc⟩,rfl⟩
      exact Set.mem_add.mpr ⟨u+v, Set.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,c,hc,rfl⟩
    · intro hz
      obtain ⟨w,hw,c,hc,rfl⟩ := Set.mem_add.mp hz
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hw
      exact ⟨((u,v),c),⟨⟨hu,hv⟩,hc⟩,rfl⟩
  have hc : IsClosed (U+V+C) := by rw [←himage]; exact (hK.image hf).isClosed
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl ξ hξ
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv c hc
  by_contra hn
  have hz : u+v+c∈U+V+C := Set.mem_add.mpr ⟨u+v,Set.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,c,hc,rfl⟩
  have hb : u+v+c∈Metric.ball ξ δ := Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge hn)
  exact hball hb hz

theorem circle_missing_grid {p : ℕ} [Fact p.Prime] {U V C : Set UnitAddCircle}
    {ξ : UnitAddCircle} {δ : ℝ}
    (hsep : ∀ u∈U,∀ v∈V,∀ c∈C,δ≤dist ξ (u+v+c))
    (hp : 5/(p:ℝ)<δ) :
    ∃ ξ₀ : ZMod p, ξ₀∉gridNear p U (1/(p:ℝ))+gridNear p V (1/(p:ℝ))+gridNear p C (2/(p:ℝ)) := by
  classical
  obtain ⟨ξ₀,hξ₀⟩ := circle_grid_approx (p:=p) ξ
  refine ⟨ξ₀,?_⟩
  intro hz
  obtain ⟨w,hw,c,hc,he⟩ := Finset.mem_add.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hw
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  obtain ⟨u,hu,ha'⟩ := ha'
  obtain ⟨v,hv,hb'⟩ := hb'
  obtain ⟨z,hz',hc'⟩ := hc'
  have h₁ := dist_add_add_le (ZMod.toAddCircle a) (ZMod.toAddCircle b) u v
  have h₂ := dist_add_add_le (ZMod.toAddCircle a+ZMod.toAddCircle b) (ZMod.toAddCircle c) (u+v) z
  have h₃ := dist_triangle ξ (ZMod.toAddCircle ξ₀) (u+v+z)
  rw [dist_comm ξ (ZMod.toAddCircle ξ₀),←he,map_add,map_add] at h₃
  rw [←he,map_add,map_add] at hξ₀
  simp only [div_eq_mul_inv,one_mul] at hp ha' hb' hc' hξ₀
  linarith [hsep u hu v hv z hz']

def circleMap (z : ℝ×ℝ) : UnitAddCircle×UnitAddCircle :=
  ((z.1:UnitAddCircle),(z.2:UnitAddCircle))

theorem grid_real_cover {p : ℕ} [Fact p.Prime] (U V C : Set UnitAddCircle) :
    (circleMap ⁻¹' circlePairSet U V C) ∩ ((Ico (0:ℝ) 1)×ˢ(Ico (0:ℝ) 1)) ⊆
      ⋃ q∈gridPairs (gridNear p U (1/(p:ℝ))) (gridNear p V (1/(p:ℝ))) (gridNear p C (2/(p:ℝ))),
        gridCell q.1 ×ˢ gridCell q.2 := by
  classical
  rintro ⟨x,y⟩ ⟨⟨hu,hv,hc⟩,⟨hx,hy⟩⟩
  obtain ⟨a,ha⟩ := gridCell_cover (p:=p) hx
  obtain ⟨b,hb⟩ := gridCell_cover (p:=p) hy
  have hda := gridCell_dist ha
  have hdb := gridCell_dist hb
  have hdc : dist (ZMod.toAddCircle (-(a+b))) (-((x:UnitAddCircle)+(y:UnitAddCircle))) < 2/(p:ℝ) := by
    rw [map_neg,map_add,dist_neg_neg]
    have h := dist_add_add_le (ZMod.toAddCircle a) (ZMod.toAddCircle b) (x:UnitAddCircle) (y:UnitAddCircle)
    change dist (ZMod.toAddCircle a) (x:UnitAddCircle)<_ at hda
    change dist (ZMod.toAddCircle b) (y:UnitAddCircle)<_ at hdb
    simp only [div_eq_mul_inv,one_mul] at hda hdb ⊢
    linarith
  apply mem_iUnion.mpr
  refine ⟨(a,b),mem_iUnion.mpr ⟨?_,⟨ha,hb⟩⟩⟩
  unfold gridPairs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩
  all_goals unfold gridNear
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(x:UnitAddCircle),hu,hda⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(y:UnitAddCircle),hv,hdb⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨-((x:UnitAddCircle)+(y:UnitAddCircle)),hc,hdc⟩⟩

theorem circleMap_preserving :
    MeasurePreserving circleMap
      (((volume : Measure ℝ).restrict (Ico (0:ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ico (0:ℝ) 1))) (volume : Measure (UnitAddCircle×UnitAddCircle)) := by
  have h := UnitAddCircle.measurePreserving_mk 0
  simp only [zero_add] at h
  have he : (volume : Measure ℝ).restrict (Ico (0:ℝ) 1) =
      volume.restrict (Ioc (0:ℝ) 1) := Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [←he] at h
  exact h.prod h

theorem circle_pair_grid_bound {p : ℕ} [Fact p.Prime] {U V C : Set UnitAddCircle}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hC : MeasurableSet C)
    {ξ₀ : ZMod p} (hξ₀ : ξ₀∉gridNear p U (1/(p:ℝ))+gridNear p V (1/(p:ℝ))+gridNear p C (2/(p:ℝ))) :
    volume (circlePairSet U V C) ≤ ENNReal.ofReal (((p+1:ℝ)^2+3)/(12*p^2)) := by
  classical
  let I : Set ℝ := Ico 0 1
  let A := gridNear p U (1/(p:ℝ))
  let B := gridNear p V (1/(p:ℝ))
  let D := gridNear p C (2/(p:ℝ))
  let Q := gridPairs A B D
  have hMap := circleMap_preserving
  have hEq : volume (circlePairSet U V C) =
      (volume : Measure (ℝ×ℝ)) ((circleMap ⁻¹' circlePairSet U V C) ∩ (I×ˢ I)) := by
    have hm := circlePairSet_measurable hU hV hC
    rw [←hMap.measure_preimage hm.nullMeasurableSet,Measure.prod_restrict]
    rw [Measure.restrict_apply (hMap.measurable hm)]
    rfl
  have hCover : (circleMap ⁻¹' circlePairSet U V C) ∩ (I×ˢ I) ⊆ ⋃ q∈Q,gridCell q.1×ˢgridCell q.2 :=
    grid_real_cover U V C
  have hFine : 12*Q.card≤(p+1)^2+3 := by rw [show Q.card=tripleCount A B D from gridPairs_card A B D]; exact triple_finite_bound A B D ξ₀ hξ₀
  rw [hEq]
  calc
    _ ≤ volume (⋃ q∈Q,gridCell q.1×ˢgridCell q.2) := measure_mono hCover
    _ ≤ ∑ q∈Q, volume (gridCell q.1×ˢgridCell q.2) := measure_biUnion_finset_le _ _
    _ = Q.card * (ENNReal.ofReal (1/(p:ℝ)))^2 := by
      have h : ∀ q : ZMod p×ZMod p,volume (gridCell q.1×ˢgridCell q.2) =
          (ENNReal.ofReal (1/(p:ℝ)))^2 := by
        intro q
        change (volume.prod volume) (gridCell q.1×ˢgridCell q.2) = _
        rw [Measure.prod_prod,gridCell_measure,gridCell_measure,pow_two]
      simp_rw [h]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out:Nat.Prime p).pos
      have hFine' : (12:ℝ)*Q.card≤(p+1:ℝ)^2+3 := by exact_mod_cast hFine
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by positivity)]
      field_simp
      nlinarith

end PTZ.R564R566
