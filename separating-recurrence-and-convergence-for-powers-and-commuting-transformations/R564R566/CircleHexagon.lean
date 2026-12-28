module
public import R564R566.CircleAreaUpper
public import R564R566.HexagonArea
@[expose] public section
noncomputable section
open scoped ENNReal Pointwise
open Set MeasureTheory Filter Topology

namespace PTZ.R564R566

def centeredArc (h : ℝ) : Set UnitAddCircle := {x| ‖x‖<h}

theorem centeredArc_measurable (h : ℝ) : MeasurableSet (centeredArc h) :=
  measurableSet_lt continuous_norm.measurable measurable_const

theorem centeredArc_neg (h : ℝ) : -(centeredArc h)=centeredArc h := by
  ext x; simp [centeredArc,Set.mem_neg]

theorem circle_centeredMap_preserving :
    MeasurePreserving circleMap
      (((volume : Measure ℝ).restrict (Ioc (-1/2) (1/2))).prod
        ((volume : Measure ℝ).restrict (Ioc (-1/2) (1/2))))
      (volume : Measure (UnitAddCircle×UnitAddCircle)) := by
  have h := UnitAddCircle.measurePreserving_mk (-1/2)
  have h' : (-1/2:ℝ)+1=1/2 := by ring
  rw [h'] at h
  exact h.prod h

theorem circleHexagon_preimage {h : ℝ} (hh : 0<h) (hsmall : h≤1/4) :
    (circleMap ⁻¹' circlePairSet (centeredArc h) (centeredArc h) (centeredArc h)) ∩
      ((Ioc (-1/2:ℝ) (1/2))×ˢ(Ioc (-1/2:ℝ) (1/2))) = realHexagon h := by
  ext z
  rcases z with ⟨x,y⟩
  change (‖(x:UnitAddCircle)‖<h ∧ ‖(y:UnitAddCircle)‖<h ∧
    ‖-((x:UnitAddCircle)+(y:UnitAddCircle))‖<h) ∧
    (x∈Ioc (-1/2:ℝ) (1/2) ∧ y∈Ioc (-1/2:ℝ) (1/2)) ↔
    |x|<h ∧ |y|<h ∧ |x+y|<h
  constructor
  · rintro ⟨⟨hx,hy,hxy⟩,⟨hx',hy'⟩⟩
    have hnx : ‖(x:UnitAddCircle)‖=|x| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by
        rw [abs_le]; norm_num at *; exact ⟨hx'.1.le,hx'.2⟩)
    have hny : ‖(y:UnitAddCircle)‖=|y| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by
        rw [abs_le]; norm_num at *; exact ⟨hy'.1.le,hy'.2⟩)
    rw [hnx] at hx; rw [hny] at hy
    have hnxy : ‖((x+y:ℝ):UnitAddCircle)‖=|x+y| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by
        have h := abs_add_le x y; norm_num; linarith)
    rw [norm_neg,←AddCircle.coe_add,hnxy] at hxy
    exact ⟨hx,hy,hxy⟩
  · rintro ⟨hx,hy,hxy⟩
    have hnx : ‖(x:UnitAddCircle)‖=|x| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by norm_num; linarith)
    have hny : ‖(y:UnitAddCircle)‖=|y| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by norm_num; linarith)
    have hnxy : ‖((x+y:ℝ):UnitAddCircle)‖=|x+y| :=
      (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by norm_num; linarith)
    rw [←hnx] at hx; rw [←hny] at hy
    refine ⟨⟨hx,hy,by rwa [norm_neg,←AddCircle.coe_add,hnxy]⟩,?_⟩
    rw [hnx] at hx; rw [hny] at hy
    have h1 := abs_lt.mp hx
    have h2 := abs_lt.mp hy
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem circleHexagon_area {h : ℝ} (hh : 0<h) (hsmall : h≤1/4) :
    volume (circlePairSet (centeredArc h) (centeredArc h) (centeredArc h)) =
      ENNReal.ofReal (3*h^2) := by
  have hm := circlePairSet_measurable (centeredArc_measurable h) (centeredArc_measurable h) (centeredArc_measurable h)
  rw [←circle_centeredMap_preserving.measure_preimage hm.nullMeasurableSet,Measure.prod_restrict,
    Measure.restrict_apply (circle_centeredMap_preserving.measurable hm)]
  change volume ((circleMap ⁻¹' circlePairSet (centeredArc h) (centeredArc h) (centeredArc h))∩
    ((Ioc (-1/2:ℝ) (1/2))×ˢ(Ioc (-1/2:ℝ) (1/2))))=_
  rw [circleHexagon_preimage hh hsmall,realHexagon_area hh]

theorem centeredArc_length {h : ℝ} (hh : 0<h) (hsmall : h≤1/2) :
    volume (centeredArc h)=ENNReal.ofReal (2*h) := by
  have hmp := UnitAddCircle.measurePreserving_mk (-1/2)
  have he : (-1/2:ℝ)+1=1/2 := by ring
  rw [he] at hmp
  rw [←hmp.measure_preimage (centeredArc_measurable h).nullMeasurableSet,
    Measure.restrict_apply (hmp.measurable (centeredArc_measurable h))]
  have hset : ((fun x:ℝ=>(x:UnitAddCircle)) ⁻¹' centeredArc h)∩Ioc (-1/2:ℝ) (1/2)=Ioo (-h) h := by
    ext x
    change (‖(x:UnitAddCircle)‖<h ∧ x∈Ioc (-1/2:ℝ) (1/2)) ↔ x∈Ioo (-h) h
    constructor
    · rintro ⟨hx,hi⟩
      rw [(AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by
        rw [abs_le]; norm_num; constructor <;> linarith [hi.1,hi.2])] at hx
      exact abs_lt.mp hx
    · intro hx
      have hab := abs_lt.mpr hx
      refine ⟨?_,⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
      rw [(AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by norm_num; linarith)]
      exact hab
  rw [hset,Real.volume_Ioo]
  congr 1; ring

theorem centeredArc_missing :
    ∃ ξ : UnitAddCircle, ξ∉centeredArc (1/6)+centeredArc (1/6)-centeredArc (1/6) := by
  refine ⟨((1/2:ℝ):UnitAddCircle),?_⟩
  intro hx
  obtain ⟨z,hz,c,hc,he⟩ := Set.mem_sub.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hz
  have ha' : ‖a‖<1/6 := ha
  have hb' : ‖b‖<1/6 := hb
  have hc' : ‖c‖<1/6 := hc
  have hnorm : ‖((1/2:ℝ):UnitAddCircle)‖=1/2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by norm_num)]; norm_num
  have h := norm_sub_le (a+b) c
  have h' := norm_add_le a b
  rw [he,hnorm] at h
  linarith

theorem centeredArc_area_attained :
    unitCircleTripleIntegral (centeredArc (1/6)) (centeredArc (1/6)) (centeredArc (1/6)) = 1/12 := by
  rw [circle_integral_eq_area (centeredArc_measurable _) (centeredArc_measurable _) (centeredArc_measurable _),
    centeredArc_neg,circleHexagon_area (by norm_num) (by norm_num)]
  norm_num

theorem complete_area :
    (∀ U V W : Set UnitAddCircle, MeasurableSet U → MeasurableSet V → MeasurableSet W →
      (∃ ξ : UnitAddCircle,ξ∉U+V-W) → unitCircleTripleIntegral U V W ≤ 1/12) ∧
    (∃ ξ : UnitAddCircle,ξ∉centeredArc (1/6)+centeredArc (1/6)-centeredArc (1/6)) ∧
    unitCircleTripleIntegral (centeredArc (1/6)) (centeredArc (1/6)) (centeredArc (1/6))=1/12 :=
  ⟨fun _ _ _=>circle_area_upper,centeredArc_missing,centeredArc_area_attained⟩

end PTZ.R564R566
