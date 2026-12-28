module
public import R529.RadialLocal

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

variable {n:ℕ}

lemma cubeProb_eq_normalizedCube (a:Coord n){s:ℝ}(hs:0<s):
    cubeProb a s=normalizedCubeMeasure a s:=by
  letI (i:Fin n):IsProbabilityMeasure (lineMeasure (a i) s):=lineMeasure_probability _ hs
  unfold cubeProb normalizedCubeMeasure
  rw [cubeRect,rect_restrict_pi _ (fun _=>measurableSet_Ioc)]
  apply Measure.pi_eq
  intro t ht
  rw [smul_apply,Measure.pi_pi]
  simp only [lineMeasure,smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (inv_nonneg.mpr hs.le),inv_pow]

/-- Actual nonnegative equal-side finite step probability. The cells need
only be disjoint; the grid approximation below produces such a family. -/
structure StepDensity (n:ℕ) where
  count:ℕ
  side:ℝ
  radius:ℝ
  corner:Fin count→Coord n
  weight:Fin count→ℝ
  side_pos:0<side
  radius_pos:0<radius
  radius_ge:side≤radius
  weight_nonneg:∀i,0≤weight i
  weight_sum:∑i,weight i=1
  cell_disj:Pairwise (fun i j=>Disjoint (cubeRect (corner i) side) (cubeRect (corner j) side))
  contained:∀i x,x∈cubeRect (corner i) side→‖(WithLp.toLp 2 x:Space n)‖≤radius
  corner_bounds:∀i j,-radius≤corner i j ∧ corner i j+side≤radius

namespace StepDensity

def value (P:StepDensity n)(x:Coord n):ℝ:=
  ∑i:Fin P.count,(cubeRect (P.corner i) P.side).indicator (fun _=>P.weight i/P.side^n) x

lemma value_nonneg (P:StepDensity n)(x:Coord n):0≤P.value x:=by
  apply sum_nonneg
  intro i hi
  apply Set.indicator_nonneg
  intro x hx
  exact div_nonneg (P.weight_nonneg i) (pow_nonneg P.side_pos.le _)

lemma value_measurable (P:StepDensity n):Measurable P.value:=by
  unfold value
  exact Finset.measurable_fun_sum _ (fun i _=>measurable_const.indicator (cubeRect_measurable _ _))

lemma value_eq_cell (P:StepDensity n)(i:Fin P.count){x:Coord n}(hx:x∈cubeRect (P.corner i) P.side):
    P.value x=P.weight i/P.side^n:=by
  classical
  unfold value
  rw [Finset.sum_eq_single i (fun j _ hj=>?_) (fun h=>False.elim (h (mem_univ _))),indicator_of_mem hx]
  exact indicator_of_notMem (fun H=>Set.disjoint_left.mp (P.cell_disj hj) H hx) _

lemma value_eq_zero_off (P:StepDensity n){x:Coord n}(hx:∀i:Fin P.count,x∉cubeRect (P.corner i) P.side):
    P.value x=0:=by simp [value,indicator_of_notMem (hx _)]

lemma value_pos_exists_cell (P:StepDensity n){x:Coord n}(hx:0<P.value x):
    ∃i:Fin P.count,x∈cubeRect (P.corner i) P.side:=by
  by_contra! h
  linarith [P.value_eq_zero_off h]

lemma value_support (P:StepDensity n){x:Coord n}(hx:0<P.value x):
    ‖(WithLp.toLp 2 x:Space n)‖≤P.radius:=by
  obtain ⟨i,hi⟩:=P.value_pos_exists_cell hx
  exact P.contained i x hi

lemma value_integrable (P:StepDensity n):Integrable P.value volume:=by
  unfold value
  apply integrable_finsetSum _ (fun i _=>?_)
  apply (integrableOn_const (by rw [cubeRect_volume _ P.side_pos.le];exact ENNReal.ofReal_ne_top)).integrable_indicator
  exact cubeRect_measurable _ _

lemma value_integral (P:StepDensity n):(∫x,P.value x)=1:=by
  unfold value
  rw [integral_finsetSum _ (fun i _=>(integrableOn_const (by rw [cubeRect_volume _ P.side_pos.le];exact ENNReal.ofReal_ne_top)).integrable_indicator (cubeRect_measurable _ _))]
  have he(i:Fin P.count):∫x,(cubeRect (P.corner i) P.side).indicator (fun _=>P.weight i/P.side^n) x=P.weight i:=by
    rw [integral_indicator (cubeRect_measurable _ _),integral_const,measureReal_def,Measure.restrict_apply_univ,
      cubeRect_volume _ P.side_pos.le,ENNReal.toReal_ofReal (pow_nonneg P.side_pos.le _),smul_eq_mul]
    field_simp [P.side_pos.ne']
  simp_rw [he]
  exact P.weight_sum

def tripleCorner (P:StepDensity n)(i:Fin P.count):Coord n:=fun j=>P.corner i j-P.side

def tripleMeasure (P:StepDensity n):Measure (Coord n):=
  cubeMixture P.tripleCorner P.weight (3*P.side)

instance (P:StepDensity n):IsProbabilityMeasure P.tripleMeasure:=
  cubeMixture_probability P.tripleCorner P.weight (by linarith [P.side_pos]) P.weight_nonneg P.weight_sum

def aroundCorner (P:StepDensity n)(x:Coord n):Coord n:=fun j=>x j-P.side/2

lemma around_inside_triple (P:StepDensity n)(i:Fin P.count){x:Coord n}(hx:x∈cubeRect (P.corner i) P.side):
    cubeRect (P.aroundCorner x) P.side⊆cubeRect (P.tripleCorner i) (3*P.side):=by
  intro y hy j hj
  have H:=hx j (Set.mem_univ _)
  have H':=hy j (Set.mem_univ _)
  dsimp [aroundCorner,tripleCorner] at H' ⊢
  exact ⟨by linarith [H.1,H'.1,P.side_pos],by linarith [H.2,H'.2,P.side_pos]⟩

lemma triple_density (P:StepDensity n){x:Coord n}(hx:0<P.value x):
    ENNReal.ofReal (P.value x/(3:ℝ)^n) • volume.restrict (cubeRect (P.aroundCorner x) P.side)≤P.tripleMeasure:=by
  obtain ⟨i,hi⟩:=P.value_pos_exists_cell hx
  unfold tripleMeasure cubeMixture
  apply le_trans _ (Finset.single_le_sum (f:=fun i=>ENNReal.ofReal (P.weight i) • cubeProb (P.tripleCorner i) (3*P.side))
    (fun _ _=>bot_le) (mem_univ i))
  rw [cubeProb_eq_normalizedCube _ (by linarith [P.side_pos]),normalizedCubeMeasure,smul_smul]
  rw [←ENNReal.ofReal_mul (P.weight_nonneg i),P.value_eq_cell i hi]
  have he:P.weight i/P.side^n/(3:ℝ)^n=P.weight i*((3*P.side)^n)⁻¹:=by rw [mul_pow];field_simp [P.side_pos.ne']
  rw [he]
  apply Measure.le_iff.mpr
  intro t ht
  simp only [smul_apply,smul_eq_mul]
  gcongr
  exact P.around_inside_triple i hi

end StepDensity
end
end R529
