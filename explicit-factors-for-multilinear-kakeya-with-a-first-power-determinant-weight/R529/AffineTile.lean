module
public import R529.ActualEntropy
public import R529.ActualLineVariation
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

abbrev Coord (n:ℕ):=Fin n→ℝ

def cubeRect {n:ℕ}(a:Coord n)(s:ℝ):Set (Coord n):=
  rectangle (fun i=>Set.Ioc (a i) (a i+s))

def closedCubeRect {n:ℕ}(a:Coord n)(s:ℝ):Set (Coord n):=Set.Icc a (fun i=>a i+s)

lemma cubeRect_measurable {n:ℕ}(a:Coord n)(s:ℝ):MeasurableSet (cubeRect a s):=
  rect_measurable _ fun _=>measurableSet_Ioc

lemma cubeRect_subset_closed {n:ℕ}(a:Coord n)(s:ℝ):cubeRect a s⊆closedCubeRect a s:=by
  intro x hx
  exact ⟨fun i=>(hx i (Set.mem_univ _)).1.le,fun i=>(hx i (Set.mem_univ _)).2⟩

lemma cubeRect_volume {n:ℕ}(a:Coord n){s:ℝ}(hs:0≤s):
    volume (cubeRect a s)=ENNReal.ofReal (s^n):=by
  rw [cubeRect,rectangle,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ioc,←ENNReal.ofReal_pow hs]

lemma cubeRect_finite {n:ℕ}(a:Coord n){s:ℝ}(hs:0≤s):
    IsFiniteMeasure ((volume:Measure (Coord n)).restrict (cubeRect a s)):=
  ⟨by rw [Measure.restrict_apply_univ,cubeRect_volume a hs];exact ENNReal.ofReal_lt_top⟩

lemma cubeRect_integrable {n:ℕ}{E:Type*}[NormedAddCommGroup E]{f:Coord n→E}(hf:Continuous f)(a:Coord n)(s:ℝ):
    IntegrableOn f (cubeRect a s) volume:=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc (a:=a) (b:=fun i=>a i+s))).mono_set (cubeRect_subset_closed a s)

def columns {n:ℕ}(v:Fin n→Coord n):Matrix (Fin n) (Fin n) ℝ:=fun j i=>v i j

def tileDerivative {n:ℕ}(v:Fin n→Coord n)(l:ℝ):Coord n→L[ℝ] Coord n:=
  ((l • columns v).toLin').toContinuousLinearMap

def tileMap {n:ℕ}(z:Coord n)(v:Fin n→Coord n)(l:ℝ)(t:Coord n):Coord n:=
  z+tileDerivative v l t

lemma tileDerivative_apply {n:ℕ}(v:Fin n→Coord n)(l:ℝ)(t:Coord n)(j:Fin n):
    tileDerivative v l t j=l*∑i,v i j*t i:=by
  unfold tileDerivative
  change ((l • columns v).toLin' t) j=_
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,columns,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

lemma tileMap_coordinate {n:ℕ}(z:Coord n)(v:Fin n→Coord n)(l:ℝ)(t:Coord n)(j:Fin n):
    tileMap z v l t j=z j+l*∑i,v i j*t i:=by
  simp [tileMap,Pi.add_apply,tileDerivative_apply]

lemma tileDerivative_single {n:ℕ}(v:Fin n→Coord n)(l:ℝ)(i:Fin n):
    tileDerivative v l (Pi.single i 1)=l•v i:=by
  funext j
  rw [tileDerivative_apply,Pi.smul_apply,smul_eq_mul]
  simp [Pi.single_apply,mul_ite]

lemma tileMap_hasFDerivAt {n:ℕ}(z:Coord n)(v:Fin n→Coord n)(l:ℝ)(t:Coord n):
    HasFDerivAt (tileMap z v l) (tileDerivative v l) t:=
  (tileDerivative v l).hasFDerivAt.const_add z

lemma tileMap_contDiff {n:ℕ}(z:Coord n)(v:Fin n→Coord n)(l:ℝ):ContDiff ℝ 1 (tileMap z v l):=
  contDiff_const.add (tileDerivative v l).contDiff

lemma tileDerivative_det {n:ℕ}(v:Fin n→Coord n)(l:ℝ):
    (tileDerivative v l).det=l^n*(columns v).det:=by
  change LinearMap.det ((l • columns v).toLin')=_
  rw [LinearMap.det_toLin',Matrix.det_smul,Fintype.card_fin]

lemma tileMap_injective {n:ℕ}(z:Coord n)(v:Fin n→Coord n){l:ℝ}(hl:l≠0)(hv:(columns v).det≠0):
    Function.Injective (tileMap z v l):=by
  intro x y h
  have hlin:(tileDerivative v l) x=(tileDerivative v l) y:=add_left_cancel h
  apply Matrix.mulVec_injective_of_det_ne_zero (M:=l•columns v) (by rw [Matrix.det_smul];exact mul_ne_zero (pow_ne_zero _ hl) hv)
  exact hlin

lemma tileMap_jacobian {n:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (z:Coord n)(v:Fin n→Coord n){l:ℝ}(hl:0<l)(hv:(columns v).det≠0)(g:Coord n→E):
    (∫x in tileMap z v l '' unitCube n,g x)=
      (l^n*|(columns v).det|) • ∫t in unitCube n,g (tileMap z v l t):=by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (unitCube_measurable n)
    (fun t _=>(tileMap_hasFDerivAt z v l t).hasFDerivWithinAt) (tileMap_injective z v hl.ne' hv).injOn]
  simp_rw [tileDerivative_det,abs_mul,abs_of_nonneg (pow_nonneg hl.le n)]
  rw [integral_smul]

lemma tileMap_inside {n:ℕ}(a z:Coord n)(v:Fin n→Coord n){s l:ℝ}(hl:0≤l)
    (hv:∀i j,|v i j|≤1)
    (hz:z∈cubeRect (fun i=>a i+n*l) (s-2*(n*l)))(t:Coord n)(ht:t∈closedUnitCube n):
    tileMap z v l t∈cubeRect a s:=by
  intro j hj
  have hb:|∑i,v i j*t i|≤n:=by
    calc
      _≤∑i:Fin n,|v i j*t i|:=abs_sum_le_sum_abs _ _
      _≤∑i:Fin n,(1:ℝ):=by
        apply sum_le_sum;intro i hi
        rw [abs_mul,abs_of_nonneg (ht.1 i)]
        exact (mul_le_mul (hv i j) (ht.2 i) (ht.1 i) zero_le_one).trans_eq (one_mul _)
      _=_:=by simp
  have H:=hz j (Set.mem_univ _)
  change a j+n*l<z j ∧ z j≤a j+n*l+(s-2*(n*l)) at H
  have hb' := abs_le.mp hb
  rw [tileMap_coordinate]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hb'.1 hl,H.1],by nlinarith [mul_le_mul_of_nonneg_left hb'.2 hl,H.2]⟩

end
end R529
