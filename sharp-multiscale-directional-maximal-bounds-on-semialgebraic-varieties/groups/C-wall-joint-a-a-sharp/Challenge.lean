module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Separation.Connected

-- Vocabulary from R604.ActualProjectiveDefinitions
@[expose] public section
namespace R604
open Set
noncomputable section
abbrev Ambient (n:ℕ) := EuclideanSpace ℝ (Fin n)

end
end R604

-- Vocabulary from R604.ActualFrequencyProjection
@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
abbrev AmbientL2 (n:ℕ):=Lp ℂ 2 (volume:Measure (Ambient n))

def frequencyRestriction (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):AmbientL2 n:=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f:Ambient n→ℂ))

theorem frequencyRestriction_ae (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    (frequencyRestriction n S hS f :Ambient n→ℂ)=ᵐ[volume] S.indicator (f:Ambient n→ℂ):=
  MemLp.coeFn_toLp _

theorem frequencyRestriction_add (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f g:AmbientL2 n):
    frequencyRestriction n S hS (f+g)=frequencyRestriction n S hS f+frequencyRestriction n S hS g:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (f+g),frequencyRestriction_ae n S hS f,frequencyRestriction_ae n S hS g,
    Lp.coeFn_add f g,Lp.coeFn_add (frequencyRestriction n S hS f) (frequencyRestriction n S hS g)] with x h hF hG hA hB
  rw [h,hB,Pi.add_apply,hF,hG]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

theorem frequencyRestriction_smul (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (c:ℂ) (f:AmbientL2 n):
    frequencyRestriction n S hS (c • f)=c • frequencyRestriction n S hS f:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (c • f),frequencyRestriction_ae n S hS f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (frequencyRestriction n S hS f)] with x h hF hA hB
  rw [h,hB,Pi.smul_apply,hF]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

/-- The actual orthogonal Fourier restriction on a measurable frequency
set, conjugated by the genuine unitary Plancherel transform. -/
def actualFrequencyProjection (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) :
    AmbientL2 n→ₗ[ℂ] AmbientL2 n where
  toFun f:= (Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm (frequencyRestriction n S hS ((Lp.fourierTransformₗᵢ (Ambient n) ℂ) f))
  map_add' f g:=by rw [map_add,frequencyRestriction_add,map_add]
  map_smul' c f:=by rw [map_smul,frequencyRestriction_smul,map_smul];rfl

end
end R604

-- Vocabulary from R604.ActualFlatGridCells
@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform BigOperators
noncomputable section
def flatGridCell {k m:ℕ} (q:Fin k→Fin m):Set (Ambient k):=
  {z|∀i:Fin k, ((q i).val:ℝ)/(m:ℝ)< z i ∧ z i<(((q i).val:ℝ)+1)/(m:ℝ)}

def flatGridCenter {k m:ℕ} (q:Fin k→Fin m):Ambient k:=
  WithLp.toLp 2 (fun i=>(((q i).val:ℝ)+1/2)/(m:ℝ))

theorem flatGridCenter_mem {k m:ℕ} (hm:0< m) (q:Fin k→Fin m):
    flatGridCenter q∈flatGridCell q:=by
  intro i
  change _<(((q i).val:ℝ)+1/2)/(m:ℝ) ∧ (((q i).val:ℝ)+1/2)/(m:ℝ)< _
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  constructor <;> apply (div_lt_div_iff_of_pos_right hmR).mpr <;> linarith

theorem flatGridCell_convex {k m:ℕ} (q:Fin k→Fin m):Convex ℝ (flatGridCell q):=by
  intro x hx y hy a b ha hb hab
  intro i
  change ((q i).val:ℝ)/(m:ℝ)< a*x i+b*y i ∧ a*x i+b*y i<(((q i).val:ℝ)+1)/(m:ℝ)
  have hA:=hx i
  have hB:=hy i
  have hPos:0< a∨0< b:=by by_contra! H;linarith [H.1,H.2]
  rcases hPos with h|h
  · constructor
    · have H:=add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA.1 h) (mul_le_mul_of_nonneg_left hB.1.le hb)
      rwa [←add_mul,hab,one_mul] at H
    · have H:=add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA.2 h) (mul_le_mul_of_nonneg_left hB.2.le hb)
      rwa [←add_mul,hab,one_mul] at H
  · constructor
    · have H:=add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA.1.le ha) (mul_lt_mul_of_pos_left hB.1 h)
      rwa [←add_mul,hab,one_mul] at H
    · have H:=add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA.2.le ha) (mul_lt_mul_of_pos_left hB.2 h)
      rwa [←add_mul,hab,one_mul] at H

def flatPhase {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k):ℝ:=ξ 0+∑i:Fin k,ξ i.succ*z i

theorem flatPhase_continuous_frequency {k:ℕ} (z:Ambient k):Continuous (fun ξ=> flatPhase ξ z):=by
  unfold flatPhase
  fun_prop

theorem flatPhase_combo {k:ℕ} (ξ:Ambient (k+1)) (x y:Ambient k) (a b:ℝ) (hab:a+b=1):
    flatPhase ξ (a • x+b • y)=a*flatPhase ξ x+b*flatPhase ξ y:=by
  change ξ 0+(∑i:Fin k,ξ i.succ*(a*x i+b*y i)) =
    a*(ξ 0+∑i:Fin k,ξ i.succ*x i)+b*(ξ 0+∑i:Fin k,ξ i.succ*y i)
  have H:(∑i:Fin k,ξ i.succ*(a*x i+b*y i)) =
      a*(∑i:Fin k,ξ i.succ*x i)+b*(∑i:Fin k,ξ i.succ*y i):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [H,show b=1-a by linarith]
  ring

def flatCoordinate {k:ℕ} (j:Fin k):Ambient k:=WithLp.toLp 2 (fun i=> if i=j then 1 else 0)

theorem flatPhase_shift {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k) (j:Fin k) (a:ℝ):
    flatPhase ξ (z+a • flatCoordinate j)=flatPhase ξ z+a*ξ j.succ:=by
  change ξ 0+(∑i:Fin k,ξ i.succ*(z i+a*(if i=j then 1 else 0))) =
    ξ 0+(∑i:Fin k,ξ i.succ*z i)+a*ξ j.succ
  have H:(∑i:Fin k,ξ i.succ*(a*(if i=j then 1 else 0)))=a*ξ j.succ:=by
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,mul_one,mul_comm]
    · intro i hi hij
      rw [if_neg hij,mul_zero,mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have Hsplit:(∑i:Fin k,ξ i.succ*(z i+a*(if i=j then 1 else 0))) =
      (∑i:Fin k,ξ i.succ*z i)+(∑i:Fin k,ξ i.succ*(a*(if i=j then 1 else 0))):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_add _ _ _
  rw [Hsplit,H]
  ring

theorem flatGridCell_shift {k m:ℕ} (q:Fin k→Fin m) {z:Ambient k} (hz:z∈flatGridCell q)
    (j:Fin k) {a:ℝ} (hLo:((q j).val:ℝ)/(m:ℝ)< z j+a) (hHi:z j+a<(((q j).val:ℝ)+1)/(m:ℝ)):
    z+a • flatCoordinate j∈flatGridCell q :=by
  intro i
  change ((q i).val:ℝ)/(m:ℝ)< z i+a*(if i=j then 1 else 0) ∧
      z i+a*(if i=j then 1 else 0)<(((q i).val:ℝ)+1)/(m:ℝ)
  by_cases hi:i=j
  · subst i; simpa using And.intro hLo hHi
  · simpa [hi] using hz i

def flatGridFrequency {k m:ℕ} (q:Fin k→Fin m):Set (Ambient (k+1)):=
  {ξ|∃z∈flatGridCell q,flatPhase ξ z=0}

theorem flatGridFrequency_of_signs {k m:ℕ} (q:Fin k→Fin m) {ξ:Ambient (k+1)} {x y:Ambient k}
    (hx:x∈flatGridCell q) (hy:y∈flatGridCell q) (hNeg:flatPhase ξ x<0) (hPos:0< flatPhase ξ y):
    ξ∈flatGridFrequency q :=by
  let b:ℝ:=-(flatPhase ξ x)/(flatPhase ξ y-flatPhase ξ x)
  have hB:0< b:=by unfold b;exact div_pos (neg_pos.mpr hNeg) (by linarith)
  have hB1:b<1:=by unfold b;apply (div_lt_one (by linarith)).mpr;linarith
  have hZ:(1-b) • x+b • y∈flatGridCell q:=flatGridCell_convex q hx hy (by linarith) hB.le (by ring)
  refine ⟨_,hZ,?_⟩
  rw [flatPhase_combo _ _ _ _ _ (by ring)]
  unfold b
  field_simp [show flatPhase ξ y-flatPhase ξ x≠0 by linarith]
  <;> ring

theorem flatGridFrequency_zero_or_signs {k m:ℕ} (q:Fin k→Fin m) {ξ:Ambient (k+1)}
    (hξ:ξ∈flatGridFrequency q):ξ=0∨∃x∈flatGridCell q,∃y∈flatGridCell q,flatPhase ξ x<0 ∧ 0< flatPhase ξ y:=by
  obtain ⟨z,hz,hZ⟩:=hξ
  by_cases hAll:∀i:Fin k,ξ i.succ=0
  · left
    have hZero:ξ 0=0:=by simpa [flatPhase,hAll] using hZ
    ext i
    induction i using Fin.cases with
    | zero=> exact hZero
    | succ j=> exact hAll j
  · push_neg at hAll
    obtain ⟨j,hj⟩:=hAll
    let a:ℝ:=min (z j-((q j).val:ℝ)/(m:ℝ)) ((((q j).val:ℝ)+1)/(m:ℝ)-z j)/2
    have ha:0< a:=by unfold a;exact div_pos (lt_min (sub_pos.mpr (hz j).1) (sub_pos.mpr (hz j).2)) (by norm_num)
    have haL:a< z j-((q j).val:ℝ)/(m:ℝ):=by
      have H:=min_le_left (z j-((q j).val:ℝ)/(m:ℝ)) ((((q j).val:ℝ)+1)/(m:ℝ)-z j)
      unfold a at ha ⊢
      linarith
    have haR:a<(((q j).val:ℝ)+1)/(m:ℝ)-z j:=by
      have H:=min_le_right (z j-((q j).val:ℝ)/(m:ℝ)) ((((q j).val:ℝ)+1)/(m:ℝ)-z j)
      unfold a at ha ⊢
      linarith
    have hP:=flatGridCell_shift q hz j (a:=a) (by linarith [(hz j).1]) (by linarith)
    have hM:=flatGridCell_shift q hz j (a:=-a) (by linarith) (by linarith [(hz j).2])
    have hP':flatPhase ξ (z+a • flatCoordinate j)=a*ξ j.succ:=by rw [flatPhase_shift,hZ,zero_add]
    have hM':flatPhase ξ (z+(-a) • flatCoordinate j)=(-a)*ξ j.succ:=by rw [flatPhase_shift,hZ,zero_add]
    right
    rcases lt_or_gt_of_ne hj with hn|hp
    · refine ⟨_,hP,_,hM,?_,?_⟩
      · rw [hP'];exact mul_neg_of_pos_of_neg ha hn
      · rw [hM'];exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha) hn
    · refine ⟨_,hM,_,hP,?_,?_⟩
      · rw [hM'];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hp
      · rw [hP'];exact mul_pos ha hp

theorem flatGridFrequency_measurable {k m:ℕ} (hm:0< m) (q:Fin k→Fin m):MeasurableSet (flatGridFrequency q):=by
  let U:Set (Ambient (k+1)):=⋃x∈flatGridCell q,⋃y∈flatGridCell q,
    {ξ|flatPhase ξ x<0}∩{ξ|0< flatPhase ξ y}
  have hU:IsOpen U:=isOpen_iUnion (fun x=> isOpen_iUnion (fun _=> isOpen_iUnion (fun y=> isOpen_iUnion (fun _=>
    (isOpen_lt (flatPhase_continuous_frequency x) continuous_const).inter (isOpen_lt continuous_const (flatPhase_continuous_frequency y))))))
  have hEq:flatGridFrequency q={0}∪U:=by
    ext ξ
    constructor
    · intro h
      rcases flatGridFrequency_zero_or_signs q h with hz|⟨x,hx,y,hy,hn,hp⟩
      · exact Or.inl hz
      · exact Or.inr (mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hy,hn,hp⟩⟩)
    · rintro (hz|h)
      · rw [mem_singleton_iff] at hz
        subst ξ
        exact ⟨flatGridCenter q,flatGridCenter_mem hm q,by simp [flatPhase]⟩
      · obtain ⟨x,hx,h'⟩:=mem_iUnion₂.mp h
        obtain ⟨y,hy,hs⟩:=mem_iUnion₂.mp h'
        exact flatGridFrequency_of_signs q hx hy hs.1 hs.2
  rw [hEq]
  exact (isClosed_singleton.measurableSet).union hU.measurableSet

end
end R604

-- Vocabulary from R604.ActualFlatGridWall
@[expose] public section
namespace R604
open MeasureTheory Set Filter MvPolynomial
open scoped ENNReal
noncomputable section
def flatGridCube (k:ℕ):Set (Ambient k):={z|∀i:Fin k,0< z i ∧ z i<1}

def flatGridPolynomial (k m:ℕ):MvPolynomial (Fin k) ℝ:=
  ∏i:Fin k,∏j∈Finset.Icc 1 (m-1),(X i-C ((j:ℝ)/(m:ℝ)))

def flatGridComplement (k m:ℕ):Set (Ambient k):=
  {z∈flatGridCube k|eval (fun i=> z i) (flatGridPolynomial k m)≠0}

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
theorem actual_theorem_9_1_sharpness (m L:ℕ)(hL:0< L):
    ∃ (k:ℕ) (hk:0< k),
    (flatGridPolynomial (m+1) k).totalDegree≤ L ∧
    Function.Injective (flatGridCell (k:=m+1) (m:=k)) ∧
    Set.range (flatGridCell (k:=m+1) (m:=k))=
      {C:Set (Ambient (m+1))|∃x∈flatGridComplement (m+1) k,C=connectedComponentIn (flatGridComplement (m+1) k) x} ∧
    ∃ f:AmbientL2 (m+2),0<‖f‖ ∧
      ((L:ℝ)/((m:ℝ)+1))^m*‖f‖^2≤∑j:Fin (m+1)→Fin k,
        ‖actualFrequencyProjection (m+2) (flatGridFrequency j) (flatGridFrequency_measurable hk j) f‖^2:= by sorry
end

end
end R604
