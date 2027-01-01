module
public import R604.ActualProjectionOverlap

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform BigOperators
noncomputable section

def flatGridCell {k m:ℕ} (q:Fin k→Fin m):Set (Ambient k):=
  {z|∀i:Fin k, ((q i).val:ℝ)/(m:ℝ)<z i ∧ z i<(((q i).val:ℝ)+1)/(m:ℝ)}

def flatGridCenter {k m:ℕ} (q:Fin k→Fin m):Ambient k:=
  WithLp.toLp 2 (fun i=>(((q i).val:ℝ)+1/2)/(m:ℝ))

theorem flatGridCenter_mem {k m:ℕ} (hm:0<m) (q:Fin k→Fin m):
    flatGridCenter q∈flatGridCell q:=by
  intro i
  change _<(((q i).val:ℝ)+1/2)/(m:ℝ) ∧ (((q i).val:ℝ)+1/2)/(m:ℝ)<_
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  constructor <;> apply (div_lt_div_iff_of_pos_right hmR).mpr <;> linarith

theorem flatGridCell_open {k m:ℕ} (q:Fin k→Fin m):IsOpen (flatGridCell q):=by
  have hEq:flatGridCell q=⋂i:Fin k,{z:Ambient k|((q i).val:ℝ)/(m:ℝ)<z i}∩
      {z:Ambient k|z i<(((q i).val:ℝ)+1)/(m:ℝ)}:=by ext z;simp [flatGridCell]
  rw [hEq]
  exact isOpen_iInter_of_finite (fun i=>(isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

theorem flatGridCell_convex {k m:ℕ} (q:Fin k→Fin m):Convex ℝ (flatGridCell q):=by
  intro x hx y hy a b ha hb hab
  intro i
  change ((q i).val:ℝ)/(m:ℝ)<a*x i+b*y i ∧ a*x i+b*y i<(((q i).val:ℝ)+1)/(m:ℝ)
  have hA:=hx i
  have hB:=hy i
  have hPos:0<a∨0<b:=by by_contra! H;linarith [H.1,H.2]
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

def flatDirection {k:ℕ} (z:Ambient k):Ambient (k+1):=WithLp.toLp 2 (Fin.cases 1 (fun i=>z i))

def flatPhase {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k):ℝ:=ξ 0+∑i:Fin k,ξ i.succ*z i

theorem flatPhase_eq_inner {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k):
    flatPhase ξ z=⟪ξ,flatDirection z⟫_ℝ:=by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp [flatPhase,flatDirection,Real.inner_apply,mul_comm]

theorem flatPhase_continuous_frequency {k:ℕ} (z:Ambient k):Continuous (fun ξ=>flatPhase ξ z):=by
  unfold flatPhase
  fun_prop

theorem flatPhase_combo {k:ℕ} (ξ:Ambient (k+1)) (x y:Ambient k) (a b:ℝ) (hab:a+b=1):
    flatPhase ξ (a • x+b • y)=a*flatPhase ξ x+b*flatPhase ξ y:=by
  unfold flatPhase
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp_rw [mul_add,show ∀i:Fin k,ξ i.succ*(a*x i)=a*(ξ i.succ*x i) from fun _=>by ring,
    show ∀i:Fin k,ξ i.succ*(b*y i)=b*(ξ i.succ*y i) from fun _=>by ring,
    Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show b=1-a by linarith]
  ring

def flatCoordinate {k:ℕ} (j:Fin k):Ambient k:=WithLp.toLp 2 (fun i=>if i=j then 1 else 0)

theorem flatPhase_shift {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k) (j:Fin k) (a:ℝ):
    flatPhase ξ (z+a • flatCoordinate j)=flatPhase ξ z+a*ξ j.succ:=by
  unfold flatPhase
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,flatCoordinate]
  simp_rw [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem flatGridCell_shift {k m:ℕ} (q:Fin k→Fin m) {z:Ambient k} (hz:z∈flatGridCell q)
    (j:Fin k) {a:ℝ} (hLo:((q j).val:ℝ)/(m:ℝ)<z j+a) (hHi:z j+a<(((q j).val:ℝ)+1)/(m:ℝ)):
    z+a • flatCoordinate j∈flatGridCell q :=by
  intro i
  change ((q i).val:ℝ)/(m:ℝ)<z i+a*(if i=j then 1 else 0) ∧
      z i+a*(if i=j then 1 else 0)<(((q i).val:ℝ)+1)/(m:ℝ)
  by_cases hi:i=j
  · subst i; simpa using And.intro hLo hHi
  · simpa [hi] using hz i

def flatGridFrequency {k m:ℕ} (q:Fin k→Fin m):Set (Ambient (k+1)):=
  {ξ|∃z∈flatGridCell q,flatPhase ξ z=0}

theorem flatGridFrequency_of_signs {k m:ℕ} (q:Fin k→Fin m) {ξ:Ambient (k+1)} {x y:Ambient k}
    (hx:x∈flatGridCell q) (hy:y∈flatGridCell q) (hNeg:flatPhase ξ x<0) (hPos:0<flatPhase ξ y):
    ξ∈flatGridFrequency q :=by
  let b:ℝ:=-(flatPhase ξ x)/(flatPhase ξ y-flatPhase ξ x)
  have hB:0<b:=by unfold b;exact div_pos (neg_pos.mpr hNeg) (by linarith)
  have hB1:b<1:=by unfold b;apply (div_lt_one (by linarith)).mpr;linarith
  have hZ:(1-b) • x+b • y∈flatGridCell q:=flatGridCell_convex q hx hy (by linarith) hB.le (by ring)
  refine ⟨_,hZ,?_⟩
  rw [flatPhase_combo _ _ _ _ _ (by ring)]
  unfold b
  field_simp [show flatPhase ξ y-flatPhase ξ x≠0 by linarith]
  <;> ring

theorem flatGridFrequency_zero_or_signs {k m:ℕ} (q:Fin k→Fin m) {ξ:Ambient (k+1)}
    (hξ:ξ∈flatGridFrequency q):ξ=0∨∃x∈flatGridCell q,∃y∈flatGridCell q,flatPhase ξ x<0 ∧ 0<flatPhase ξ y:=by
  obtain ⟨z,hz,hZ⟩:=hξ
  by_cases hAll:∀i:Fin k,ξ i.succ=0
  · left
    have hZero:ξ 0=0:=by simpa [flatPhase,hAll] using hZ
    ext i
    induction i using Fin.cases with
    | zero=>exact hZero
    | succ j=>exact hAll j
  · push_neg at hAll
    obtain ⟨j,hj⟩:=hAll
    let a:ℝ:=min (z j-((q j).val:ℝ)/(m:ℝ)) ((((q j).val:ℝ)+1)/(m:ℝ)-z j)/2
    have ha:0<a:=by unfold a;exact div_pos (lt_min (sub_pos.mpr (hz j).1) (sub_pos.mpr (hz j).2)) (by norm_num)
    have haL:a<z j-((q j).val:ℝ)/(m:ℝ):=by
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

theorem flatGridFrequency_measurable {k m:ℕ} (hm:0<m) (q:Fin k→Fin m):MeasurableSet (flatGridFrequency q):=by
  let U:Set (Ambient (k+1)):=⋃x∈flatGridCell q,⋃y∈flatGridCell q,
    {ξ|flatPhase ξ x<0}∩{ξ|0<flatPhase ξ y}
  have hU:IsOpen U:=isOpen_iUnion (fun x=>isOpen_iUnion (fun _=>isOpen_iUnion (fun y=>isOpen_iUnion (fun _=>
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
