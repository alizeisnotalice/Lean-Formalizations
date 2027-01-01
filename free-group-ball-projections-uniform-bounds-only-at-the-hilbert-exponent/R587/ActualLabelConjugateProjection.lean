module
public import R587.ActualLabelConjugateWords
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {I:Type} [DecidableEq I]

def projectionLinearAlgebra (Q:A)(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q):StarSubalgebra ℂ A where
  carrier:={a|∃c d:ℂ,a=c•(1:A)+d•Q}
  mul_mem':=by
    rintro x y ⟨c,d,rfl⟩ ⟨e,f,rfl⟩
    refine ⟨c*e,c*f+d*e+d*f,?_⟩
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hQ,smul_smul]
    module
  one_mem':=⟨1,0,by simp⟩
  add_mem':=by
    rintro x y ⟨c,d,rfl⟩ ⟨e,f,rfl⟩
    exact ⟨c+e,d+f,by module⟩
  zero_mem':=⟨0,0,by simp⟩
  algebraMap_mem':=fun c=>⟨c,0,by rw [Algebra.algebraMap_eq_smul_one,zero_smul,add_zero]⟩
  star_mem':=by
    rintro x ⟨c,d,rfl⟩
    exact ⟨star c,star d,by simp [star_add,star_smul,show star Q=Q from hS]⟩

theorem projectionLinearAlgebra_gen (Q:A)(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q):
    Q∈projectionLinearAlgebra Q hQ hS:=⟨0,1,by simp⟩

theorem projectionLinearAlgebra_centered (τ:ComplexTracialState A)(Q:A)(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q)
    {t:ℝ}(hTr:τ.complexTrace Q=t){X:A}(hX:X∈projectionLinearAlgebra Q hQ hS)(hz:τ.complexTrace X=0):
    ∃d:ℂ,X=d•(Q-t•1):=by
  obtain ⟨c,d,rfl⟩:=hX
  refine ⟨d,?_⟩
  rw [map_add,map_smul,map_smul,τ.normalized,hTr,smul_eq_mul,smul_eq_mul,mul_one] at hz
  have he:c= -d*(t:ℂ):=by linear_combination hz
  rw [he,smul_sub]
  rw [show t•(1:A)=(t:ℂ)•(1:A) from (IsScalarTower.algebraMap_smul ℂ t (1:A)).symm,smul_smul]
  module

theorem labelConjugate_idem (U:I→unitary A)(Q:A)(hQ:Q*Q=Q)(i:I):
    labelConjugate U Q i*labelConjugate U Q i=labelConjugate U Q i:=by
  unfold labelConjugate
  have he:star (U i:A)*(U i:A)=1:=(U i).property.1
  calc
    _=(U i:A)*Q*(star (U i:A)*(U i:A))*Q*star (U i:A):=by noncomm_ring
    _=_:=by rw [he,mul_one,mul_assoc (U i:A),hQ]

theorem labelConjugate_selfadjoint (U:I→unitary A)(Q:A)(hS:IsSelfAdjoint Q)(i:I):
    IsSelfAdjoint (labelConjugate U Q i):=by
  unfold labelConjugate IsSelfAdjoint
  rw [star_mul,star_mul,star_star,show star Q=Q from hS,mul_assoc]

theorem labelConjugate_trace (τ:ComplexTracialState A)(U:I→unitary A)(Q:A)(i:I):
    τ.complexTrace (labelConjugate U Q i)=τ.complexTrace Q:=by
  unfold labelConjugate
  rw [τ.tracial,←mul_assoc (star (U i:A)) (U i:A),show star (U i:A)*(U i:A)=1 from (U i).property.1,one_mul]

theorem labelConjugate_center (U:I→unitary A)(Q:A)(t:ℝ)(i:I):
    labelConjugate U Q i-t•1=labelConjugate U (Q-t•1) i:=by
  unfold labelConjugate
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,show (U i:A)*star (U i:A)=1 from (U i).property.2]

theorem actual_label_conjugate_free (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(U:I→unitary A)(Q:A)(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q)
    {t:ℝ}(hMem:Q∈F 0)(hTr:τ.complexTrace Q=t)
    (hU:∀i,(U i:A)∈F 1)(hu:∀i,τ.complexTrace (U i:A)=0)
    (hPair:∀i j,i≠j→τ.complexTrace (star (U i:A)*(U j:A))=0):
    IndexedProjection.IndexedFreeFamily τ
      (fun i=>projectionLinearAlgebra (labelConjugate U Q i) (labelConjugate_idem U Q hQ i) (labelConjugate_selfadjoint U Q hS i)):=by
  intro w hne hw hc
  let Z:=Q-t•1
  have hZ:Z∈F 0:=(F 0).sub_mem hMem ((F 0).smul_mem (F 0).one_mem t)
  have hz:τ.complexTrace Z=0:=by
    unfold Z
    have H:τ.complexTrace (t•(1:A))=t•τ.complexTrace (1:A):=τ.complexTrace.toLinearMap.map_smul_of_tower t (1:A)
    rw [map_sub,H,τ.normalized,hTr]
    simp [Complex.real_smul]
  have hs:∀a∈w,∃c:ℂ,a.2=c•labelConjugate U Z a.1:=by
    intro a ha
    obtain ⟨d,hd⟩:=projectionLinearAlgebra_centered τ _ _ _
      (by rw [labelConjugate_trace,hTr]) (hw a ha).1 (hw a ha).2
    refine ⟨d,?_⟩
    rw [←labelConjugate_center]
    exact hd
  have Haux (w:List (I×A))(hs:∀a∈w,∃c:ℂ,a.2=c•labelConjugate U Z a.1):
      ∃c:ℂ,(w.map Prod.snd).prod=c•((w.map Prod.fst).map (labelConjugate U Z)).prod:=by
    induction w with
    | nil=>exact ⟨1,by simp⟩
    | cons a w ih=>
      have htail:∀b∈w,∃c:ℂ,b.2=c•labelConjugate U Z b.1:=fun b hb=>hs b (List.mem_cons_of_mem _ hb)
      obtain ⟨c,hc'⟩:=hs a (by simp)
      obtain ⟨d,hd⟩:=ih htail
      refine ⟨c*d,?_⟩
      simp only [List.map_cons,List.prod_cons,hc',hd,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm d c]
  obtain ⟨c,he⟩:=Haux w hs
  rw [he,map_smul,actual_label_conjugate_word_zero τ F hF U Z hZ hz hU hu hPair _
    ((List.isChain_map Prod.fst).mpr hc) (by simpa using hne),smul_zero]

theorem actual_label_conjugate_sum_norm (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(U:I→unitary A)(Q:A)(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q)
    {t:ℝ}(ht:0≤t)(ht1:t≤1)(hMem:Q∈F 0)(hTr:τ.complexTrace Q=t)
    (hU:∀i,(U i:A)∈F 1)(hu:∀i,τ.complexTrace (U i:A)=0)
    (hPair:∀i j,i≠j→τ.complexTrace (star (U i:A)*(U j:A))=0)
    (S:Finset I)(hSCard:(S.card:ℝ)*t=1):
    ‖∑ i∈S,labelConjugate U Q i‖≤4:=by
  apply IndexedProjection.actual_freeProjection_sum_norm τ
    (fun i=>projectionLinearAlgebra (labelConjugate U Q i) (labelConjugate_idem U Q hQ i) (labelConjugate_selfadjoint U Q hS i))
    (actual_label_conjugate_free τ F hF U Q hQ hS hMem hTr hU hu hPair)
    (labelConjugate U Q)
    (fun i=>projectionLinearAlgebra_gen _ _ _) (labelConjugate_idem U Q hQ) (labelConjugate_selfadjoint U Q hS)
    ht ht1 (fun i=>(labelConjugate_trace τ U Q i).trans hTr) S hSCard

end R587
