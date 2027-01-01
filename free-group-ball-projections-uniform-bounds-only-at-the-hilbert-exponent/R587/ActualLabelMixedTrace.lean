module
public import R587.ActualLabelMatrixProduct
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem label_trace_two_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {i j:ℕ}(hij:i≠j){x y:A}(hx:x∈F i)(hy:y∈F j)(hz:τ.complexTrace x=0)(hw:τ.complexTrace y=0):
    τ.complexTrace (x*y)=0:=by
  have H:=hF [(i,x),(j,y)] (by simp)
    ⟨by intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha;rcases ha with rfl|rfl;exact ⟨hx,hz⟩;exact ⟨hy,hw⟩,
      by simpa [List.isChain_cons] using hij⟩
  simpa [freeWordValue] using H

theorem label_trace_two_one_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {i j:ℕ}(hij:i≠j){x y:A}(hx:x∈F i)(hy:y∈F j)(hw:τ.complexTrace y=0):
    τ.complexTrace (x*y)=0:=by
  have he:x=complexTraceCenter τ x+τ.complexTrace x•1:=by unfold complexTraceCenter;abel
  rw [he,add_mul,smul_mul_assoc,one_mul,map_add,map_smul,
    label_trace_two_centered τ F hF hij (complexTraceCenter_mem τ _ hx) hy (complexTraceCenter_zero τ x) hw,hw,smul_zero,zero_add]

theorem label_trace_three_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {i j k:ℕ}(hij:i≠j)(hjk:j≠k){x y z:A}(hx:x∈F i)(hy:y∈F j)(hz:z∈F k)
    (hX:τ.complexTrace x=0)(hY:τ.complexTrace y=0)(hZ:τ.complexTrace z=0):
    τ.complexTrace (x*y*z)=0:=by
  have H:=hF [(i,x),(j,y),(k,z)] (by simp)
    ⟨by intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha;rcases ha with rfl|rfl|rfl;exact ⟨hx,hX⟩;exact ⟨hy,hY⟩;exact ⟨hz,hZ⟩,
      by simp [List.isChain_cons,hij,hjk]⟩
  simpa [freeWordValue,mul_assoc] using H

theorem label_trace_four_centered (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {i j k l:ℕ}(hij:i≠j)(hjk:j≠k)(hkl:k≠l){x y z w:A}(hx:x∈F i)(hy:y∈F j)(hz:z∈F k)(hw:w∈F l)
    (hX:τ.complexTrace x=0)(hY:τ.complexTrace y=0)(hZ:τ.complexTrace z=0)(hW:τ.complexTrace w=0):
    τ.complexTrace (x*y*z*w)=0:=by
  have H:=hF [(i,x),(j,y),(k,z),(l,w)] (by simp)
    ⟨by intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha;rcases ha with rfl|rfl|rfl|rfl;exact ⟨hx,hX⟩;exact ⟨hy,hY⟩;exact ⟨hz,hZ⟩;exact ⟨hw,hW⟩,
      by simp [List.isChain_cons,hij,hjk,hkl]⟩
  simpa [freeWordValue,mul_assoc] using H

theorem label_mixed_trace_zero (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {x y u v:A}(hx:x∈F 0)(hy:y∈F 0)(hu:u∈F 1)(hv:v∈F 2)
    (hU:τ.complexTrace u=0)(hV:τ.complexTrace v=0):
    τ.complexTrace (x*u*y*v)=0:=by
  let X:=complexTraceCenter τ x
  let Y:=complexTraceCenter τ y
  have hX:X∈F 0:=complexTraceCenter_mem τ _ hx
  have hY:Y∈F 0:=complexTraceCenter_mem τ _ hy
  have hx0:τ.complexTrace X=0:=complexTraceCenter_zero τ x
  have hy0:τ.complexTrace Y=0:=complexTraceCenter_zero τ y
  have he:x=X+τ.complexTrace x•1:=by unfold X complexTraceCenter;abel
  have hf:y=Y+τ.complexTrace y•1:=by unfold Y complexTraceCenter;abel
  rw [he,hf]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,map_add,map_smul]
  rw [label_trace_four_centered τ F hF (by decide:0≠1) (by decide:1≠0) (by decide:0≠2) hX hu hY hv hx0 hU hy0 hV,
    label_trace_three_centered τ F hF (by decide:0≠1) (by decide:1≠2) hX hu hv hx0 hU hV,
    label_trace_three_centered τ F hF (by decide:1≠0) (by decide:0≠2) hu hY hv hU hy0 hV,
    label_trace_two_centered τ F hF (by decide:1≠2) hu hv hU hV]
  simp

theorem label_trace_free_entry (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    {k:ℕ}(a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    {x y:A}(hx:x∈F 0)(hy:y∈F 0)(i l j m:Fin k):
    τ.complexTrace (star ((a i:A)*x*(b j:A))*((a l:A)*y*(b m:A)))=
      if i=l∧j=m then τ.complexTrace (star x*y) else 0:=by
  have he:star ((a i:A)*x*(b j:A))*((a l:A)*y*(b m:A))=
      star (b j:A)*(star x*(star (a i:A)*(a l:A))*y*(b m:A)):=by simp only [star_mul];noncomm_ring
  rw [he,τ.tracial]
  have he':star x*(star (a i:A)*(a l:A))*y*(b m:A)*star (b j:A)=
      star x*(star (a i:A)*(a l:A))*y*((b m:A)*star (b j:A)):=by noncomm_ring
  rw [he']
  by_cases h:i=l <;> by_cases h':j=m
  · subst l;subst m
    rw [show star (a i:A)*(a i:A)=1 from (a i).property.1,show (b j:A)*star (b j:A)=1 from (b j).property.2,mul_one,mul_one]
    simp
  · subst l
    rw [show star (a i:A)*(a i:A)=1 from (a i).property.1,mul_one]
    exact (label_trace_two_one_centered τ F hF (by decide:0≠2) ((F 0).mul_mem ((F 0).star_mem' hx) hy)
        ((F 2).mul_mem (hB m) ((F 2).star_mem' (hB j))) (hBB j m h')).trans (by simp [h'])
  · subst m
    rw [show (b j:A)*star (b j:A)=1 from (b j).property.2,mul_one,τ.tracial _ y,←mul_assoc]
    exact (label_trace_two_one_centered τ F hF (by decide:0≠1) ((F 0).mul_mem hy ((F 0).star_mem' hx))
        ((F 1).mul_mem ((F 1).star_mem' (hA i)) (hA l)) (hAA i l h)).trans (by simp [h])
  · exact (label_mixed_trace_zero τ F hF ((F 0).star_mem' hx) hy
      ((F 1).mul_mem ((F 1).star_mem' (hA i)) (hA l))
      ((F 2).mul_mem (hB m) ((F 2).star_mem' (hB j))) (hAA i l h) (hBB j m h')).trans (by simp [h])

end R587
