module
public import R587.ActualLabelMixedTrace
public import R587.ActualFreeMomentInterpolation
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

theorem label_free_reindex (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (f:ℕ→ℕ)(hf:Function.Injective f):FreeFamily τ (F∘f):=by
  intro w hne hw
  let v:=w.map (fun a=>(f a.1,a.2))
  have hV:v≠[]:=by simpa [v] using hne
  have hR:freeReducedWord τ F v:=by
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
      exact hw.1 b hb
    · apply (List.isChain_map _).mpr
      exact hw.2.imp (fun a b hne=>fun he=>hne (hf he))
  have H:=hF v hV hR
  simpa [v,freeWordValue,List.map_map,Function.comp_def] using H

theorem labelMatrix_pair (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (Q:TracialProjection A)(a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    (X Y:CStarMatrix (Fin k) (Fin k) (CornerType Q))
    (hX:∀i j,(X i j:A)∈F 0)(hY:∀i j,(Y i j:A)∈F 0):
    τ.complexTrace (star (labelMatrix a b Q X)*labelMatrix a b Q Y)=
      ∑ i:Fin k,∑j:Fin k,τ.complexTrace (star (X i j:A)*(Y i j:A)):=by
  unfold labelMatrix
  rw [star_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl;intro i hi
  rw [star_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl;intro j hj
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single i]
  · rw [Finset.mul_sum,map_sum,Finset.sum_eq_single j]
    · rw [label_trace_free_entry τ F hF a b hA hB hAA hBB (hX i j) (hY i j)]
      simp
    · intro m hm hmj
      rw [label_trace_free_entry τ F hF a b hA hB hAA hBB (hX i j) (hY i m)]
      simp [Ne.symm hmj]
    · simp
  · intro l hl hli
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    rw [label_trace_free_entry τ F hF a b hA hB hAA hBB (hX i j) (hY l m)]
    simp [Ne.symm hli]
  · simp

theorem labelMatrix_L2_isometry (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hk:0<k)(hT:τ.realTrace Q.val=(k:ℝ)⁻¹)
    (a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q))(hX:∀i j,(X i j:A)∈F 0):
    freeTracialNorm τ.realTrace (labelMatrix a b Q X) 2=
      freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X 2:=by
  have H:=congrArg Complex.re (labelMatrix_pair τ F hF Q a b hA hB hAA hBB X X hX hX)
  change (τ.complexTrace (star (labelMatrix a b Q X)*labelMatrix a b Q X)).re=
    Complex.reCLM (∑ i:Fin k,∑j:Fin k,τ.complexTrace (star (X i j:A)*(X i j:A))) at H
  simp only [map_sum,Complex.reCLM_apply,τ.re_eq] at H
  unfold freeTracialNorm
  norm_num only [div_self (by norm_num: (2:ℝ)≠0),freeMoment_one τ.realTrace (star_mul_self_nonneg _),
    freeMoment_one (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace (star_mul_self_nonneg X)]
  rw [H,←(matrixTracialState (actualCornerTrace τ Q hQ) hk).re_eq]
  change (∑ i:Fin k,∑j:Fin k,τ.realTrace (star (X i j:A)*(X i j:A)))^(1/2:ℝ)=
    (matrixComplexTrace (actualCornerTrace τ Q hQ) k (star X*X)).re^(1/2:ℝ)
  rw [matrixComplexTrace_square_re,Finset.sum_comm]
  have hE:∀i j:Fin k,(actualCornerTrace τ Q hQ).realTrace (star (X i j)*X i j)=
      (τ.realTrace Q.val)⁻¹*τ.realTrace (star (X i j:A)*(X i j:A)):=by
    intro i j
    rw [←(actualCornerTrace τ Q hQ).re_eq]
    change (actualCornerComplexTraceCLM τ Q (star (X i j)*X i j)).re=_
    rw [actualCornerComplexTraceCLM_apply,Complex.smul_re,τ.re_eq,smul_eq_mul]
    rfl
  simp_rw [hE,hT,←Finset.mul_sum,inv_inv]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hk.ne'),one_mul]

/-- Actual normalized L² isometry and uniform p-norm bound for the two-sided labels.
The base and row/column algebras are genuinely freely independent; the row and
column canonical distinct labels are orthogonal centered Haar unitaries, which
is precisely the weaker condition used by the proof. -/
theorem actual_label_map_lemma7_1 (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(hF:FreeFamily τ F)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hk:0<k)(hT:τ.realTrace Q.val=(k:ℝ)⁻¹)
    (hMem:Q.val∈F 0)(a b:Fin k→unitary A)(hA:∀i,(a i:A)∈F 1)(hB:∀j,(b j:A)∈F 2)
    (ha:∀i,τ.complexTrace (a i:A)=0)(hb:∀j,τ.complexTrace (b j:A)=0)
    (hAA:∀i l,i≠l→τ.complexTrace (star (a i:A)*(a l:A))=0)
    (hBB:∀j m,j≠m→τ.complexTrace ((b m:A)*star (b j:A))=0)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q))(hX:∀i j,(X i j:A)∈F 0):
    freeTracialNorm τ.realTrace (labelMatrix a b Q X) 2=
      freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X 2 ∧
    (∀p:ℝ,1≤p→freeTracialNorm τ.realTrace (labelMatrix a b Q X) p≤
      4*freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X p) ∧
    ‖labelMatrix a b Q X‖≤4*‖X‖:=by
  let o:Fin k:=⟨0,hk⟩
  let t:ℝ:=(k:ℝ)⁻¹
  have ht:0≤t:=by positivity
  have ht1:t≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hTr:τ.complexTrace Q.val=t:=by rw [τ.selfadjoint_eq Q.selfadjoint,hT]
  have hkt:((Finset.univ:Finset (Fin k)).card:ℝ)*t=1:=by
    rw [Finset.card_univ,Fintype.card_fin]
    exact mul_inv_cancel₀ (by exact_mod_cast hk.ne')
  have hRa:=actual_label_conjugate_sum_norm τ F hF a Q.val Q.idem Q.selfadjoint ht ht1 hMem hTr hA ha hAA Finset.univ hkt
  let G:=F∘(fun i:ℕ=>2*i)
  have hG:FreeFamily τ G:=label_free_reindex τ F hF _ (by intro i j h;change 2*i=2*j at h;omega)
  have hBa:∀j:Fin k,((star (b j):unitary A):A)∈G 1:=fun j=>(F 2).star_mem' (hB j)
  have hCb:∀j:Fin k,τ.complexTrace ((star (b j):unitary A):A)=0:=by intro j;rw [Unitary.coe_star,τ.star_eq,hb,star_zero]
  have hCB:∀j m:Fin k,j≠m→τ.complexTrace (star (((star (b j):unitary A):A))*((star (b m):unitary A):A))=0:=by
    intro j m hjm
    simp only [Unitary.coe_star,star_star]
    exact hBB m j hjm.symm
  have hCa:=actual_label_conjugate_sum_norm τ G hG (fun j=>star (b j)) Q.val Q.idem Q.selfadjoint ht ht1 hMem hTr hBa hCb hCB Finset.univ hkt
  have hR:=labelRow_norm a Q o hRa
  have hC:=labelColumn_norm b Q o hCa
  exact ⟨labelMatrix_L2_isometry τ F hF Q hQ hk hT a b hA hB hAA hBB X hX,
    fun p hp=>labelMatrix_pnorm τ Q hQ hk hT a b o X hp hR hC,labelMatrix_norm a b Q o X hR hC⟩

end R587
