module
public import R604.ActualAffineInverseRange

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_cut_neighborhood_formula {n:ℕ}(A:SAExpr (n+1))(y:Ambient n)(T:Finset ℝ)
    (hT:cadUniformBooleanCut A y⊆T)(h0:0∈T){z:ℝ}(hz:A.holds (concatAmbient y (scalarPoint z))):
    ∃q∈T,z=q∨(0 < |z-q|∧(∀u∈Ioo (z-|z-q|) (z+|z-q|),A.holds (concatAmbient y (scalarPoint u)))∧
      ∀u∈Ioo (z-|z-q|) (z+|z-q|),u∉T):=by
  obtain ⟨q,hq,hmin⟩:=Finset.exists_min_image T (fun q=>|z-q|) ⟨0,h0⟩
  refine ⟨q,hq,?_⟩
  by_cases h:z=q
  · exact Or.inl h
  · right
    have hd:0 < |z-q|:=abs_pos.mpr (sub_ne_zero.mpr h)
    have hNo:∀u∈Ioo (z-|z-q|) (z+|z-q|),u∉T:=by
      intro u hu hU
      have hL:=hmin u hU
      have hR:|z-u| < |z-q|:=abs_lt.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
      exact hR.not_ge hL
    refine ⟨hd,?_,hNo⟩
    intro u hu
    have hzI:z∈Ioo (z-|z-q|) (z+|z-q|):=⟨by linarith,by linarith⟩
    exact (cadUniformBooleanCut_constancy A y ordConnected_Ioo (fun t ht h=>hNo t ht (hT h)) hzI hu).mp hz

/-- Exact numerical inverse-translation receiver, with a common finite
semialgebraic cut of the inverse domain and the two shifted inverse
logarithmic preparations. It keeps the ORIGINAL distance l,r. -/
theorem actual_uniform_monotone_translation_receiver {n D K:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V)(l r a c:ℝ)(hac:a<c)(hDom:Ioo a c⊆S y)(hSub:Ioo a c⊆Ioo l r)
    (hg:∀t∈Ioo a c,HasDerivAt (g y) (deriv (g y) t) t)(hd:∀t∈Ioo a c,deriv (g y) t≠0)
    (hMono:StrictMonoOn (g y) (Ioo a c)∨StrictAntiOn (g y) (Ioo a c))
    (TL TR:Finset ℝ)
    (hL:∀u v:ℝ,u<v→Ioo u v⊆cadUniqueInverseDomain V S g (cadTuplePoint y ![a,c,-l])→
      (∀z∈Ioo u v,z∉TL)→ScalarLogderPrepared (cadAffineInverseFunction V S g 1 (cadTuplePoint y ![a,c,-l])) (Ioo u v) (markerDistance u v) K)
    (hR:∀u v:ℝ,u<v→Ioo u v⊆cadUniqueInverseDomain V S g (cadTuplePoint y ![a,c,r])→
      (∀z∈Ioo u v,z∉TR)→ScalarLogderPrepared (cadAffineInverseFunction V S g (-1) (cadTuplePoint y ![a,c,r])) (Ioo u v) (markerDistance u v) K):
    ∀t∈Ioo a c,∃q∈insert 0 (TL∪TR∪cadUniformBooleanCut (cadAffineInverseRangeFormula A hS hD 1) (cadTuplePoint y ![a,c,-l])),
      |g y t-q| ≤scalarLogderConstant K*markerDistance l r t * |deriv (g y) t|:=by
  let P:=cadTuplePoint y ![a,c,-l]
  let PR:=cadTuplePoint y ![a,c,r]
  let B:=cadAffineInverseRangeFormula A hS hD 1
  let T:=insert 0 (TL∪TR∪cadUniformBooleanCut B P)
  have hInj:=hMono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hDP:cadUniqueInverseDomain V S g P=(g y) '' Ioo a c:=cadUniqueInverseDomain_interval V S g y hy a c (-l) hDom hInj
  have hDR:cadUniqueInverseDomain V S g PR=(g y) '' Ioo a c:=cadUniqueInverseDomain_interval V S g y hy a c r hDom hInj
  have hRange:∀z:ℝ,B.holds (concatAmbient P (scalarPoint z))↔z∈(g y) '' Ioo a c:=fun z=>
    (cadAffineInverseRangeFormula_exact A hS hD ha 1 (by norm_num) y a c (-l) z).trans (by rw [hDP])
  intro t ht
  let z:=g y t
  have hz:z∈(g y) '' Ioo a c:=mem_image_of_mem _ ht
  have hzB: B.holds (concatAmbient P (scalarPoint z)):=(hRange z).mpr hz
  have hT:cadUniformBooleanCut B P⊆T:=fun u hu=>Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)
  obtain ⟨q,hq,hqCase⟩:=actual_cut_neighborhood_formula B P T hT (Finset.mem_insert_self _ _) hzB
  refine ⟨q,hq,?_⟩
  rcases hqCase with hEq|⟨hDist,hI,hNo⟩
  · change |z-q| ≤_
    rw [hEq,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by unfold scalarLogderConstant;positivity) (markerDistance_pos (hSub ht)).le) (abs_nonneg _)
  · let d:=|z-q|
    let U:=Ioo (z-d) (z+d)
    have hAC:z-d<z+d:=by dsimp [d];linarith
    have hzU:z∈U:=⟨by dsimp [U,d];linarith,by dsimp [U,d];linarith⟩
    have hMid:markerDistance (z-d) (z+d) z=d:=by unfold markerDistance;rw [show z-(z-d)=d by ring,show z+d-z=d by ring,min_self]
    have hSubU:U⊆(g y) '' Ioo a c:=fun u hu=>(hRange u).mp (hI u hu)
    have hTL:∀u∈U,u∉TL:=fun u hu h=>hNo u hu (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hTR:∀u∈U,u∉TR:=fun u hu h=>hNo u hu (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have HL:=hL _ _ hAC (by rw [hDP];exact hSubU) hTL
    have HR:=hR _ _ hAC (by rw [hDR];exact hSubU) hTR
    have hInv:=scalarIntervalInverse_left hInj ht
    have hValL:cadAffineInverseFunction V S g 1 P z=t-l:=by
      unfold cadAffineInverseFunction P
      rw [cadUniqueInverse_interval_eq V S g y hy a c (-l) hDom hInj z hz,hInv,cadInverseParam_exact]
      change 1*t+(-l)=t-l
      ring
    have hValR:cadAffineInverseFunction V S g (-1) PR z=r-t:=by
      unfold cadAffineInverseFunction PR
      rw [cadUniqueInverse_interval_eq V S g y hy a c r hDom hInj z hz,hInv,cadInverseParam_exact]
      change (-1)*t+r=r-t
      ring
    have hDL:=actual_affine_inverse_interval_derivative V S g y hy a c (-l) 1 hDom hg hd hMono z hz
    have hDR' :=actual_affine_inverse_interval_derivative V S g y hy a c r (-1) hDom hg hd hMono z hz
    have hL':|(deriv (g y) t)⁻¹/(t-l)| ≤scalarLogderConstant K/d:=by
      rcases HL.2 with h|h
      · have H:=h z hzU
        rw [hValL] at H
        exact False.elim ((sub_pos.mpr (hSub ht).1).ne' H)
      · have H:=h.2 z hzU
        rw [hValL,hMid,hDL.deriv,hInv,one_mul] at H
        exact H
    have hR':|(deriv (g y) t)⁻¹/(r-t)| ≤scalarLogderConstant K/d:=by
      rcases HR.2 with h|h
      · have H:=h z hzU
        rw [hValR] at H
        exact False.elim ((sub_pos.mpr (hSub ht).2).ne' H)
      · have H:=h.2 z hzU
        rw [hValR,hMid,hDR'.deriv,hInv,neg_one_mul,neg_div,abs_neg] at H
        exact H
    have hDg:0 < |deriv (g y) t|:=abs_pos.mpr (hd t ht)
    have hScale:∀v:ℝ,0<v→|(deriv (g y) t)⁻¹/v| ≤scalarLogderConstant K/d→d≤scalarLogderConstant K*v * |deriv (g y) t|:=by
      intro v hv h
      rw [abs_div,abs_inv,abs_of_pos hv,inv_eq_one_div,div_div] at h
      have H:1*d≤scalarLogderConstant K*(|deriv (g y) t| * v):=(div_le_div_iff₀ (mul_pos hDg hv) hDist).mp h
      simpa [mul_comm,mul_left_comm,mul_assoc] using H
    have H_L:=hScale (t-l) (sub_pos.mpr (hSub ht).1) hL'
    have H_R:=hScale (r-t) (sub_pos.mpr (hSub ht).2) hR'
    change d≤scalarLogderConstant K*markerDistance l r t * |deriv (g y) t|
    unfold markerDistance
    rcases le_total (t-l) (r-t) with h|h
    · simpa [min_eq_left h] using H_L
    · simpa [min_eq_right h] using H_R

end
end R604
