module
public import R604.ActualCutNeighborhood

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def algebraicLogCutBudget (M:ℕ):ℕ:=
  (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(8*(3*M+1)^2+(M+1)*M+2*(M+1)^2)

/-- True finite translation lemma on a strictly monotone
subinterval, retaining the original l,r in the distance to the
boundary. The inverse cuts are actual algebraic cuts and work even
if the range blows up at either endpoint. -/
theorem actual_inverse_monotone_translation {p:MvPolynomial (Fin 2) ℝ}{M:ℕ}
    (hp:p≠0)(hD:p.totalDegree≤M){g dg:ℝ→ℝ}{l r a c:ℝ}
    (hac:a<c)(hSub:Ioo a c⊆Ioo l r)
    (hg:∀t∈Ioo a c,HasDerivAt g (dg t) t)(hdg:∀t∈Ioo a c,dg t≠0)
    (hRoot:∀t∈Ioo a c,saEval p (scalarGraphPoint t (g t))=0)
    (hMono:StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c)):
    ∃Q:Finset ℝ,Q.card≤2*algebraicLogCutBudget M+3∧∀t∈Ioo a c,∃q∈Q,
      |g t-q|≤20*((M:ℝ)+1)^4*markerDistance l r t*|dg t|:=by
  let pL:=inverseAffinePolynomial p 1 l
  let pR:=inverseAffinePolynomial p (-1) r
  have hpL:pL≠0:=inverseAffinePolynomial_ne_zero hp (by norm_num)
  have hpR:pR≠0:=inverseAffinePolynomial_ne_zero hp (by norm_num)
  obtain ⟨TL,hTL,HL⟩:=actual_algebraic_logder hpL (inverseAffinePolynomial_degree hD 1 l)
  obtain ⟨TR,hTR,HR⟩:=actual_algebraic_logder hpR (inverseAffinePolynomial_degree hD (-1) r)
  let T:=TL∪TR
  let S:=g '' Ioo a c
  let Q:=extendedCut T S
  have hT:T.card≤2*algebraicLogCutBudget M:=by
    unfold T algebraicLogCutBudget
    exact (Finset.card_union_le _ _).trans (by omega)
  have hC:ContinuousOn g (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  obtain ⟨_,hConn,_⟩:=actual_scalar_inverse_geometry hC hMono
  let inv:=scalarIntervalInverse g a c
  have hInvL:∀z∈S,0 < inv z-l:=fun z hz=>sub_pos.mpr (hSub (scalarIntervalInverse_spec hz).1).1
  have hInvR:∀z∈S,0 < r-inv z:=fun z hz=>sub_pos.mpr (hSub (scalarIntervalInverse_spec hz).1).2
  have hInvD:∀z∈S,HasDerivAt inv (dg (inv z))⁻¹ z:=actual_scalar_inverse_derivative hg hdg hMono
  have hGraphL:∀z∈S,bivariateEval pL z (inv z-l)=0:=by
    intro z hz
    have hs:=scalarIntervalInverse_spec hz
    have h:=hRoot _ hs.1
    change saEval p (scalarGraphPoint (inv z) (g (inv z)))=0 at h
    rw [hs.2] at h
    change bivariateEval (inverseAffinePolynomial p 1 l) z (inv z-l)=0
    rw [inverseAffinePolynomial_eval]
    simpa using h
  have hGraphR:∀z∈S,bivariateEval pR z (r-inv z)=0:=by
    intro z hz
    have hs:=scalarIntervalInverse_spec hz
    have h:=hRoot _ hs.1
    change saEval p (scalarGraphPoint (inv z) (g (inv z)))=0 at h
    rw [hs.2] at h
    change bivariateEval (inverseAffinePolynomial p (-1) r) z (r-inv z)=0
    rw [inverseAffinePolynomial_eval]
    have he:(-1:ℝ)*(r-inv z)+r=inv z:=by ring
    rw [he]
    exact h
  refine ⟨Q,(extendedCut_card T S).trans (Nat.add_le_add_right hT _),?_⟩
  intro t ht
  let z:=g t
  have hz:z∈S:=mem_image_of_mem _ ht
  have hInj:InjOn g (Ioo a c):=hMono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hInvEq:inv z=t:=scalarIntervalInverse_left hInj ht
  obtain ⟨q,hq,hqCase⟩:=actual_cut_neighborhood T S hConn.ordConnected hz
  refine ⟨q,hq,?_⟩
  rcases hqCase with hEq|⟨hd,hInt,hNo⟩
  · change |z-q|≤_
    rw [hEq,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (markerDistance_pos (hSub ht)).le) (abs_nonneg _)
  · let d:=|z-q|
    let A:=z-d
    let C:=z+d
    have hAC:A<C:=by dsimp [A,C];linarith [hd]
    have hzI:z∈Ioo A C:=⟨by dsimp [A];linarith [hd],by dsimp [C];linarith [hd]⟩
    have hMid:markerDistance A C z=d:=by unfold markerDistance A C;rw [show z-(z-d)=d by ring,show z+d-z=d by ring,min_self]
    have hL:=HL A C hAC (fun u hu h=>hNo u hu (Finset.mem_union_left _ h)) (fun u=>inv u-l) (fun u=>(dg (inv u))⁻¹)
      (fun u hu=>(hInvD u (hInt hu)).sub_const l) (fun u hu=>hGraphL u (hInt hu))
    have hR:=HR A C hAC (fun u hu h=>hNo u hu (Finset.mem_union_right _ h)) (fun u=>r-inv u) (fun u=> -(dg (inv u))⁻¹)
      (fun u hu=>HasDerivAt.const_sub r (hInvD u (hInt hu))) (fun u hu=>hGraphR u (hInt hu))
    have hL' : |(dg t)⁻¹/(t-l)|≤20*((M:ℝ)+1)^4/d:=by
      rcases hL with h|h
      · exact False.elim ((hInvL z hz).ne' (h z hzI))
      · simpa only [hInvEq,hMid] using h.2 z hzI
    have hR' : |(dg t)⁻¹/(r-t)|≤20*((M:ℝ)+1)^4/d:=by
      rcases hR with h|h
      · exact False.elim ((hInvR z hz).ne' (h z hzI))
      · simpa only [hInvEq,hMid,neg_div,abs_neg] using h.2 z hzI
    let K:ℝ:=20*((M:ℝ)+1)^4
    have hDg:0 < |dg t|:=abs_pos.mpr (hdg t ht)
    have hScale:∀v:ℝ,0 < v →|(dg t)⁻¹/v|≤K/d→d≤K*v*|dg t|:=by
      intro v hv h
      rw [abs_div,abs_inv,abs_of_pos hv,inv_eq_one_div,div_div] at h
      have h1:0 < |dg t| * v:=mul_pos hDg hv
      have H:1*d≤K*(|dg t| * v):=(div_le_div_iff₀ h1 hd).mp h
      simpa [mul_comm,mul_left_comm,mul_assoc] using H

    have H_L:=hScale (t-l) (sub_pos.mpr (hSub ht).1) hL'
    have H_R:=hScale (r-t) (sub_pos.mpr (hSub ht).2) hR'
    change d≤K*markerDistance l r t*|dg t|
    unfold markerDistance
    rcases le_total (t-l) (r-t) with h|h
    · simpa [min_eq_left h] using H_L
    · simpa [min_eq_right h] using H_R

end
end R604
