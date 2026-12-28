module
public import R533.ActualMissingEventualEqual

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators
noncomputable section

theorem branch_value_near {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(e:ℝ)(he:e=1∨e= -1)
    (x:Fin m→ℝ):
    |cosineWeight (relationWeight k) x-cos (π/relationLength k)|≤√(branchSq k e x)∧
    |missingShiftSine k x-e*sin (π/relationLength k)|≤√(branchSq k e x):=by
  let w:=relationWeight k
  let Q:=√(branchSq k e x)
  let c:=cos (π/relationLength k)
  let h:=sin (π/relationLength k)
  have hw:=relationWeight_probability k (by omega)
  have hC: ∑i,w i*c=c:=by rw[←Finset.sum_mul,hw.2,one_mul]
  constructor
  · unfold cosineWeight
    change |(∑i,w i*cos (x i))-c|≤Q
    rw[←hC,←Finset.sum_sub_distrib]
    calc
      _≤∑i,|w i*cos (x i)-w i*c|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i,w i*Q:=by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi:k i=0
        · simp[w,relationWeight,hi]
        · rw[←mul_sub,abs_mul,abs_of_nonneg (hw.1 i)]
          have H:=Real.abs_cos_sub_cos_le (x i) (branchCenter k e i)
          rw[(branchCenter_cos_sin k e he i hi).1] at H
          apply mul_le_mul_of_nonneg_left _ (hw.1 i)
          have hd:|x i-branchCenter k e i|=|branchDeviation k e x i|:=by simp[branchDeviation,hi]
          rw[hd] at H
          exact H.trans (branchDeviation_abs_bound k e x i)
      _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]
  · have hH:∑i,w i*(e*h)=e*h:=by rw[←Finset.sum_mul,hw.2,one_mul]
    unfold missingShiftSine
    change |(∑i,w i*sin (x i)*angleSign (k i))-e*h|≤Q
    rw[←hH,←Finset.sum_sub_distrib]
    calc
      _≤∑i,|w i*sin (x i)*angleSign (k i)-w i*(e*h)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i,w i*Q:=by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi:k i=0
        · simp[w,relationWeight,hi]
        · have hsign:angleSign (k i)^2=1:=by rcases angleSign_cases _ hi with H|H <;> rw[H] <;> norm_num
          have heq:w i*sin (x i)*angleSign (k i)-w i*(e*h)=
              w i*(sin (x i)-sin (branchCenter k e i))*angleSign (k i):=by
            rw[(branchCenter_cos_sin k e he i hi).2]
            change _=w i*(sin (x i)-e*angleSign (k i)*h)*angleSign (k i)
            linear_combination w i*e*h*hsign
          rw[heq,abs_mul,abs_mul,abs_of_nonneg (hw.1 i)]
          have H:=Real.abs_sin_sub_sin_le (x i) (branchCenter k e i)
          have hd:|x i-branchCenter k e i|=|branchDeviation k e x i|:=by simp[branchDeviation,hi]
          rw[hd] at H
          have HH:=mul_le_mul_of_nonneg_left (H.trans (branchDeviation_abs_bound k e x i)) (hw.1 i)
          exact (mul_le_of_le_one_right (mul_nonneg (hw.1 i) (abs_nonneg _)) (angleSign_abs_le _)).trans HH
      _=_:=by rw[←Finset.sum_mul,hw.2,one_mul]

theorem missing_branch_root_upper {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(j:Fin m)
    (hj:k j=0)(hsupp:∀i,i≠j→k i≠0){g:ℤ}(hg:0<g)(hb:b j=g)
    (e:ℝ)(he:e=1∨e= -1)(x:Fin m→ℝ)(s:ℝ)
    (h1:phaseCongruent (relationDot k x) π)(h2:phaseCongruent (relationDot b x) s)
    (hSmall:√(branchSq k e x)≤π/relationLength k):
    cos (x j)≤cos (circularDistance (s-e*relationDot b (branchCenter k 1))/(g:ℝ))+
      transverseDistance k b*√(branchSq k e x):=by
  have hk:∃i,k i≠0:=by
    by_contra! h
    have hh:relationLength k=0:=by simp[relationLength,h]
    omega
  let d:=branchDeviation k e x
  have h0:=relationDot_branchDeviation_zero k hl e he x h1 hSmall
  have hB:=branch_transverse_bound k b hk e x h0
  have hCenter:relationDot b (branchCenter k e)=e*relationDot b (branchCenter k 1):=by
    unfold relationDot branchCenter
    rw[Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring
  have hEq:relationDot b x=e*relationDot b (branchCenter k 1)+relationDot b d+(g:ℝ)*x j:=by
    rw[←hCenter]
    unfold relationDot d
    rw[←Finset.sum_erase_add _ _ (Finset.mem_univ j),←Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hs:∑i∈Finset.univ.erase j,(b i:ℝ)*x i=
      (∑i∈Finset.univ.erase j,(b i:ℝ)*branchCenter k e i)+(∑i∈Finset.univ.erase j,(b i:ℝ)*branchDeviation k e x i):=by
      rw[←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp[branchDeviation,hsupp _ (Finset.mem_erase.mp hi).1]
      ring
    rw[hs]
    simp[hj,branchCenter,branchDeviation,angleSign,hb]
  have hcong:phaseCongruent ((g:ℝ)*x j) (s-e*relationDot b (branchCenter k 1)-relationDot b d):=by
    obtain ⟨q,hq⟩:=h2
    refine ⟨q,?_⟩
    rw[hEq] at hq
    linarith
  have hC:=cosine_root_upper hg hcong
  have hLip:=optimalRootCos_lipschitz hg (s-e*relationDot b (branchCenter k 1)-relationDot b d)
    (s-e*relationDot b (branchCenter k 1))
  rw[show s-e*relationDot b (branchCenter k 1)-relationDot b d-(s-e*relationDot b (branchCenter k 1))= -relationDot b d by ring,abs_neg] at hLip
  exact hC.trans (by linarith[(abs_le.mp hLip).2,hB])

end
end R533.Actual
