module
public import R604.ActualChainWeight

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

theorem FiberChainData.continuousOn_X {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (hj:j≤D.b):
    ContinuousOn (D.X j) (Ioo a c):=by
  by_cases h:j<D.b
  · exact fun t ht=>(D.deriv_eq j h t ht).continuousAt.continuousWithinAt
  · have hE:j=D.b:=le_antisymm hj (not_lt.mp h)
    subst j
    obtain ⟨V,hV⟩:=D.last_constant
    exact continuousOn_const.congr hV

def chainVectorIntegrand {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ):ℝ→Ambient n:=
  (Ioo a c).indicator (fun t=>D.w j t • D.X (j+1) t)

theorem chainVectorIntegrand_integrable {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j<D.b):Integrable (chainVectorIntegrand D j) volume:=by
  unfold chainVectorIntegrand
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  have hMeas:ContinuousOn (fun t=>D.w j t • D.X (j+1) t) (Ioo a c):=
    (D.weight_cont j hj).smul (D.continuousOn_X (j+1) (by omega))
  have hBig:IntegrableOn (fun t=>Real.sqrt n*D.w j t) (Ioo a c):=(D.weight_integrable hac j hj).const_mul _
  apply hBig.mono' (hMeas.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (D.weight_pos j hj t ht)]
  exact (mul_le_mul_of_nonneg_left (D.norm_le (j+1) (by omega) t ht) (D.weight_pos j hj t ht).le).trans_eq (by ring)

def chainExtended {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (t:ℝ):Ambient n:=
  if j<D.b then D.X j ((a+c)/2)+(∫u in ((a+c)/2)..t,chainVectorIntegrand D j u)
  else D.X j ((a+c)/2)

theorem chainExtended_continuous {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ):Continuous (chainExtended D j):=by
  by_cases hj:j<D.b
  · have H:chainExtended D j=fun t=>D.X j ((a+c)/2)+(∫u in ((a+c)/2)..t,chainVectorIntegrand D j u):=
      funext fun _=>by simp [chainExtended,hj]
    rw [H]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun u v=>(chainVectorIntegrand_integrable D hac j hj).intervalIntegrable) _)
  · have H:chainExtended D j=fun _=>D.X j ((a+c)/2):=funext fun _=>by simp [chainExtended,hj]
    rw [H]
    exact continuous_const

theorem chainExtended_agrees {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j≤D.b) {t:ℝ} (ht:t∈Ioo a c):
    chainExtended D j t=D.X j t:=by
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by unfold t₀;linarith,by unfold t₀;linarith⟩
  by_cases h:j<D.b
  · have hSub:uIcc t₀ t⊆Ioo a c:=by
      intro u hu
      rw [uIcc] at hu
      exact ⟨(lt_min ht₀.1 ht.1).trans_le hu.1,hu.2.trans_lt (max_lt ht₀.2 ht.2)⟩
    have hD:∀u∈uIcc t₀ t,HasDerivAt (D.X j) (chainVectorIntegrand D j u) u:=by
      intro u hu
      rw [chainVectorIntegrand,indicator_of_mem (hSub hu)]
      exact D.deriv_eq j h u (hSub hu)
    have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD ((chainVectorIntegrand_integrable D hac j h).intervalIntegrable)
    rw [chainExtended,if_pos h,show (a+c)/2=t₀ from rfl,H]
    abel
  · have he:j=D.b:=le_antisymm hj (not_lt.mp h)
    subst j
    obtain ⟨V,hV⟩:=D.last_constant
    rw [chainExtended,if_neg h]
    exact (hV t₀ ht₀).trans (hV t ht).symm

theorem chainExtended_pivot {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j≤D.b) {t:ℝ} (ht:t∈Icc a c):
    chainExtended D j t (D.pivot j)=D.sign j:=by
  let S:Set ℝ:={t|chainExtended D j t (D.pivot j)=D.sign j}
  have hS:IsClosed S:=isClosed_eq (by have h:=chainExtended_continuous D hac j;fun_prop) continuous_const
  have hSub:Ioo a c⊆S:=by
    intro u hu
    rw [show u∈S ↔ chainExtended D j u (D.pivot j)=D.sign j from Iff.rfl,chainExtended_agrees D hac j hj hu]
    exact D.pivot_value j hj u hu
  have H:=closure_minimal hSub hS
  rw [closure_Ioo hac.ne] at H
  exact H ht

theorem chainExtended_later_zero {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j k:ℕ) (hjk:j<k) (hk:k≤D.b) {t:ℝ} (ht:t∈Icc a c):
    chainExtended D k t (D.pivot j)=0:=by
  let S:Set ℝ:={t|chainExtended D k t (D.pivot j)=0}
  have hS:IsClosed S:=isClosed_eq (by have h:=chainExtended_continuous D hac k;fun_prop) continuous_const
  have hSub:Ioo a c⊆S:=by
    intro u hu
    rw [show u∈S ↔ chainExtended D k u (D.pivot j)=0 from Iff.rfl,chainExtended_agrees D hac k hk hu]
    exact D.later_zero j k hjk hk u hu
  have H:=closure_minimal hSub hS
  rw [closure_Ioo hac.ne] at H
  exact H ht

theorem chainExtended_norm {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j≤D.b) {t:ℝ} (ht:t∈Icc a c):
    ‖chainExtended D j t‖≤Real.sqrt n :=by
  let S:Set ℝ:={t|‖chainExtended D j t‖≤Real.sqrt n}
  have hS:IsClosed S:=isClosed_le (chainExtended_continuous D hac j).norm continuous_const
  have hSub:Ioo a c⊆S:=by
    intro u hu
    rw [show u∈S ↔ ‖chainExtended D j u‖≤Real.sqrt n from Iff.rfl,chainExtended_agrees D hac j hj hu]
    exact D.norm_le j hj u hu
  have H:=closure_minimal hSub hS
  rw [closure_Ioo hac.ne] at H
  exact H ht

theorem chainExtended_derivative {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    (j:ℕ) (hj:j<D.b) {t:ℝ} (ht:t∈Ioo a c):
    HasDerivAt (chainExtended D j) (D.w j t • chainExtended D (j+1) t) t:=by
  rw [chainExtended_agrees D hac (j+1) (by omega) ht]
  apply (D.deriv_eq j hj t ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact chainExtended_agrees D hac j hj.le hu

theorem chainExtended_last {n:ℕ} {a c:ℝ} (D:FiberChainData n a c):
    ∃V:Ambient n,∀t,chainExtended D D.b t=V:=by
  refine ⟨D.X D.b ((a+c)/2),fun t=>?_⟩
  simp [chainExtended]

theorem chainExtended_endpoint_identity {n:ℕ} {a c:ℝ} (D:FiberChainData n a c)
    (hac:a<c) (j:ℕ) (hj:j<D.b) (e t:ℝ):
    chainExtended D j t=chainExtended D j e+∫u in e..t,chainVectorIntegrand D j u:=by
  simp only [chainExtended,if_pos hj,add_assoc]
  congr 1
  exact (intervalIntegral.integral_add_adjacent_intervals
    (chainVectorIntegrand_integrable D hac j hj).intervalIntegrable
    (chainVectorIntegrand_integrable D hac j hj).intervalIntegrable).symm

end
end R604
