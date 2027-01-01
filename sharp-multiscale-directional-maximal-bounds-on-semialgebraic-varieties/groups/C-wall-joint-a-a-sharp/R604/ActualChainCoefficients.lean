module
public import R604.ActualChainExtension

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

def chainWeightZero {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ):ℝ→ℝ:=(Ioo a c).indicator (D.w j)

theorem chainWeightZero_nonneg {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (hj:j<D.b) (t:ℝ):
    0≤chainWeightZero D j t:=by
  unfold chainWeightZero
  by_cases ht:t∈Ioo a c
  · rw [indicator_of_mem ht];exact (D.weight_pos j hj t ht).le
  · rw [indicator_of_notMem ht]

theorem chainWeightZero_integrable {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c) (j:ℕ) (hj:j<D.b):
    Integrable (chainWeightZero D j) volume:=
  (integrable_indicator_iff measurableSet_Ioo).mpr (D.weight_integrable hac j hj)

theorem chainWeightZero_mass {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c) (j:ℕ) (hj:j<D.b):
    (∫t,chainWeightZero D j t ∂volume)≤2:=by
  unfold chainWeightZero
  rw [integral_indicator measurableSet_Ioo]
  have H:=D.weight_lintegral hac j hj
  rw [←ofReal_integral_eq_lintegral_ofReal (D.weight_integrable hac j hj) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (D.weight_pos j hj t ht).le)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num:0≤(2:ℝ))).mp (by simpa using H)

theorem chainVectorIntegrand_eq {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c) (j:ℕ) (hj:j<D.b) (t:ℝ):
    chainVectorIntegrand D j t=chainWeightZero D j t • chainExtended D (j+1) t:=by
  unfold chainVectorIntegrand chainWeightZero
  by_cases ht:t∈Ioo a c
  · rw [indicator_of_mem ht,indicator_of_mem ht,chainExtended_agrees D hac (j+1) (by omega) ht]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_smul]

/-- Oriented nested integration coefficients. These depend only on
the actual endpoint choice and the weights, never on frequency. -/
def chainCoefficient {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (e:ℕ→ℝ):ℕ→ℕ→ℝ→ℝ
  | 0,_,_=>1
  | d+1,j,t=>∫u in e j..t,chainWeightZero D j u*chainCoefficient D e d (j+1) u

theorem chainCoefficient_continuous_bound {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    (e:ℕ→ℝ) (d j:ℕ) (hd:d+j≤D.b):
    Continuous (chainCoefficient D e d j) ∧ ∀t,|chainCoefficient D e d j t|≤(2:ℝ)^d:=by
  induction d generalizing j with
  | zero=>simpa only [chainCoefficient, Nat.zero_add, pow_zero, abs_one, le_refl, implies_true, and_true] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | succ d ih=>
    have hJ:j<D.b:=by omega
    obtain ⟨hCont,hBound⟩:=ih (j+1) (by omega)
    let W:=chainWeightZero D j
    let F:=fun t=>W t*chainCoefficient D e d (j+1) t
    have hW:=chainWeightZero_integrable D hac j hJ
    have hBig:Integrable (fun t=>(2:ℝ)^d*W t) volume:=hW.const_mul _
    have hDom:∀t,‖F t‖≤(2:ℝ)^d*W t:=by
      intro t
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (chainWeightZero_nonneg D j hJ t),mul_comm (W t)]
      exact mul_le_mul_of_nonneg_right (hBound t) (chainWeightZero_nonneg D j hJ t)
    have hI:Integrable F volume:=hBig.mono' (hW.aestronglyMeasurable.mul hCont.measurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall hDom)
    constructor
    · exact intervalIntegral.continuous_primitive (fun u v=>hI.intervalIntegrable) _
    · intro t
      change |∫u in e j..t,F u|≤_
      rw [←Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      have H:(∫u in uIoc (e j) t,‖F u‖)≤∫u in uIoc (e j) t,(2:ℝ)^d*W u:=setIntegral_mono_on hI.norm.integrableOn hBig.integrableOn measurableSet_uIoc (fun t _=>hDom t)
      apply H.trans
      have H':(∫u in uIoc (e j) t,(2:ℝ)^d*W u)≤∫u,(2:ℝ)^d*W u:=
        setIntegral_le_integral hBig (Filter.Eventually.of_forall (fun u=>mul_nonneg (by positivity) (chainWeightZero_nonneg D j hJ u)))
      apply H'.trans
      rw [integral_const_mul]

      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (chainWeightZero_mass D hac j hJ) (by positivity)

theorem chainCoefficient_product_integrable {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    (e:ℕ→ℝ) (d j:ℕ) (hd:d+1+j≤D.b):
    Integrable (fun t=>chainWeightZero D j t*chainCoefficient D e d (j+1) t) volume:=by
  have hW:=chainWeightZero_integrable D hac j (by omega)
  obtain ⟨hCont,hBound⟩:=chainCoefficient_continuous_bound D hac e d (j+1) (by omega)
  apply (hW.const_mul ((2:ℝ)^d)).mono' (hW.aestronglyMeasurable.mul hCont.measurable.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖chainWeightZero D j t * chainCoefficient D e d (j+1) t‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (chainWeightZero_nonneg D j (by omega) t),mul_comm (chainWeightZero D j t)]
  exact mul_le_mul_of_nonneg_right (hBound t) (chainWeightZero_nonneg D j (by omega) t)

/-- Exact vector expansion by oriented repeated integrals on the
actual chain. The number of vector terms is the derivative level
count; no ambient projection is substituted for endpoint vectors. -/
theorem chainEndpoint_expansion {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    (e:ℕ→ℝ) (d j:ℕ) (hd:d+j=D.b) (t:ℝ):
    chainExtended D j t=∑k∈Finset.range (d+1),chainCoefficient D e k j t • chainExtended D (j+k) (e (j+k)):=by
  induction d generalizing j t with
  | zero=>
    have hj:j=D.b:=by simpa using hd
    subst j
    simp [chainCoefficient,chainExtended]
  | succ d ih=>
    have hj:j<D.b:=by omega
    rw [chainExtended_endpoint_identity D hac j hj (e j) t]
    have hEq:∀u:ℝ,chainVectorIntegrand D j u=
      ∑k∈Finset.range (d+1),(chainWeightZero D j u*chainCoefficient D e k (j+1) u) • chainExtended D (j+1+k) (e (j+1+k)):=by
      intro u
      rw [chainVectorIntegrand_eq D hac j hj u,ih (j+1) (by omega) u,Finset.smul_sum]
      simp_rw [smul_smul]
    simp_rw [hEq]
    rw [intervalIntegral.integral_finsetSum (fun k hk=>
      ((chainCoefficient_product_integrable D hac e k j (by have H:=Finset.mem_range.mp hk;omega)).smul_const _).intervalIntegrable)]
    simp_rw [intervalIntegral.integral_smul_const]
    calc
      _ = (∑ k ∈ Finset.range (d+1), chainCoefficient D e (k+1) j t • chainExtended D (j+(k+1)) (e (j+(k+1)))) + chainExtended D j (e j) := by
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [show j+(k+1)=j+1+k by omega]
        rfl
      _ = _ := by
        symm
        rw [Finset.sum_range_succ']
        simp only [chainCoefficient, Nat.add_zero, one_smul]

end
end R604
