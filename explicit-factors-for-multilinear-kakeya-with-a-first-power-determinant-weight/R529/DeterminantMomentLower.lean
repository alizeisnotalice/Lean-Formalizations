module
public import R529.ProjectedDeterminant

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n:ℕ}

def firstRowCofactor {k:ℕ}(u:Fin k→Space n)(v:Fin (k+1)→Space n)(j:Fin (k+1)):ℝ:=
  (-1:ℝ)^(j:ℕ)*(frameEntries u (fun i=>v (j.succAbove i))).det

def cofactorVector {k:ℕ}(u:Fin k→Space n)(v:Fin (k+1)→Space n):Space n:=
  ∑j:Fin (k+1),firstRowCofactor u v j•v j

lemma determinant_first_row {k:ℕ}(z:Space n)(u:Fin k→Space n)(v:Fin (k+1)→Space n):
    (frameEntries (Fin.cons z u) v).det=inner ℝ z (cofactorVector u v):=by
  rw [Matrix.det_succ_row_zero,cofactorVector,inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he:(frameEntries (Fin.cons z u) v).submatrix Fin.succ j.succAbove=frameEntries u (fun i=>v (j.succAbove i)):=by
    ext i l
    simp [frameEntries]
  rw [he,real_inner_smul_right,firstRowCofactor]
  change _ * inner ℝ z (v j)*_=_
  ring

lemma cofactorVector_norm_lower {k:ℕ}(u:Fin k→Space n)(v:Fin (k+1)→Space n)(hv:Orthonormal ℝ v):
    |(frameEntries u (fun i=>v i.succ)).det|≤‖cofactorVector u v‖:=by
  have he:inner ℝ (cofactorVector u v) (v 0)=(frameEntries u (fun i=>v i.succ)).det:=by
    rw [cofactorVector,sum_inner]
    simp_rw [real_inner_smul_left,orthonormal_iff_ite.mp hv,firstRowCofactor]
    rw [Finset.sum_eq_single 0]
    · simp [Fin.zero_succAbove]
    · intro j hj hn;rw [if_neg hn,mul_zero]
    · simp
  rw [←he]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hv.norm_eq_one, mul_one])

lemma determinant_rows_measurable {α:Type*}[MeasurableSpace α]{k:ℕ}(Z:α→Space n)(hZ:Measurable Z)
    (e:Fin k→Space n):
    Measurable (fun w:Fin k→α=>ENNReal.ofReal |(frameEntries (fun i=>Z (w i)) e).det|):=by
  have hM:Measurable (fun w:Fin k→α=>frameEntries (fun i=>Z (w i)) e):=by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact Measurable.inner ((hZ.comp (measurable_pi_apply i))) measurable_const
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    ((continuous_id.matrix_det:Continuous (fun A:Matrix (Fin k) (Fin k) ℝ=>A.det)).measurable.comp hM))

theorem actual_determinant_moment_lower {α:Type*}[MeasurableSpace α](μ:Measure α)[IsFiniteMeasure μ]
    (Z:α→Space n)(hZ:Measurable Z){c:ℝ}(hc:0≤c)
    (hm:∀v:Space n,ENNReal.ofReal (c*‖v‖)≤∫⁻t,ENNReal.ofReal |inner ℝ (Z t) v| ∂μ)
    (k:ℕ)(e:Fin k→Space n)(he:Orthonormal ℝ e):
    ENNReal.ofReal (c^k)≤∫⁻w:Fin k→α,ENNReal.ofReal |(frameEntries (fun i=>Z (w i)) e).det| ∂Measure.pi (fun _=>μ):=by
  induction k with
  | zero=>simp [Matrix.det_fin_zero,Measure.pi_empty_univ]
  | succ k ih=>
    let f:(Fin (k+1)→α)→ℝ≥0∞:=fun w=>ENNReal.ofReal |(frameEntries (fun i=>Z (w i)) e).det|
    have hf:Measurable f:=determinant_rows_measurable Z hZ e
    let g:α×(Fin k→α)→(Fin (k+1)→α):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>α) 0).symm
    have hg:MeasurePreserving g (μ.prod (Measure.pi fun _:Fin k=>μ)) (Measure.pi fun _:Fin (k+1)=>μ):=
      (measurePreserving_piFinSuccAbove (fun _:Fin (k+1)=>μ) 0).symm
    change _≤∫⁻w,f w ∂Measure.pi (fun _=>μ)
    rw [←hg.lintegral_comp hf]
    let h:α×(Fin k→α)→ℝ≥0∞:=f∘g
    change _≤∫⁻p,h p ∂μ.prod (Measure.pi fun _:Fin k=>μ)
    rw [lintegral_prod_symm h (hf.comp hg.measurable).aemeasurable]
    let T:(Fin k→α)→ℝ≥0∞:=fun p=>ENNReal.ofReal |(frameEntries (fun i=>Z (p i)) (fun j=>e j.succ)).det|
    have hT:Measurable T:=determinant_rows_measurable Z hZ (fun j=>e j.succ)
    have hpoint(p:Fin k→α):ENNReal.ofReal c*T p≤∫⁻t,h (t,p) ∂μ:=by
      have hp(t:α):h (t,p)=ENNReal.ofReal |inner ℝ (Z t) (cofactorVector (fun i=>Z (p i)) e)|:=by
        have H:(fun i=>Z (g (t,p) i))=Fin.cons (Z t) (fun i=>Z (p i)):=by
          funext i
          refine Fin.cases ?_ (fun j=>?_) i <;> rfl
        change ENNReal.ofReal |(frameEntries (fun i=>Z (g (t,p) i)) e).det|=_
        rw [H,determinant_first_row]
      simp_rw [hp]
      rw [←ENNReal.ofReal_mul hc]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cofactorVector_norm_lower (fun i=>Z (p i)) e he) hc)).trans (hm _)
    calc
      _=ENNReal.ofReal c*ENNReal.ofReal (c^k):=by rw [pow_succ',ENNReal.ofReal_mul hc]
      _≤ENNReal.ofReal c*(∫⁻p,T p ∂Measure.pi (fun _:Fin k=>μ)):=mul_le_mul' le_rfl (ih (fun j=>e j.succ) (he.comp _ (Fin.succ_injective k)))
      _=∫⁻p,ENNReal.ofReal c*T p ∂Measure.pi (fun _:Fin k=>μ):=(lintegral_const_mul _ hT).symm
      _≤_:=lintegral_mono hpoint

end
end R529
