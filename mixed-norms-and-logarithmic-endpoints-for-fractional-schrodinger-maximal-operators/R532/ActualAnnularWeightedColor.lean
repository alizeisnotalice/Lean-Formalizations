module
public import R532.ActualAnnularColorUnion

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

/-- Weighted integration of a localized broad term on disjoint
measurable cells with finitely supported local inputs. The second
factor is actual L², not a common pointwise estimate for broad. -/
theorem annular_weighted_cell_sum {ι:Type*}(S:Finset ι)(U V:ι→Set ℝ)
    (hU:∀i,MeasurableSet (U i))(hV:∀i,MeasurableSet (V i))(hVU:∀i,V i⊆U i)
    (F:ι→ℝ→ℝ)(W:ℝ→ℝ)(hF:∀i,Measurable (F i))(hW:Measurable W)
    (hF0:∀i u,0≤F i u)(hW0:∀u,0≤W u)(hZ:∀i∉S,∀u,F i u=0)
    (hF2:∀i,MemLp (F i) 2 (volume.restrict (V i)))(hW2:∀i,MemLp W 2 (volume.restrict (U i)))
    (A M:ℝ)(hA:0≤A)(hM:0≤M)
    (hSumF:∑i∈S,∫u in V i,(F i u)^2≤A)
    (hSumW:∑i∈S,∫u in U i,W u^2≤M):
    Summable (fun i=>∫u in V i,F i u*W u) ∧
      (∑'i,∫u in V i,F i u*W u)≤Real.sqrt A*Real.sqrt M:=by
  classical
  have hZero:∀i∉S,∫u in V i,F i u*W u=0:=by
    intro i hi;simp_rw[hZ i hi,zero_mul];simp
  refine ⟨summable_of_ne_finset_zero hZero,?_⟩
  rw[tsum_eq_sum hZero]
  let a(i:ι):=Real.sqrt (∫u in V i,(F i u)^2)
  let b(i:ι):=Real.sqrt (∫u in U i,W u^2)
  have hBound(i:ι):∫u in V i,F i u*W u≤a i*b i:=by
    have H:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (μ:=volume.restrict (V i))
      (by norm_num [Real.holderConjugate_iff])
      (show MemLp (F i) (ENNReal.ofReal 2) _ by simpa using hF2 i)
      (show MemLp W (ENNReal.ofReal 2) _ by simpa using (hW2 i).mono_measure (Measure.restrict_mono (hVU i) le_rfl))
    simp_rw[Real.norm_eq_abs,abs_of_nonneg (hF0 i _),abs_of_nonneg (hW0 _),Real.rpow_two,←Real.sqrt_eq_rpow] at H
    have HW:∫u in V i,W u^2≤∫u in U i,W u^2:=
      setIntegral_mono_set (hW2 i).integrable_sq (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ (hVU i))
    exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HW) (Real.sqrt_nonneg _))
  have ha:∑i∈S,(a i)^2≤A:=by
    simp_rw [a,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
    exact hSumF
  have hb:∑i∈S,(b i)^2≤M:=by
    simp_rw[b,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
    exact hSumW
  exact (Finset.sum_le_sum (fun i _=>hBound i)).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt S a b).trans
      (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
end
end R532
