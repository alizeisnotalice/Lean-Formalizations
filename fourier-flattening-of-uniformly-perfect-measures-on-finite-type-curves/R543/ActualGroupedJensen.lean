module

public import R543.ActualGroupedMeasure

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def groupedPositiveSum {d:ℕ}{ι:Type*}(S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d)):Measure (EVec d) :=
  ∑i∈S,ENNReal.ofReal (c i) • ν i

instance groupedPositiveSum_finite {d:ℕ}{ι:Type*}(S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d))
    [∀i,IsFiniteMeasure (ν i)]:IsFiniteMeasure (groupedPositiveSum S c ν) := by
  unfold groupedPositiveSum
  letI (i:ι):IsFiniteMeasure (ENNReal.ofReal (c i)•ν i):=(ν i).smul_finite ENNReal.ofReal_ne_top
  infer_instance

theorem fourierMeasure_groupedSum {d:ℕ}{ι:Type*}(S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d))
    [∀i,IsFiniteMeasure (ν i)](hc:∀i∈S,0≤c i)(ξ:EVec d):
    fourierMeasure (groupedPositiveSum S c ν) ξ=∑i∈S,(c i:ℂ)*fourierMeasure (ν i) ξ := by
  unfold groupedPositiveSum fourierMeasure
  simp only [charFun_apply]
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hc i hi)]
    rfl
  · intro i hi
    exact (fourierPhase_integrable ξ (ν i)).smul_measure ENNReal.ofReal_ne_top

theorem fourierMeasure_groupedSum_norm {d:ℕ}{ι:Type*}(S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d))
    [∀i,IsFiniteMeasure (ν i)](hc:∀i∈S,0≤c i)(ξ:EVec d):
    ‖fourierMeasure (groupedPositiveSum S c ν) ξ‖≤∑i∈S,c i*‖fourierMeasure (ν i) ξ‖ := by
  rw [fourierMeasure_groupedSum S c ν hc]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc i hi)]

/-- Actual finite positive mixture under a common L^n moment bound.
The exact coefficient loss is the n-th power of the total coefficient,
not the number of active groups. -/
theorem actual_grouped_sum_moment {d:ℕ}{ι:Type*}(ω:Measure (EVec d))[IsFiniteMeasure ω]
    (S:Finset ι)(c:ι→ℝ)(ν:ι→Measure (EVec d))[∀i,IsFiniteMeasure (ν i)]
    (hc:∀i∈S,0≤c i){n:ℕ}(hn:0<n){Q L:ℝ}(hQ:0≤Q)(hL:∑i∈S,c i≤L)
    (hMom:∀i∈S,(∫ξ,‖fourierMeasure (ν i) ξ‖^n ∂ω)≤Q):
    (∫ξ,‖fourierMeasure (groupedPositiveSum S c ν) ξ‖^n ∂ω)≤L^n*Q := by
  let T:=∑i∈S,c i
  have hT:0≤T:=Finset.sum_nonneg hc
  by_cases hT0:T=0
  · have hcz:∀i∈S,c i=0:=by
      intro i hi
      have h: c i≤T:=Finset.single_le_sum hc hi
      linarith [hc i hi]
    have hz:groupedPositiveSum S c ν=0:=by
      unfold groupedPositiveSum
      exact Finset.sum_eq_zero fun i hi=>by rw [hcz i hi,ENNReal.ofReal_zero,zero_smul]
    rw [hz]
    simp [fourierMeasure,charFun_zero_measure,zero_pow hn.ne']
    exact mul_nonneg (pow_nonneg (hT.trans hL) _) hQ
  · have hTp:0<T:=lt_of_le_of_ne hT (Ne.symm hT0)
    let w (i:ι):ℝ:=c i/T
    have hw:∀i∈S,0≤w i:=fun i hi=>div_nonneg (hc i hi) hT
    have hws:∑i∈S,w i=1:=by unfold w;rw [←Finset.sum_div,div_self hT0]
    have hPoint (ξ:EVec d):‖fourierMeasure (groupedPositiveSum S c ν) ξ‖^n ≤
        T^n * (∑i∈S,w i*‖fourierMeasure (ν i) ξ‖^n) := by
      let a (i:ι):ℝ:=‖fourierMeasure (ν i) ξ‖
      have hJ: (∑i∈S,w i*a i)^n ≤ ∑i∈S,w i*(a i)^n := by
        exact (convexOn_pow n).map_sum_le hw hws (fun i hi=>show a i∈Ici 0 from norm_nonneg _)
      have he:∑i∈S,c i*a i=T*(∑i∈S,w i*a i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        unfold w
        field_simp [hT0]
      have hNorm:=fourierMeasure_groupedSum_norm S c ν hc ξ
      change ‖fourierMeasure (groupedPositiveSum S c ν) ξ‖ ≤ ∑i∈S,c i*a i at hNorm
      rw [he] at hNorm
      refine (pow_le_pow_left₀ (norm_nonneg _) hNorm _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hJ (pow_nonneg hT _)
    have hI (i:ι):Integrable (fun ξ=>w i*‖fourierMeasure (ν i) ξ‖^n) ω:=
      (fourierMoment_integrable ω (ν i) n).const_mul _
    calc
      _ ≤ ∫ξ,T^n*(∑i∈S,w i*‖fourierMeasure (ν i) ξ‖^n) ∂ω := by
        apply integral_mono (fourierMoment_integrable _ _ _)
          ((integrable_finsetSum S fun i _=>hI i).const_mul _)
        exact hPoint
      _ = T^n*(∑i∈S,w i*(∫ξ,‖fourierMeasure (ν i) ξ‖^n ∂ω)) := by
        rw [integral_const_mul,integral_finsetSum S (fun i _=>hI i)]
        simp_rw [integral_const_mul]
      _ ≤ T^n*(∑i∈S,w i*Q) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hMom i hi) (hw i hi)) (pow_nonneg hT _)
      _ = T^n*Q := by rw [←Finset.sum_mul,hws,one_mul]
      _ ≤ L^n*Q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT hL _) hQ

end
end R543.Actual
