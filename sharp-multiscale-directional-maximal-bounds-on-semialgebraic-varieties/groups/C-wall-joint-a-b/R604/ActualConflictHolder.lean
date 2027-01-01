module
public import R604.ActualPhysicalRootMarkers
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem log_square_quarter (m:ℕ)(hm:1≤m):
    (Real.log (2+m:ℝ))^2≤192*(m:ℝ)^(1/4:ℝ):=by
  let t:ℝ:=2+m
  have ht:0<t:=by dsimp [t];positivity
  have hlog:0≤Real.log t:=Real.log_nonneg (by dsimp [t];linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hL:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1/8:ℝ))
  rw [Real.log_rpow ht] at hL
  have H:Real.log t≤8*t^(1/8:ℝ):=by linarith
  have HS:((8:ℝ)*t^(1/8:ℝ))^2=64*t^(1/4:ℝ):=by
    rw [mul_pow]
    have Ht:(t^(1/8:ℝ))^2=t^(1/4:ℝ):=by
      rw [←Real.rpow_natCast (t^(1/8:ℝ)) 2,←Real.rpow_mul ht.le]
      norm_num
    rw [Ht]
    norm_num
  have hT:t≤3*(m:ℝ):=by dsimp [t];linarith [show (1:ℝ)≤m by exact_mod_cast hm]
  have hP:t^(1/4:ℝ)≤3*(m:ℝ)^(1/4:ℝ):=by
    apply (Real.rpow_le_rpow ht.le hT (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num:0≤(3:ℝ)) (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _≤(3:ℝ)^ (1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _=_:=Real.rpow_one _
  change (Real.log t)^2≤_
  exact (pow_le_pow_left₀ hlog H 2).trans (by rw [HS];nlinarith [hP])

theorem conflict_log_holder {α:Type*}(E:Finset α)(m:α→ℕ)(p:α→ℝ≥0∞)
    (hm:∀i∈E,1≤m i):
    ∑i∈E,p i*(ENNReal.ofReal (Real.log (2+(m i:ℝ))))^2≤
      192*((∑i∈E,(m i:ℝ≥0∞))^(1/4:ℝ))*((∑i∈E,p i^(4/3:ℝ))^(3/4:ℝ)):=by
  have H:∀i∈E,(ENNReal.ofReal (Real.log (2+(m i:ℝ))))^2≤192*((m i:ℝ≥0∞)^(1/4:ℝ)):=by
    intro i hi
    have H:=ENNReal.ofReal_le_ofReal (log_square_quarter (m i) (hm i hi))
    rw [ENNReal.ofReal_pow (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (m i)])),ENNReal.ofReal_mul (by norm_num:0≤(192:ℝ)),
      ←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num:0≤(1/4:ℝ)),ENNReal.ofReal_natCast] at H
    simpa using H
  apply (Finset.sum_le_sum (fun i hi=>mul_le_mul' le_rfl (H i hi))).trans
  have hEq:(∑i∈E,p i*(192*(m i:ℝ≥0∞)^(1/4:ℝ)))=192*∑i∈E,((m i:ℝ≥0∞)^(1/4:ℝ))*p i:=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ac_rfl)
  rw [hEq]
  have hpq:(4:ℝ).HolderConjugate (4/3:ℝ):=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have HH:=ENNReal.inner_le_Lp_mul_Lq E (fun i=>(m i:ℝ≥0∞)^(1/4:ℝ)) p hpq
  have Hpow:∀i:α,((m i:ℝ≥0∞)^(1/4:ℝ))^(4:ℝ)=(m i:ℝ≥0∞):=by
    intro i
    rw [←ENNReal.rpow_mul,show (1/4:ℝ)*4=1 by norm_num,ENNReal.rpow_one]
  simp_rw [Hpow,show (1:ℝ)/(4/3)=3/4 by norm_num] at HH
  rw [mul_assoc]
  exact mul_le_mul' le_rfl HH

theorem conflict_three_quarter_jensen {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Q:Ω→ℝ≥0∞)(hQ:AEMeasurable Q μ):
    (∫⁻x,(Q x)^(3/4:ℝ)∂μ)≤(∫⁻x,Q x∂μ)^(3/4:ℝ):=by
  have hpq:(4/3:ℝ).HolderConjugate (4:ℝ):=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hQ.pow_const (3/4:ℝ)) (aemeasurable_const (b:=(1:ℝ≥0∞)))
  simpa [←ENNReal.rpow_mul,show (3/4:ℝ)*(4/3:ℝ)=1 by norm_num,show (1:ℝ)/(4/3)=3/4 by norm_num] using H

end
end R604
