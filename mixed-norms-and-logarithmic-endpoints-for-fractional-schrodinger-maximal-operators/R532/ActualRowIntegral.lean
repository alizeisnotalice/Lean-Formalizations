module
public import R532.ActualPowerRow

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem actualPowerRow_bound (A:Set ℝ)(hA:MeasurableSet A)(x:ℝ){M:ℝ}
    (hM:0≤M)(hVol:volume A≤ENNReal.ofReal M):
    (∫⁻y in A,ENNReal.ofReal (actualPowerRow x y))≤ENNReal.ofReal (3*Real.sqrt M):=by
  by_cases h0:M=0
  · have hh:volume A=0:=by simpa[h0] using hVol
    have hR:volume.restrict A=0:=Measure.restrict_eq_zero.mpr hh
    simp[h0,hR]
  have hp:0<M:=lt_of_le_of_ne hM (Ne.symm h0)
  let b:= (Real.sqrt M)⁻¹
  have hs:0<Real.sqrt M:=Real.sqrt_pos.2 hp
  have hb:0<b:=inv_pos.mpr hs
  let μ:=volume.restrict A
  let d:=fun t:ℝ=>μ {y|t<actualPowerRow x y}
  have hd1:∀t,d t≤ENNReal.ofReal M:=by
    intro t
    calc
      d t≤μ univ:=measure_mono (subset_univ _)
      _=volume A:=by simp[μ]
      _≤_:=hVol
  have hd2:∀t,0<t→d t≤ENNReal.ofReal (2*t^(-2:ℝ)):=by
    intro t ht
    exact (Measure.restrict_le_self (s:=A) (μ:=volume) _).trans (actualPowerRow_tail x ht)
  have hEq:(∫⁻ y in A,ENNReal.ofReal (actualPowerRow x y))=∫⁻ t in Ioi 0,d t:=
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (actualPowerRow_nonneg x)) (actualPowerRow_measurable x).aemeasurable
  have hSplit:Ioi (0:ℝ)=Ioc 0 b∪Ioi b:=by
    ext t; simp only[mem_Ioi,mem_union,mem_Ioc];constructor
    · intro ht; by_cases h:t≤b
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h,_⟩|h);exact h;exact hb.trans h
  have hDisj:Disjoint (Ioc (0:ℝ) b) (Ioi b):=by
    rw[Set.disjoint_left];intro t ht ht';exact (not_lt_of_ge ht.2) ht'
  have hLow:(∫⁻ t in Ioc (0:ℝ) b,d t)≤ENNReal.ofReal (M*b):=by
    calc
      _≤∫⁻ t in Ioc (0:ℝ) b,ENNReal.ofReal M:=lintegral_mono (hd1)
      _=ENNReal.ofReal (M*b):=by
        rw[setLIntegral_const,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul hM]
  have hHigh:(∫⁻ t in Ioi b,d t)≤ENNReal.ofReal (2*b⁻¹):=by
    have hI:IntegrableOn (fun t:ℝ=>2*t^(-2:ℝ)) (Ioi b):=
      (integrableOn_Ioi_rpow_of_lt (by norm_num: (-2:ℝ)< -1) hb).const_mul 2
    have hN:∀ᵐ t ∂volume.restrict (Ioi b),0≤2*t^(-2:ℝ):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hb.trans ht).le _)
    calc
      _≤∫⁻ t in Ioi b,ENNReal.ofReal (2*t^(-2:ℝ)):=setLIntegral_mono' measurableSet_Ioi (fun t ht=>hd2 t (hb.trans ht))
      _=ENNReal.ofReal (∫ t in Ioi b,2*t^(-2:ℝ)):= (ofReal_integral_eq_lintegral_ofReal hI hN).symm
      _=ENNReal.ofReal (2*b⁻¹):=by
        rw[integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hb]
        norm_num
        rw[Real.rpow_neg hb.le,Real.rpow_one]
  rw[hEq,hSplit,lintegral_union measurableSet_Ioi hDisj]
  refine (add_le_add hLow hHigh).trans_eq ?_
  rw[←ENNReal.ofReal_add (mul_nonneg hM hb.le) (mul_nonneg (by norm_num) (inv_nonneg.mpr hb.le))]
  congr 1
  have hB:M*b=Real.sqrt M:=by
    dsimp[b]
    calc
      M*(Real.sqrt M)⁻¹=(Real.sqrt M)^2*(Real.sqrt M)⁻¹:=congrArg (fun z:ℝ=>z*(Real.sqrt M)⁻¹) (Real.sq_sqrt hM).symm
      _=Real.sqrt M:=by rw[pow_two,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  rw[hB,show b⁻¹=Real.sqrt M by simp[b]]
  ring

end
end R532
