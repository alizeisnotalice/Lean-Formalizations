module
public import R532.ActualAnnularBilinearProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal Interval
noncomputable section

def annularBilinearRow (r x y:ℝ):ℝ:=min (r*actualPowerRow x y) ((actualPowerRow x y)^3)

theorem annularBilinearRow_measurable (r x:ℝ):Measurable (annularBilinearRow r x):=
  (measurable_const.mul (actualPowerRow_measurable x)).min ((actualPowerRow_measurable x).pow_const _)
theorem annularBilinearRow_nonneg {r:ℝ}(hr:0≤r)(x y:ℝ):0≤annularBilinearRow r x y:=
  le_min (mul_nonneg hr (actualPowerRow_nonneg _ _)) (pow_nonneg (actualPowerRow_nonneg _ _) _)

theorem annularBilinearRow_tail_high (r x t:ℝ)(hr:0<r)(ht:0<t):
    volume {y|t<annularBilinearRow r x y}≤ENNReal.ofReal (2*r^2*t^(-2:ℝ)):=by
  have hSub:{y|t<annularBilinearRow r x y}⊆{y|t/r<actualPowerRow x y}:=by
    intro y hy
    apply (div_lt_iff₀ hr).mpr
    exact (lt_min_iff.mp hy).1.trans_eq (mul_comm _ _)
  refine (measure_mono hSub).trans ((actualPowerRow_tail x (div_pos ht hr)).trans_eq ?_)
  congr 1
  rw[Real.div_rpow ht.le hr.le,Real.rpow_neg hr.le,Real.rpow_neg ht.le]
  norm_num only [Real.rpow_ofNat]
  field_simp [hr.ne',ht.ne'] <;> ring

theorem annularBilinearRow_tail_low (r x t:ℝ)(hr:0<r)(ht:0<t):
    volume {y|t<annularBilinearRow r x y}≤ENNReal.ofReal (2*t^(-2/3:ℝ)):=by
  have hSub:{y|t<annularBilinearRow r x y}⊆{y|t^(1/3:ℝ)<actualPowerRow x y}:=by
    intro y hy
    have H:(t:ℝ)<(actualPowerRow x y)^3:=(lt_min_iff.mp hy).2
    have H':t^(1/3:ℝ)<((actualPowerRow x y)^3)^(1/3:ℝ):=
      Real.rpow_lt_rpow ht.le H (by norm_num)
    rw[←Real.rpow_natCast_mul (actualPowerRow_nonneg x y)] at H'
    norm_num at H'
    exact H'
  refine (measure_mono hSub).trans ((actualPowerRow_tail x (Real.rpow_pos_of_pos ht _)).trans_eq ?_)
  congr 1
  rw[←Real.rpow_mul ht.le]
  norm_num

/-- Exact all-line Schur row bound 8√r, via layer cake with the true
switch t=r^(3/2). This is stronger than a finite output-mass estimate. -/
theorem annularBilinearRow_integral (r x:ℝ)(hr:0<r):
    (∫⁻y,ENNReal.ofReal (annularBilinearRow r x y))≤ENNReal.ofReal (8*Real.sqrt r):=by
  let b:=r^(3/2:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos hr _
  let f:=annularBilinearRow r x
  let d:=fun t:ℝ=>volume {y|t<f y}
  have hEq:(∫⁻y,ENNReal.ofReal (f y))=∫⁻t in Ioi 0,d t:=
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ (annularBilinearRow_nonneg hr.le x))
      (annularBilinearRow_measurable r x).aemeasurable
  have hSplit:Ioi (0:ℝ)=Ioc 0 b∪Ioi b:=by
    ext t
    simp only[mem_union,mem_Ioi,mem_Ioc]
    constructor
    · intro ht
      by_cases h:t≤b
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h,_⟩|h);exact h;exact hb.trans h
  have hDisj:Disjoint (Ioc (0:ℝ) b) (Ioi b):=by
    rw[Set.disjoint_left]
    intro t h h';exact (not_lt_of_ge h.2) h'
  have hL:(∫⁻t in Ioc (0:ℝ) b,d t)≤ENNReal.ofReal (6*Real.sqrt r):=by
    have hI:IntegrableOn (fun t:ℝ=>2*t^(-2/3:ℝ)) (Ioc 0 b):=
      ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=b) (by norm_num : (-1:ℝ)< -2/3)).const_mul 2).1
    have hN:∀ᵐ t∂volume.restrict (Ioc 0 b),0≤2*t^(-2/3:ℝ):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
    calc
      _≤∫⁻t in Ioc (0:ℝ) b,ENNReal.ofReal (2*t^(-2/3:ℝ)):=
        setLIntegral_mono' measurableSet_Ioc fun t ht=>annularBilinearRow_tail_low r x t hr ht.1
      _=ENNReal.ofReal (∫t in Ioc (0:ℝ) b,2*t^(-2/3:ℝ)):=(ofReal_integral_eq_lintegral_ofReal hI hN).symm
      _=_:=by
        rw[←intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -2/3))]
        congr 1
        norm_num
        rw[show b^(1/3:ℝ)=Real.sqrt r by unfold b;rw[←Real.rpow_mul hr.le,Real.sqrt_eq_rpow];norm_num]
        ring
  have hH:(∫⁻t in Ioi b,d t)≤ENNReal.ofReal (2*Real.sqrt r):=by
    have hI:IntegrableOn (fun t:ℝ=>2*r^2*t^(-2:ℝ)) (Ioi b):=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hb).const_mul _
    have hN:∀ᵐ t∂volume.restrict (Ioi b),0≤2*r^2*t^(-2:ℝ):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hb.trans ht).le _)
    calc
      _≤∫⁻t in Ioi b,ENNReal.ofReal (2*r^2*t^(-2:ℝ)):=
        setLIntegral_mono' measurableSet_Ioi fun t ht=>annularBilinearRow_tail_high r x t hr (hb.trans ht)
      _=ENNReal.ofReal (∫t in Ioi b,2*r^2*t^(-2:ℝ)):=(ofReal_integral_eq_lintegral_ofReal hI hN).symm
      _=_:=by
        rw[integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hb]
        congr 1
        norm_num
        rw[Real.rpow_neg hb.le,Real.rpow_one]
        have hE:r^2*b⁻¹=Real.sqrt r:=by
          unfold b
          rw[←Real.rpow_neg hr.le,←Real.rpow_natCast r 2,←Real.rpow_add hr,Real.sqrt_eq_rpow]
          norm_num
        nlinarith only [hE]
  change ∫⁻y,ENNReal.ofReal (f y)≤_
  rw[hEq,hSplit,lintegral_union measurableSet_Ioi hDisj]
  refine (add_le_add hL hH).trans_eq ?_
  rw[←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1;ring

end
end R532
