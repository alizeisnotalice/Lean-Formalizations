module
public import R532.ShortInteriorLowerIntegral

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorMaxNorm (α T q:ℝ)(f:GlideSchwartz):ℝ≥0∞:=
  (∫⁻x, (shortDifferenceMaximal α T f x)^q)^(1/q)

theorem shortDifferenceMaximal_measurable (α T:ℝ)(f:GlideSchwartz):
    Measurable (shortDifferenceMaximal α T f):=by
  have hD (t:{t:ℝ // |t|≤T}):Continuous (fun x:ℝ=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖):=by
    exact ENNReal.continuous_ofReal.comp (((glideObserve_continuous α t.val f).sub f.continuous).norm)
  have hS:LowerSemicontinuous (fun x:ℝ=>⨆t:{t:ℝ // |t|≤T},ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖):=
    lowerSemicontinuous_iSup (fun t=>(hD t).lowerSemicontinuous)
  exact hS.measurable

theorem shortInteriorMaxNorm_lower {α T t q a L:ℝ}(hq:0<q)(ha:0≤a)(hL:0≤L)
    (ht:|t|≤T)(f:GlideSchwartz)(h:∀x∈Icc (-a) a,L≤‖shortDifferenceObserve α t f x‖):
    ENNReal.ofReal (L*(2*a)^(1/q))≤shortInteriorMaxNorm α T q f:=by
  have hM:∀x∈Icc (-a) a,ENNReal.ofReal L≤shortDifferenceMaximal α T f x:=by
    intro x hx
    exact (ENNReal.ofReal_le_ofReal (h x hx)).trans (le_iSup (fun u:{u:ℝ // |u|≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val f x‖) ⟨t,ht⟩)
  have H: (ENNReal.ofReal L)^q*ENNReal.ofReal (2*a)≤∫⁻x,shortDifferenceMaximal α T f x ^ q:=by
    calc
      _=(∫⁻x in Icc (-a) a,(ENNReal.ofReal L)^q):=by rw [setLIntegral_const,Real.volume_Icc]; ring_nf
      _≤∫⁻x in Icc (-a) a,shortDifferenceMaximal α T f x ^ q:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
        exact ENNReal.rpow_le_rpow (hM x hx) hq.le
      _≤_:=lintegral_mono' Measure.restrict_le_self le_rfl
  have hE:=ENNReal.rpow_le_rpow H (by positivity:0≤1/q)
  unfold shortInteriorMaxNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,
    show q*(1/q)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity:0≤2*a) (by positivity:0≤1/q),
    ←ENNReal.ofReal_mul hL] at hE
  exact hE

theorem shortInteriorTest_norm {A p:ℝ}(hA:0<A)(hp:0<p)(s γ:ℝ):
    ‖(shortWeightedInput s γ (shortInteriorTest s γ A hA)).toLp (ENNReal.ofReal p)‖=
      A^(1-1/p)*‖(𝓕⁻ (shortInteriorBump 1 (by norm_num))).toLp (ENNReal.ofReal p)‖:=by
  rw [shortInteriorTest_weighted,SchwartzMap.norm_toLp' (by simp [hp]) (by simp),SchwartzMap.norm_toLp' (by simp [hp]) (by simp),
    ENNReal.toReal_ofReal hp.le]
  let g:GlideSchwartz:=𝓕⁻ (shortInteriorBump 1 (by norm_num))
  change (∫x,‖(𝓕⁻ (shortInteriorBump A hA)) x‖^p)^(p⁻¹)=A^(1-1/p)*(∫x,‖g x‖^p)^(p⁻¹)
  simp_rw [shortInteriorBump_inverse_scale hA,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le,Real.mul_rpow hA.le (norm_nonneg _)]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x=>‖g x‖^p) A,
    abs_of_pos (inv_pos.mpr hA),smul_eq_mul,←mul_assoc]
  -- simplify the actual scalar powers before the outer root
  have Ha:A^p*A⁻¹=A^(p-1):=by rw [←Real.rpow_neg_one,←Real.rpow_add hA];ring_nf
  rw [Ha,Real.mul_rpow (Real.rpow_nonneg hA.le _) (integral_nonneg fun _=>by positivity),←Real.rpow_mul hA.le]
  congr 1
  field_simp
  <;> ring

end
end R532
