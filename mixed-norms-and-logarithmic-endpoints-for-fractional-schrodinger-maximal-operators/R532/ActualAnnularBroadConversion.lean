module
public import R532.ActualAnnularBroadApprox

@[expose] public section
namespace R532
open Set MeasureTheory
open scoped BigOperators NNReal
noncomputable section

theorem annularFreqWidth_shift (j k:ℕ):
    annularFreqWidth (j+k)=annularFreqWidth j/(2:ℝ)^k:=by
  unfold annularFreqWidth
  rw[pow_add,div_div]

theorem annularWidth_geom (j n:ℕ)(ζ:ℝ)(hζ:0<ζ):
    ∑k∈Finset.range n,(annularFreqWidth (j+k+1))^ζ ≤
      (annularFreqWidth j)^ζ/(1-(2:ℝ)^(-ζ)):=by
  let q:ℝ:=(2:ℝ)^(-ζ)
  have hq:0<q:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:q<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he:∀k,(annularFreqWidth (j+k+1))^ζ=(annularFreqWidth j)^ζ*q^(k+1):=by
    intro k
    rw[show j+k+1=j+(k+1) by omega,annularFreqWidth_shift,Real.div_rpow (annularFreqWidth_pos _).le (by positivity)]
    unfold q
    have he' : ((2:ℝ)^(k+1))^ζ=((2:ℝ)^ζ)^(k+1):=by
      rw[←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
      congr 1; ring
    rw[he',Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_eq_mul_inv,inv_pow]
  simp_rw[he,←Finset.mul_sum]
  rw[div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (annularFreqWidth_pos _).le _)
  have hprod: (∑k∈Finset.range n,q^(k+1))*(1-q)=q-q^(n+1):=by
    induction n with
    | zero=>simp
    | succ n ih=>rw[Finset.sum_range_succ,add_mul,ih,pow_succ q (n+1)];ring
  change _ ≤ (1-q)⁻¹
  rw[←one_div]
  apply (le_div_iff₀ (by linarith :0<1-q)).mpr
  rw[hprod]
  linarith [pow_nonneg hq.le (n+1)]

/-- Smooth broadness tested by genuine sharp projections: the bound is
uniform in the number of subdivisions. The only fine-scale error is
L times the final dyadic width times the actual L¹ frequency norm. -/
theorem annular_smooth_from_dyadic
    (m F:ℝ→ℂ)(hF:Integrable F)(hMF:Integrable (fun x=>m x*F x))
    (hm:ContDiff ℝ 1 m)(hmInt:Integrable (deriv m))
    (L:ℝ≥0)(hmLip:LipschitzWith L m)(j n:ℕ)
    (a r C V ζ:ℝ)(hC:0≤C)(hV:0≤V)(hζ:0<ζ)
    (hw:r≤annularFreqWidth j)(hs:Function.support m⊆Icc a (a+r))
    (hM:∀x,‖m x‖≤C)(hTV:∫x,‖deriv m x‖≤C)
    (hProj:∀l≤n,∀k<2^(j+l),‖annularFreqIntegral F (j+l) k‖≤
      (annularFreqWidth (j+l))^ζ*V):
    ‖∫x in Ico (-2:ℝ) 2,m x*F x‖≤
      ((2*C+C/(1-(2:ℝ)^(-ζ)))*(annularFreqWidth j)^ζ)*V+
      (L:ℝ)*annularFreqWidth (j+n)*(∫x,‖F x‖):=by
  have hbase:=annularStep_base_bound m F j a r C ((annularFreqWidth j)^ζ*V) hw hs hC
    (mul_nonneg (Real.rpow_nonneg (annularFreqWidth_pos _).le _) hV) hM
    (fun k hk=>by simpa using hProj 0 (by omega) k (by simpa using hk))
  have hsum:∀N≤n,‖annularStepIntegral m F (j+N)‖≤
      2*C*(annularFreqWidth j)^ζ*V+
      C*V*(∑k∈Finset.range N,(annularFreqWidth (j+k+1))^ζ):=by
    intro N
    induction N with
    | zero=>
      intro _
      simp only [add_zero,Finset.range_zero,Finset.sum_empty,mul_zero]
      exact hbase.trans_eq (by ring)
    | succ N ih=>
      intro hN
      have H:=ih (by omega)
      have hB:0≤(annularFreqWidth (j+N+1))^ζ*V:=mul_nonneg
        (Real.rpow_nonneg (annularFreqWidth_pos _).le _) hV
      have hdiff:=annularStep_difference_bound m F hF hm hmInt (j+N)
        ((annularFreqWidth (j+N+1))^ζ*V) hB (fun k hk=>by
          simpa only [Nat.add_assoc] using hProj (N+1) hN k (by simpa only [Nat.add_assoc] using hk))
      rw[Finset.sum_range_succ]
      calc
        _≤‖annularStepIntegral m F (j+N+1)-annularStepIntegral m F (j+N)‖+
             ‖annularStepIntegral m F (j+N)‖:=by
             rw[←sub_add_cancel (annularStepIntegral m F (j+N+1)) (annularStepIntegral m F (j+N))] at ⊢
             simpa [Nat.add_assoc] using norm_add_le
               (annularStepIntegral m F (j+N+1)-annularStepIntegral m F (j+N)) (annularStepIntegral m F (j+N))
        _≤ (annularFreqWidth (j+N+1))^ζ*V*C+
              (2*C*(annularFreqWidth j)^ζ*V+C*V*∑k∈Finset.range N,(annularFreqWidth (j+k+1))^ζ):=
              add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hTV hB)) H
        _=_:=by ring
  have hN:=hsum n le_rfl
  have hG:=annularWidth_geom j n ζ hζ
  have hS:‖annularStepIntegral m F (j+n)‖≤
      ((2*C+C/(1-(2:ℝ)^(-ζ)))*(annularFreqWidth j)^ζ)*V:=by
    refine hN.trans ?_
    have H:=mul_le_mul_of_nonneg_left hG (mul_nonneg hC hV)
    calc
      _≤2*C*(annularFreqWidth j)^ζ*V+C*V*((annularFreqWidth j)^ζ/(1-(2:ℝ)^(-ζ))):=add_le_add_right H _
      _=_:=by ring
  have hA:=annularStep_approx m F hF hMF (j+n) L hmLip
  let X:ℂ:=∫x in Ico (-2:ℝ) 2,m x*F x
  change ‖X‖≤_
  calc
    _=‖annularStepIntegral m F (j+n)+(X-annularStepIntegral m F (j+n))‖:=by congr 1;abel
    _≤‖annularStepIntegral m F (j+n)‖+‖X-annularStepIntegral m F (j+n)‖:=norm_add_le _ _
    _≤_:=add_le_add hS hA

end
end R532
