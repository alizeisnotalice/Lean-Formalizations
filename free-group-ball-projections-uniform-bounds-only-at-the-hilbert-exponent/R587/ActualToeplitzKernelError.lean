module
public import R587.ActualToeplitzSummation
@[expose] public section
noncomputable section
namespace R587
open scoped BigOperators

theorem toeplitzAtom_sum (a:ℤ)(c:ℝ):(∑' b,toeplitzAtom a c b)=c:=by
  unfold toeplitzAtom
  rw [tsum_eq_single a]
  · simp
  · intro b hb;simp [hb]

theorem toeplitzAtom_summable (a:ℤ)(c:ℝ):Summable (toeplitzAtom a c):=by
  apply summable_of_ne_finset_zero (s:={a})
  intro b hb
  simp [toeplitzAtom,show b≠a by simpa using hb]

def toeplitzDeltaMajor (k:ℕ)(r a:ℤ)(b:ℤ):ℝ:=
  toeplitzAtom (a+1) (1/(k:ℝ)) b+
  toeplitzAtom (-(k:ℤ)+1-r) (1/(k:ℝ)) b+
  toeplitzAtom (1-r) (2/(k:ℝ)) b+
  toeplitzAtom ((k:ℤ)+1-r) (1/(k:ℝ)) b

theorem toeplitzDeltaMajor_sum (k:ℕ)(r a:ℤ):
    Summable (toeplitzDeltaMajor k r a) ∧ (∑' b,toeplitzDeltaMajor k r a b)=5/(k:ℝ):=by
  unfold toeplitzDeltaMajor
  have h₁:=toeplitzAtom_summable (a+1) (1/(k:ℝ))
  have h₂:=toeplitzAtom_summable (-(k:ℤ)+1-r) (1/(k:ℝ))
  have h₃:=toeplitzAtom_summable (1-r) (2/(k:ℝ))
  have h₄:=toeplitzAtom_summable ((k:ℤ)+1-r) (1/(k:ℝ))
  refine ⟨((h₁.add h₂).add h₃).add h₄,?_⟩
  rw [((h₁.add h₂).add h₃).tsum_add h₄,(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂]
  simp only [toeplitzAtom_sum]
  ring

theorem toeplitzDeltaMajor_pointwise {k:ℕ}(hk:0<k)(r a b:ℤ):
    |toeplitzDifference (toeplitzTailSlope k r a) b|≤toeplitzDeltaMajor k r a b:=by
  rw [toeplitzTailSlope_difference]
  unfold toeplitzDeltaMajor
  have hp:0<(k:ℝ):=by exact_mod_cast hk
  have hfirst:|toeplitzAtom (a+1) (toeplitzSlope k (r+a+1)) b|≤toeplitzAtom (a+1) (1/(k:ℝ)) b:=by
    unfold toeplitzAtom
    split_ifs
    · exact toeplitzSlope_abs hk _
    · simp
  have htail:|(if a+1<b then toeplitzSlope k (r+b)-toeplitzSlope k (r+b-1) else 0)|≤
      toeplitzAtom (-(k:ℤ)+1-r) (1/(k:ℝ)) b+
      toeplitzAtom (1-r) (2/(k:ℝ)) b+
      toeplitzAtom ((k:ℤ)+1-r) (1/(k:ℝ)) b:=by
    unfold toeplitzAtom
    rw [toeplitzSlope_delta hk]
    simp only [show r+b=-(k:ℤ)+1 ↔ b=-(k:ℤ)+1-r by omega,
      show r+b=1 ↔ b=1-r by omega,show r+b=(k:ℤ)+1 ↔ b=(k:ℤ)+1-r by omega]
    split_ifs <;> try omega
    all_goals norm_num [abs_div,abs_of_pos hp] <;> try positivity
    all_goals field_simp [hp.ne'] <;> norm_num
  exact (abs_add_le _ _).trans (by linarith)

theorem toeplitzTailSlope_series_bound {k:ℕ}(hk:0<k)(r a:ℤ){z:ℂ}(hz:‖z‖=1):
    ‖(1-z)*toeplitzSeries (toeplitzTailSlope k r a) z‖≤5/(k:ℝ):=by
  have hn:z≠0:=by intro h;rw [h,norm_zero] at hz;norm_num at hz
  rw [toeplitzSeries_mul_sub (toeplitzTailSlope_finite ..) hn]
  unfold toeplitzSeries
  have hs:=toeplitzFinite_summable (toeplitzFinite_difference (toeplitzTailSlope_finite k r a)) (fun b=>z^b)
  have hsN:Summable (fun b=>‖(toeplitzDifference (toeplitzTailSlope k r a) b:ℂ)*z^b‖):=by
    obtain ⟨l,u,h⟩:=toeplitzFinite_difference (toeplitzTailSlope_finite k r a)
    apply summable_of_ne_finset_zero (s:=Finset.Icc l u)
    intro b hb
    rw [h b (by simp only [Finset.mem_Icc,not_and_or,not_le] at hb;omega),Complex.ofReal_zero,zero_mul,norm_zero]
  calc
    _≤∑' b,‖(toeplitzDifference (toeplitzTailSlope k r a) b:ℂ)*z^b‖:=norm_tsum_le_tsum_norm hsN
    _≤∑' b,toeplitzDeltaMajor k r a b:=hsN.tsum_le_tsum (fun b=>by
      rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact toeplitzDeltaMajor_pointwise hk r a b) (toeplitzDeltaMajor_sum k r a).1
    _=_:=(toeplitzDeltaMajor_sum k r a).2

/-- Genuine summation by parts (5.3), with a slightly sharper explicit
5/k variation constant, valid even if the selected interval is empty. -/
theorem toeplitzKernel_error {k:ℕ}(hk:0<k)(r a:ℤ){z:ℂ}(hz:‖z‖=1)(hz₁:z≠1):
    ‖toeplitzKernel k r a z-(toeplitzWeight k (r+a):ℂ)*z^a/(1-z)‖≤
      5/((k:ℝ)*‖1-z‖^2):=by
  have hn:z≠0:=by intro h;rw [h,norm_zero] at hz;norm_num at hz
  have hd:1-z≠0:=sub_ne_zero.mpr (Ne.symm hz₁)
  have hdp:0<‖1-z‖:=norm_pos_iff.mpr hd
  have hK:=toeplitzKernel_first k r a hn
  have hT:=toeplitzTailSlope_series_bound hk r a hz
  have hEq:(1-z)^2*(toeplitzKernel k r a z-(toeplitzWeight k (r+a):ℂ)*z^a/(1-z))=
      (1-z)*toeplitzSeries (toeplitzTailSlope k r a) z:=by
    calc
      _=(1-z)*((1-z)*toeplitzKernel k r a z-(toeplitzWeight k (r+a):ℂ)*z^a):=by
        field_simp [hd]
        <;> ring
      _=_:=by rw [hK,add_sub_cancel_left]
  rw [←hEq,norm_mul,norm_pow] at hT
  apply (le_div_iff₀ (by positivity)).mpr
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have h:‖1-z‖^2*‖toeplitzKernel k r a z-(toeplitzWeight k (r+a):ℂ)*z^a/(1-z)‖*(k:ℝ)≤5:=
    (le_div_iff₀ hk').mp hT
  linarith only [h]

end R587
