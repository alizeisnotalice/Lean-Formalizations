module
public import R532.ActualDiagonalAmplitudeSum
@[expose] public section
namespace R532
open Set Filter Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_geometric_min {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃C≥0,∀(I:Finset ℤ)(X Y:ℝ),0≤X→0≤Y→
      (∑m∈I,min (2^((m:ℝ)*a)*X) (2^(-(m:ℝ)*b)*Y))≤
        C*X^(b/(a+b))*Y^(a/(a+b)):=by
  let ρ:ℝ:=2^(-a)
  let τ:ℝ:=2^(-b)
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hτ:0<τ:=by dsimp[τ];positivity
  have hρ1:ρ<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hτ1:τ<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)
  let C:ℝ:=(1-ρ)⁻¹+(1-τ)⁻¹
  have hC:0≤C:=add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le)) (inv_nonneg.mpr (sub_nonneg.mpr hτ1.le))
  refine ⟨C,hC,?_⟩
  intro I X Y hX hY
  rcases eq_or_lt_of_le hX with h0|hX'
  · have hZ:∀m:ℤ,min (2^((m:ℝ)*a)*X) (2^(-(m:ℝ)*b)*Y)=0:=by
      intro m;rw[←h0,mul_zero,min_eq_left (by positivity)]
    simp_rw[hZ,Finset.sum_const_zero,←h0,Real.zero_rpow (by positivity: (b/(a+b):ℝ)≠0),mul_zero,zero_mul] <;> rfl
  rcases eq_or_lt_of_le hY with h0|hY'
  · have hZ:∀m:ℤ,min (2^((m:ℝ)*a)*X) (2^(-(m:ℝ)*b)*Y)=0:=by
      intro m;rw[←h0,mul_zero,min_eq_right (by positivity)]
    simp_rw[hZ,Finset.sum_const_zero,←h0,Real.zero_rpow (by positivity: (a/(a+b):ℝ)≠0),mul_zero] <;> rfl
  let t:=Real.log (Y/X)/((a+b)*Real.log 2)
  let k:ℤ:=⌊t⌋
  let Z:=X^(b/(a+b))*Y^(a/(a+b))
  have hZ:0<Z:=by dsimp[Z];positivity
  have hSum:0<a+b:=by positivity
  have ht:(2:ℝ)^(t*(a+b))=Y/X:=by
    rw[Real.rpow_def_of_pos (by norm_num)]
    unfold t
    rw[show Real.log 2*(Real.log (Y/X)/((a+b)*Real.log 2)*(a+b))=Real.log (Y/X) by
      field_simp [(Real.log_pos (by norm_num:1<(2:ℝ))).ne',hSum.ne'] <;> ring,Real.exp_log (div_pos hY' hX')]
  have htA:(2:ℝ)^(t*a)*X=Z:=by
    have H:(2:ℝ)^(t*a)=(Y/X)^(a/(a+b)):=by
      rw[←ht,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1
      field_simp[hSum.ne']
    rw[H,Real.div_rpow hY hX]
    have he:X=X^(b/(a+b))*X^(a/(a+b)):=by
      rw[←Real.rpow_add hX',show b/(a+b)+a/(a+b)=1 by field_simp[hSum.ne'] <;> ring,Real.rpow_one]
    unfold Z
    calc
      _=(Y^(a/(a+b))/X^(a/(a+b)))*(X^(b/(a+b))*X^(a/(a+b))):=congrArg (fun z=>Y^(a/(a+b))/X^(a/(a+b))*z) he
      _=_:=by field_simp[(Real.rpow_pos_of_pos hX' (a/(a+b))).ne']
  have htB:(2:ℝ)^(-t*b)*Y=Z:=by
    rw[←htA]
    have H:(2:ℝ)^(-t*b)*(2:ℝ)^(t*(a+b))=(2:ℝ)^(t*a):=by
      rw[←Real.rpow_add (by norm_num:0<(2:ℝ))]
      congr 1;ring
    rw[ht] at H
    calc
      _=((2:ℝ)^(-t*b)*(Y/X))*X:=by field_simp[hX'.ne']
      _=_:=by rw[H]
  have hB:∀m∈I,min (2^((m:ℝ)*a)*X) (2^(-(m:ℝ)*b)*Y)≤Z*(if m≤k then ρ^(k-m).toNat else τ^(m-(k+1)).toNat):=by
    intro m hm
    by_cases h:m≤k
    · rw[if_pos h]
      refine (min_le_left _ _).trans ?_
      have H:(2:ℝ)^((k:ℝ)*a)*X≤Z:=by
        rw[←htA]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (Int.floor_le t) ha.le)) hX
      calc
        _=((2:ℝ)^((k:ℝ)*a)*X)*ρ^(k-m).toNat:=by
          rw[show ρ^(k-m).toNat=(2:ℝ)^((m:ℝ)*a-(k:ℝ)*a) by
            unfold ρ;rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
            congr 1
            rw[show ((k-m).toNat:ℝ)=(k-m:ℤ) by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h)]
            push_cast;ring]
          rw[mul_right_comm,←Real.rpow_add (by norm_num:0<(2:ℝ))]
          congr 1;congr 1;ring
        _≤_:=mul_le_mul_of_nonneg_right H (pow_nonneg hρ.le _)
    · rw[if_neg h]
      refine (min_le_right _ _).trans ?_
      have H:(2:ℝ)^(-((k:ℝ)+1)*b)*Y≤Z:=by
        rw[←htB]
        apply mul_le_mul_of_nonneg_right _ hY
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_right (neg_le_neg (Int.lt_floor_add_one t).le) hb.le
      calc
        _=((2:ℝ)^(-((k:ℝ)+1)*b)*Y)*τ^(m-(k+1)).toNat:=by
          rw[show τ^(m-(k+1)).toNat=(2:ℝ)^(-(m:ℝ)*b-(-((k:ℝ)+1)*b)) by
            unfold τ;rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
            congr 1
            have hh:0≤m-(k+1):=by omega
            rw[show ((m-(k+1)).toNat:ℝ)=(m-(k+1):ℤ) by exact_mod_cast Int.toNat_of_nonneg hh]
            push_cast;ring]
          rw[mul_right_comm,←Real.rpow_add (by norm_num:0<(2:ℝ))]
          congr 1;congr 1;ring
        _≤_:=mul_le_mul_of_nonneg_right H (pow_nonneg hτ.le _)
  refine (Finset.sum_le_sum hB).trans ?_
  rw[←Finset.mul_sum,Finset.sum_ite,show (I.filter fun i=>¬i≤k)=I.filter (fun i=>k < i) by ext i;simp]
  have H:=add_le_add (diagonalGeom_int_low I k hρ.le hρ1) (diagonalGeom_int_high I k hτ.le hτ1)
  exact (mul_le_mul_of_nonneg_left H hZ.le).trans_eq (by unfold C Z;ring)
end
end R532
