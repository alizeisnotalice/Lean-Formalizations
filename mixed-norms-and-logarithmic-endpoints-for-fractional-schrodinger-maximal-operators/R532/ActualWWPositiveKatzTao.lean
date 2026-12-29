module
public import R532.ActualWWTranslateConfiguration

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem ww_actual_KT_scale_loss {δ ε η m t c K X M M' T:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hδ2:δ ≤ 1/2)(hε:0 < ε)(hm:0 ≤ m)(hη:η ≤ ε/2)
    (hc:0 < c)(hK:1 ≤ K)(hKη:K ≤ δ^(-η))(hX:0 < X)(hM:0 < M)(hM':0 < M')
    (hMM':M ≤ 49*M')(hT:0 ≤ T)(hXK:X ≤ K*δ^(-t))
    (hBound:c*(δ/2)^(-m+ε/4)*M' ≤ 121*(δ^(-t)/(4*X)+1)*T):
    c/(121*98)*δ^(t-m+ε)*M*X ≤ T:=by
  have hd':0 < δ/2:=by positivity
  have hd12:δ*δ ≤ δ/2:=by nlinarith [mul_le_mul_of_nonneg_left hδ2 hδ.le]
  have hPow:δ^(-m+ε/2)  ≤  (δ/2)^(-m+ε/4):=by
    rw [Real.rpow_add hδ,Real.rpow_add hd']
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos hd' (by linarith) (by linarith)
    · have H:=Real.rpow_le_rpow (mul_nonneg hδ.le hδ.le) hd12 (show 0 ≤ ε/4 by positivity)
      rw [←pow_two,←Real.rpow_two,←Real.rpow_mul hδ.le] at H
      exact (by simpa only [show (2:ℝ)*(ε/4)=ε/2 by ring] using H)
    · exact Real.rpow_nonneg hδ.le _
    · exact Real.rpow_nonneg hd'.le _
  have hK1:1/4+K ≤ 2*K:=by linarith
  have hMass:(δ^(-t)/(4*X)+1)*X ≤ 2*K*δ^(-t):=by
    calc
      _=δ^(-t)/4+X:=by field_simp [hX.ne'] <;> ring
      _ ≤ δ^(-t)/4+K*δ^(-t):=add_le_add_right hXK _
      _=(1/4+K)*δ^(-t):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg hδ.le _)
  have hLeft:c*δ^(-m+ε/2)*M ≤ 49*(c*(δ/2)^(-m+ε/4)*M'):=by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hPow hc.le) hMM' hM.le (by positivity)).trans_eq (by ring)
  have hRight:49*(121*(δ^(-t)/(4*X)+1)*T)*X ≤ (121*98)*δ^(-η)*δ^(-t)*T:=by
    calc
      _=(121*49)*((δ^(-t)/(4*X)+1)*X)*T:=by ring
      _ ≤ (121*49)*(2*K*δ^(-t))*T:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num)) hT
      _ ≤ (121*49)*(2*δ^(-η)*δ^(-t))*T:=by gcongr
      _=_:=by ring
  have hAll:(c*δ^(-m+ε/2)*M)*X ≤ (121*98)*δ^(-η)*δ^(-t)*T:=
    ((mul_le_mul_of_nonneg_right hLeft hX.le).trans (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left hBound (by norm_num)) hX.le)).trans hRight
  have hD:0 < (121*98)*δ^(-η)*δ^(-t):=mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos hδ _)
  have hF:c/(121*98)*δ^(t-m+ε/2+η)*M*X ≤ T:=by
    apply (mul_le_mul_iff_of_pos_right hD).1
    calc
      _=(c*δ^(-m+ε/2)*M)*X:=by
        rw [show (c/(121*98)*δ^(t-m+ε/2+η)*M*X)*((121*98)*δ^(-η)*δ^(-t))=
          c*M*X*(δ^(t-m+ε/2+η)*δ^(-η)*δ^(-t)) by ring,←Real.rpow_add hδ,←Real.rpow_add hδ,
          show t-m+ε/2+η+-η+-t = -m+ε/2 by ring]
        ring
      _ ≤ _:=hAll.trans_eq (by ring)
  refine (le_trans ?_ hF)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (by positivity)) hM.le) hX.le

end
end R532.OS29
