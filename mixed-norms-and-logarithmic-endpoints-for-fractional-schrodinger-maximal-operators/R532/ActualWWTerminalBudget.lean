module
public import R532.ActualWWPrimitiveBudget

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

theorem ww_actual_terminal_sparse_budget {d dOrig J C K M e ζ s₀ γ ηg base:ℝ}
    (hd:0 < d)(hdOrig:0 < dOrig)(hdOrig1:dOrig ≤ 1)(hdle:d ≤ dOrig)
    (hJ:1 ≤ J)(hJd:J ≤ d^(-ζ))(hC:1 ≤ C)(hCJ:C ≤ J)(h12:(12:ℝ) ≤ J)
    (hK:1 ≤ K)(hK':K ≤ J*dOrig^(-γ))(hγ:0 ≤ γ)(hηg:0 ≤ ηg)
    (hM:0 ≤ M)(hMu:M ≤ d^(-ζ-s₀))
    (hb:0 ≤ base)(hb1:base ≤ 1)
    (hLoss:4*ζ+γ+ηg+(ζ+s₀)/2 ≤ e):
    (J*base*d^e)*(12*C*K/(dOrig^ηg)*Real.sqrt M) ≤ 1:=by
  have hd1:=hdle.trans hdOrig1
  have hK'':K ≤ J*d^(-γ):=hK'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdle (by linarith)) (zero_le_one.trans hJ))
  have hR:(1:ℝ)/(dOrig^ηg) ≤ d^(-ηg):=by
    rw[one_div,←Real.rpow_neg hdOrig.le]
    exact Real.rpow_le_rpow_of_nonpos hd hdle (by linarith)
  have hM':Real.sqrt M ≤ d^((-ζ-s₀)/2):=by
    refine (Real.sqrt_le_sqrt hMu).trans_eq ?_
    rw[Real.sqrt_eq_rpow,←Real.rpow_mul hd.le];congr 1;ring
  calc
    _=(J*base*d^e)*(12*C*K*(1/(dOrig^ηg))*Real.sqrt M):=by ring
    _ ≤ (J*1*d^e)*(J*J*(J*d^(-γ))*d^(-ηg)*d^((-ζ-s₀)/2)):=by gcongr
    _=J^4*(d^e*d^(-γ)*d^(-ηg)*d^((-ζ-s₀)/2)):=by ring
    _ ≤ (d^(-ζ))^4*(d^e*d^(-γ)*d^(-ηg)*d^((-ζ-s₀)/2)):=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hJ) hJd _) (by positivity)
    _=d^(e-(4*ζ+γ+ηg+(ζ+s₀)/2)):=by
      rw[←Real.rpow_natCast,←Real.rpow_mul hd.le]
      repeat rw[←Real.rpow_add hd]
      congr 1;push_cast;ring
    _ ≤ 1:=Real.rpow_le_one hd.le hd1 (by linarith)

theorem ww_actual_terminal_positive_budget {d J L₀ base cT ζ e ε:ℝ}
    (hd:0 < d)(hd1:d ≤ 1)(hJ:1 ≤ J)(hJd:J ≤ d^(-ζ))(hL₀:0 ≤ L₀)(hL₀J:L₀ ≤ J)
    (hb:0 ≤ base)(hbT:base ≤ cT)(hLoss:3*ζ+2*ε ≤ e):
    (J*base*d^e)*L₀^2 ≤ cT*d^(2*ε):=by
  have hcT:0≤cT:=hb.trans hbT
  calc
    _ ≤ (J*cT*d^e)*J^2:=by gcongr
    _=J^3*cT*d^e:=by ring
    _ ≤ (d^(-ζ))^3*cT*d^e:=by gcongr
    _=cT*d^(e-3*ζ):=by
      rw[←Real.rpow_natCast,←Real.rpow_mul hd.le]
      rw[show d^(-ζ*(3:ℕ))*cT*d^e=cT*(d^(-ζ*(3:ℕ))*d^e) by ring,←Real.rpow_add hd]
      congr 2 <;> push_cast <;> ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (hb.trans hbT)

theorem ww_actual_terminal_slope_budget {d α R u J C ηg η₁ ζ a:ℝ}
    (hd:0 < d)(hα:0 < α)(hR:0 < R)(hdα:d ≤ α)(hR1:R ≤ 1)(hd1:d ≤ 1)
    (hu:0 ≤ u)(hu1:u ≤ 1)(hRlo:d^ηg ≤ R)(hη₁:0 ≤ η₁)
    (hJd:J ≤ d^(-ζ))(hC:0 ≤ C)(hCJ:C ≤ J)(hLoss:ζ+η₁+ηg ≤ a):
    C*α^(-η₁)*R^(-u) ≤ d^(-a):=by
  have hR':R^(-u) ≤ d^(-ηg):=by
    calc
      _ ≤ R^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
      _ ≤ (d^ηg)^(-1:ℝ):=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hRlo (by norm_num)
      _=_:=by rw[←Real.rpow_mul hd.le];congr 1;ring
  calc
    _ ≤ d^(-ζ)*d^(-η₁)*d^(-ηg):=
      mul_le_mul (mul_le_mul (hCJ.trans hJd) (Real.rpow_le_rpow_of_nonpos hd hdα (by linarith)) (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hd.le _)) hR' (Real.rpow_nonneg hR.le _) (by positivity)
    _=d^(-(ζ+η₁+ηg)):=by rw[←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)

theorem ww_actual_padded_angle {n w:ℕ}{η₁ η:ℝ}
    (hw:0 < w)(hη₁:0 < η₁)(hη₁1:η₁ ≤ 1/4)(hη:0 < η)
    (hLarge:2*((w:ℝ)+2) ≤ η₁*n)(hLargeC:4*((w:ℝ)+1) ≤ Real.sqrt η*n):
    ∃a:ℕ,w < a ∧ a+2 ≤ n ∧ η₁*n/2 ≤ (a:ℝ)  ∧ 
      (a:ℝ) ≤ η₁*n ∧ 16*delta (n+3) ≤ delta a/2 ∧ 
      ∀j:ℕ,delta j ≤ (delta n)^(Real.sqrt η/2) → w < j:=by
  let a:=⌊η₁*n⌋₊
  have hA:(a:ℝ) ≤ η₁*n:=Nat.floor_le (by positivity)
  have hA':η₁*n < (a:ℝ)+1:=Nat.lt_floor_add_one _
  have ha:w < a:=by exact_mod_cast (by linarith : (w:ℝ) < (a:ℝ))
  have hN:0 < (n:ℝ):=by
    by_contra! hh
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha2:a+2 ≤ n:=by
    have H:η₁*(n:ℝ) ≤ (n:ℝ)/4:=by nlinarith only [mul_le_mul_of_nonneg_right hη₁1 hN.le]
    have H':8 ≤ (n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) w]
    exact_mod_cast (by linarith : (a:ℝ)+2 ≤ n)
  refine ⟨a,ha,ha2,by linarith,hA,?_,?_⟩
  · calc
      _ ≤ 16*delta (a+5):=mul_le_mul_of_nonneg_left (ww_actual_delta_antitone (by omega)) (by norm_num)
      _=_:=by rw[delta_add];norm_num [delta];ring
  · intro j hj
    have HH:=ww_actual_delta_exponent_cross_iff.mp (by simpa only [Real.rpow_one] using hj :
      (delta j)^(1:ℝ) ≤ (delta n)^(Real.sqrt η/2))
    exact_mod_cast (by nlinarith only [HH,hLargeC] : (w:ℝ) < (j:ℝ))

end
end R532.OS29
