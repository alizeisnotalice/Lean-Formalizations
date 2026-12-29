module
public import R532.CubicStoppingFrequency

@[expose] public section
namespace R532
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 9000000

def cubicTableR (α a N:ℝ):ℝ:=a^(2/3:ℝ)*N^(2*α/3-1)
def cubicTableV (α N:ℝ):ℝ:=α*N^(α-1)
def cubicTableDelay (α a Kt N:ℝ):ℝ:=Kt*a^(2/3:ℝ)*N^(-α/3)
def cubicTableWidth (N:ℝ):ℝ:=N^(-3:ℝ)

theorem cubic_table_decay_controls {α a Kt x:ℝ}{D:ℕ}
    (hα:0<α)(hα1:α<1)(ha:0<a)(hKt:0<Kt)(hx:1≤x)
    (hDα:96≤(D:ℝ)*α)(hD1:16≤(D:ℝ)*(1-α))(hD:16≤D):
    let y:=x^D
    cubicTableR α a y ≤ a^(2/3:ℝ)*x^(-16:ℝ) ∧
    cubicTableV α y ≤ α*x^(-16:ℝ) ∧
    cubicTableDelay α a Kt y ≤ Kt*a^(2/3:ℝ)*x^(-32:ℝ) ∧
    cubicTableWidth y ≤ x^(-32:ℝ) ∧
    x^2*cubicTableDelay α a Kt y*y^(α/12) ≤ Kt*a^(2/3:ℝ)*x^(-22:ℝ) ∧
    x^2*cubicTableWidth y*y^(α/12) ≤ x^(-22:ℝ):=by
  intro y
  have hx0:0<x:=by linarith
  have hy:1≤y:=one_le_pow₀ hx
  have hy0:0<y:=by linarith
  have hDc:16≤(D:ℝ):=by exact_mod_cast hD
  have hR:(D:ℝ)*(2*α/3-1)≤ -16:=by nlinarith [mul_nonneg (show 0≤(D:ℝ) by positivity) hα.le]
  have hV:(D:ℝ)*(α-1)≤ -16:=by linarith
  have hDelay:(D:ℝ)*(-α/3)≤ -32:=by linarith
  have hWidth:(D:ℝ)*(-3)≤ -32:=by linarith
  have hPair:(D:ℝ)*(-α/3+α/12)+2≤ -22:=by linarith
  have hPairWidth:(D:ℝ)*(-3+α/12)+2≤ -22:=by nlinarith [mul_nonneg (show 0≤(D:ℝ) by positivity) (show 0≤1-α by linarith)]
  unfold cubicTableR cubicTableV cubicTableDelay cubicTableWidth y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←Real.rpow_natCast_mul hx0.le];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hR) (by positivity)
  · rw [←Real.rpow_natCast_mul hx0.le];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hV) hα.le
  · rw [←Real.rpow_natCast_mul hx0.le];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hDelay) (by positivity)
  · rw [←Real.rpow_natCast_mul hx0.le];exact Real.rpow_le_rpow_of_exponent_le hx hWidth
  · rw [show x^2*(Kt*a^(2/3:ℝ)*(x^D)^(-α/3))*(x^D)^(α/12)=Kt*a^(2/3:ℝ)*(x^(2:ℕ)*((x^D)^(-α/3)*(x^D)^(α/12))) by ring,
      ←Real.rpow_add (pow_pos hx0 _),←Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (cubicTable_pair_pow_le hx D 2 (-α/3+α/12) (-22) (by linarith)) (by positivity)
  · rw [mul_assoc,←Real.rpow_add (pow_pos hx0 _),←Real.rpow_natCast]
    exact cubicTable_pair_pow_le hx D 2 (-3+α/12) (-22) (by linarith)

theorem cubic_table_local_bound {α a B K Kt η:ℝ}
    (hα:0<α)(hα1:α<1)(ha:0<a)(hB:0<B)(hK:1≤K)(hKt:0<Kt)(hη:0<η)
    (D:ℕ)(hDα:96≤(D:ℝ)*α)(hD1:16≤(D:ℝ)*(1-α))(hD:16≤D)
    (w:ℝ→ℝ)(hw:∀ᶠ y:ℝ in atTop,1≤w y ∧ w y≤y^(α/24)):
    ∀ᶠ x:ℝ in atTop,let y:=x^D;let r:=cubicTableR α a y;let v:=cubicTableV α y
      let ε:=cubicTableDelay α a Kt y;let c:ℝ:=(w y)⁻¹^2
      2≤x ∧ 1≤w y ∧ x*8≤y ∧ r≤19*a*v ∧ cubicTableWidth y≤r ∧
      cubicTableWidth x≤1/(4*K*x) ∧
      ε+cubicTableWidth y≤a/(8*x) ∧
      (2*K*x^2)*(ε+cubicTableWidth y)≤c/8 ∧
      (K*y^2)*(2*cubicTableWidth y)≤c/8 ∧
      (4*B/cubicTableWidth x)*(20*a*v+r)≤η/(4*x) ∧
      (K/w y)/(1+(1/(4*K*x))/r)≤1/x:=by
  have hK0:0<K:=zero_lt_one.trans_le hK
  let A:=a^(2/3:ℝ)
  have hA:0<A:=by unfold A;positivity
  have hDP:0<D:=by omega
  have htD:Tendsto (fun x:ℝ=>x^D) atTop atTop:=by simpa using (tendsto_const_mul_pow_atTop (c:=(1:ℝ)) (n:=D) hDP.ne' (by norm_num))
  -- Uniform small coefficients in the previous frequency; the chosen D
  -- makes every relevant residual exponent strictly negative.
  filter_upwards [eventually_ge_atTop (2:ℝ),hw,
    htD.eventually hw,cubicTable_eventual_small (C:=A) (p:= -32) (ε:=19*a*α) (by norm_num) (by positivity),
    cubicTable_eventual_small (C:=1) (p:= -2) (ε:=A) (by norm_num) hA,
    cubicTable_eventual_small (C:=4*K) (p:= -2) (ε:=1) (by norm_num) (by norm_num),
    cubicTable_eventual_small (C:=Kt*A+1) (p:= -31) (ε:=a/8) (by norm_num) (by positivity),
    cubicTable_eventual_small (C:=2*K*(Kt*A+1)) (p:= -22) (ε:=1/8) (by norm_num) (by norm_num),
    cubicTable_eventual_small (C:=2*K) (p:=-(1-α/12)) (ε:=1/8) (by linarith) (by norm_num),
    cubicTable_eventual_small (C:=4*B*(20*a*α+A)) (p:= -12) (ε:=η/4) (by norm_num) (by positivity),
    cubicTable_eventual_small (C:=4*K^2*A) (p:= -14) (ε:=1) (by norm_num) (by norm_num)] with x hx _ hwy hSep hWidth hPrev hDelay hErr hErr2 hLoss hTail
  dsimp only
  let y:=x^D
  have hx1:1≤x:=by linarith
  have hx0:0<x:=by linarith
  have hy0:0<y:=by dsimp [y];positivity
  have hyx:x≤y:=le_self_pow₀ hx1 hDP.ne'
  have hy1:1≤y:=hx1.trans hyx
  have hw1:1≤w y:=hwy.1
  have hwpos:0<w y:=zero_lt_one.trans_le hw1
  have hC:y^(-α/12)≤(w y)⁻¹^2:=by
    rw [show -α/12=-(α/24)*2 by ring,Real.rpow_mul hy0.le,Real.rpow_neg hy0.le,Real.rpow_ofNat]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.rpow_nonneg hy0.le _)) ((inv_le_inv₀ (Real.rpow_pos_of_pos hy0 (α/24)) hwpos).mpr hwy.2) 2
  obtain ⟨hr,hv,hε,hW,hP,hPW⟩:=cubic_table_decay_controls hα hα1 ha hKt hx1 hDα hD1 hD
  change cubicTableR α a y≤A*x^(-16:ℝ) at hr
  have hrp:0<cubicTableR α a y:=by unfold cubicTableR;positivity
  have hvp:0<cubicTableV α y:=by unfold cubicTableV;positivity
  have hEp:0<cubicTableDelay α a Kt y:=by unfold cubicTableDelay;positivity
  have hWpx:0<cubicTableWidth x:=by unfold cubicTableWidth;positivity
  have hWpy:0<cubicTableWidth y:=by unfold cubicTableWidth;positivity
  refine ⟨hx,hw1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hX:x^4≤y:=pow_le_pow_right₀ hx1 (by omega)
    nlinarith [mul_nonneg (show 0≤x-2 by linarith) (show 0≤x*(x^2+2*x+4) by positivity)]
  · unfold cubicTableR cubicTableV
    -- divide out the common positive y^(α−1)
    have hEq:A*y^(2*α/3-1)=A*(y^(-α/3)*y^(α-1)):=by rw [←Real.rpow_add hy0];congr 2;ring
    rw [hEq]
    have hYP:y^(-α/3)≤x^(-32:ℝ):=by
      dsimp [y];rw [←Real.rpow_natCast_mul hx0.le];exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hYP hA.le).trans hSep) (Real.rpow_nonneg hy0.le (α-1))).trans_eq (by dsimp [y];ring)
  · unfold cubicTableWidth cubicTableR
    have HY:y^(-2:ℝ)≤x^(-2:ℝ):=Real.rpow_le_rpow_of_nonpos hx0 hyx (by norm_num)
    have H:y^(-2-2*α/3)≤A:=(Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)).trans (HY.trans (by simpa using hWidth))
    have HH:=mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hy0.le (2*α/3-1))
    rwa [←Real.rpow_add hy0,show -2-2*α/3+(2*α/3-1)= -3 by ring] at HH
  · unfold cubicTableWidth
    apply (le_div_iff₀ (by positivity:0<4*K*x)).mpr
    rw [show x^(-3:ℝ)*(4*K*x)=4*K*(x^(-3:ℝ)*x^(1:ℝ)) by rw [Real.rpow_one];ring,←Real.rpow_add hx0,show (-3:ℝ)+1= -2 by norm_num]
    exact hPrev
  · have H:cubicTableDelay α a Kt y+cubicTableWidth y≤(Kt*A+1)*x^(-32:ℝ):=by dsimp [A] at *;linarith
    apply (le_div_iff₀ (by positivity:0<8*x)).mpr
    calc
      _ ≤ ((Kt*A+1)*x^(-32:ℝ))*(8*x):=mul_le_mul_of_nonneg_right H (by positivity)
      _=8*((Kt*A+1)*x^(-31:ℝ)):=by rw [show (-31:ℝ)= -32+1 by norm_num,Real.rpow_add hx0,Real.rpow_one];ring
      _≤a:=by linarith
  · have H:(2*K*x^2)*(cubicTableDelay α a Kt y+cubicTableWidth y)*y^(α/12)≤(2*K*(Kt*A+1))*x^(-22:ℝ):=by
      have HH:=mul_le_mul_of_nonneg_left (add_le_add hP hPW) (by positivity:0≤2*K)
      dsimp [A] at *;convert HH using 1 <;> ring
    have HH:=H.trans hErr
    have hh:(2*K*x^2)*(cubicTableDelay α a Kt y+cubicTableWidth y)≤y^(-α/12)/8:=by
      have Hdiv:=(le_div_iff₀ (Real.rpow_pos_of_pos hy0 (α/12))).mpr HH
      convert Hdiv using 1
      rw [show -α/12=-(α/12) by ring,Real.rpow_neg hy0.le]
      ring
    exact hh.trans (div_le_div_of_nonneg_right hC (by norm_num))
  · have H:2*K*y^(-1+α/12)≤1/8:=by
      apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hyx (by linarith)) (by positivity:0≤2*K))
      convert hErr2 using 2 <;> ring
    have HH:(K*y^2)*(2*cubicTableWidth y)*y^(α/12)≤1/8:=by
      unfold cubicTableWidth
      rw [show (K*y^2)*(2*y^(-3:ℝ))*y^(α/12)=2*K*((y^2*y^(-3:ℝ))*y^(α/12)) by ring,
        ←Real.rpow_natCast,←Real.rpow_add hy0,←Real.rpow_add hy0]
      convert H using 2 <;> ring
    have hh:(K*y^2)*(2*cubicTableWidth y)≤y^(-α/12)/8:=by
      have Hdiv:=(le_div_iff₀ (Real.rpow_pos_of_pos hy0 (α/12))).mpr HH
      convert Hdiv using 1
      rw [show -α/12=-(α/12) by ring,Real.rpow_neg hy0.le]
      ring
    exact hh.trans (div_le_div_of_nonneg_right hC (by norm_num))
  · have H:20*a*cubicTableV α y+cubicTableR α a y≤(20*a*α+A)*x^(-16:ℝ):=by linarith [mul_le_mul_of_nonneg_left hv (by positivity:0≤20*a)]
    apply (le_div_iff₀ (by positivity:0<4*x)).mpr
    calc
      _ ≤ (4*B/cubicTableWidth x)*((20*a*α+A)*x^(-16:ℝ))*(4*x):=by gcongr
      _ = 4*(4*B*(20*a*α+A)*x^(-12:ℝ)):=by unfold cubicTableWidth;rw [Real.rpow_neg hx0.le,div_inv_eq_mul];rw [show (-12:ℝ)=3+(-16)+1 by norm_num,Real.rpow_add hx0,Real.rpow_add hx0,Real.rpow_one];ring
      _ ≤ η:=by linarith
  · have hW:K/w y≤K:=div_le_self hK0.le hw1
    have H:0<1/(4*K*x)/cubicTableR α a y:=by positivity
    calc
      _ ≤ K/(1+(1/(4*K*x))/cubicTableR α a y):=div_le_div_of_nonneg_right hW (by positivity)
      _ ≤ K/((1/(4*K*x))/cubicTableR α a y):=div_le_div_of_nonneg_left hK0.le H (by linarith)
      _ = 4*K^2*x*cubicTableR α a y:=by field_simp [hx0.ne',hK0.ne',hrp.ne'] <;> ring
      _ ≤ 4*K^2*x*(A*x^(-16:ℝ)):=mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ 1/x:=by
        apply (le_div_iff₀ hx0).mpr
        rw [show (4*K^2*x*(A*x^(-16:ℝ)))*x=4*K^2*A*(x^(-16:ℝ)*x^(2:ℝ)) by rw [Real.rpow_ofNat];ring,
          ←Real.rpow_add hx0]
        convert hTail using 2 <;> norm_num

end
end R532
