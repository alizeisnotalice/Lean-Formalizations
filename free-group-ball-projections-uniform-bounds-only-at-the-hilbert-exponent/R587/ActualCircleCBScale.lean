module
public import R587.ActualCircleCBTest
@[expose] public section
noncomputable section
namespace R587

theorem circleCB_scale {N:ℕ}(hN:1600000≤N):
    ∃M:ℕ,0<M∧200000*M^3≤N∧(N:ℝ)^(1/3:ℝ)/(2*(200000:ℝ)^(1/3:ℝ))≤M:=by
  let x:=((N:ℝ)/200000)^(1/3:ℝ)
  let M:=⌊x⌋₊
  have hN':(1600000:ℝ)≤N:=by exact_mod_cast hN
  have hx:2≤x:=by
    have he:((2:ℝ)^3)^(1/3:ℝ)=2:=by rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,Real.rpow_one]
    rw [←he]
    exact Real.rpow_le_rpow (by positivity) (by norm_num;linarith) (by norm_num)
  have hM:0<M:=by
    apply Nat.floor_pos.mpr
    exact (by norm_num: (1:ℝ)≤2).trans hx
  have hMx:(M:ℝ)≤x:=Nat.floor_le (by linarith)
  have hM2:x/2≤M:=by
    have H:=Nat.lt_floor_add_one x
    change x<(M:ℝ)+1 at H
    linarith
  have hx3:x^3=(N:ℝ)/200000:=by
    dsimp [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤(N:ℝ)/200000),show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  refine ⟨M,hM,?_,?_⟩
  · have H:=pow_le_pow_left₀ (Nat.cast_nonneg M) hMx 3
    rw [hx3] at H
    have H':200000*(M:ℝ)^3≤N:=by linarith
    exact_mod_cast H'
  · have H:=Real.div_rpow (Nat.cast_nonneg N) (by norm_num:0≤(200000:ℝ)) (1/3:ℝ)
    dsimp [x] at hM2
    rw [H] at hM2
    have he:(N:ℝ)^(1/3:ℝ)/(2*(200000:ℝ)^(1/3:ℝ))=(N:ℝ)^(1/3:ℝ)/(200000:ℝ)^(1/3:ℝ)/2:=by
      field_simp [show (200000:ℝ)^(1/3:ℝ)≠0 by positivity]
    rw [he]
    exact hM2

theorem actual_circle_CB_all_N_lower {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∀N:ℕ,1600000≤N→∀C∈ballAmplifiedBounds 2 N p,
      c*(N:ℝ)^((1/2-1/p)/3)≤C:=by
  obtain ⟨c,hc,H⟩:=actual_circle_CB_test_lower hp hp4
  let g:=1/2-1/p
  have hg:0≤g:=by
    unfold g
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith:0<p)).mpr (by linarith)
  let d:ℝ:=2*(200000:ℝ)^(1/3:ℝ)
  have hd:0<d:=by unfold d;positivity
  refine ⟨c/d^g,by positivity,?_⟩
  intro N hN C hC
  obtain ⟨M,hM,hNM,hNM'⟩:=circleCB_scale hN
  have HL:=H M hM N hNM C hC
  have Hpow:=Real.rpow_le_rpow (show 0≤(N:ℝ)^(1/3:ℝ)/d by positivity) hNM' hg
  rw [Real.div_rpow (by positivity) hd.le,←Real.rpow_mul (Nat.cast_nonneg N),mul_comm (1/3:ℝ)] at Hpow
  have he: (c/d^g)*(N:ℝ)^((1/2-1/p)/3)=c*((N:ℝ)^(g*(1/3))/d^g):=by
    change c/d^g*(N:ℝ)^(g/3)=_
    rw [show g/3=g*(1/3) by ring]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left Hpow hc.le).trans HL

end R587
