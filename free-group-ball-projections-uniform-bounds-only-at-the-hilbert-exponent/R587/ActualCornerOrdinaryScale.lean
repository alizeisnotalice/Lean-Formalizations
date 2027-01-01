module
public import R587.ActualCornerOrdinaryPair
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator

theorem cornerOrdinary_scale {C₀:ℝ} (hC₀:0<C₀) (M₀:ℕ) (hM₀:0<M₀)
    {N:ℕ}(hN:C₀*(2*(M₀:ℝ))^8≤N):
    ∃ M:ℕ,M₀≤M∧C₀*(M:ℝ)^8≤N∧
      (N:ℝ)^(1/8:ℝ)/(2*C₀^(1/8:ℝ))≤M:=by
  let x:=((N:ℝ)/C₀)^(1/8:ℝ)
  let M:=⌊x⌋₊
  have hM₀':1≤(M₀:ℝ):=by exact_mod_cast hM₀
  have hx:2*(M₀:ℝ)≤x:=by
    have he:((2*(M₀:ℝ))^8)^(1/8:ℝ)=2*(M₀:ℝ):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity:0≤2*(M₀:ℝ)),
        show ((8:ℕ):ℝ)*(1/8)=1 by norm_num,Real.rpow_one]
    rw [←he]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hC₀).mpr (by linarith)) (by norm_num)
  have hx₂:2≤x:=by linarith
  have hM':M₀≤M:=Nat.le_floor (by linarith)
  have hMx:(M:ℝ)≤x:=Nat.floor_le (by linarith)
  have hM2:x/2≤M:=by
    have H:=Nat.lt_floor_add_one x
    change x<(M:ℝ)+1 at H
    linarith
  have hx8:x^8=(N:ℝ)/C₀:=by
    dsimp [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity:0≤(N:ℝ)/C₀),
      show (1/8:ℝ)*((8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  refine ⟨M,hM',?_,?_⟩
  · have H:=pow_le_pow_left₀ (Nat.cast_nonneg M) hMx 8
    rw [hx8] at H
    linarith [(le_div_iff₀ hC₀).mp H]
  · have H:=Real.div_rpow (Nat.cast_nonneg N) hC₀.le (1/8:ℝ)
    dsimp [x] at hM2
    rw [H] at hM2
    have he:(N:ℝ)^(1/8:ℝ)/(2*C₀^(1/8:ℝ))=(N:ℝ)^(1/8:ℝ)/C₀^(1/8:ℝ)/2:=by
      field_simp [show C₀^(1/8:ℝ)≠0 by positivity]
    rw [he]
    exact hM2

/-- The original ordinary rank-two lower growth estimate for every
sufficiently large integer ball radius, Proposition 9.1. -/
theorem actual_corner_ordinary_proposition9_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃ c:ℝ,0<c∧∃ N₀:ℕ,∀ N≥N₀,
      c*(N:ℝ)^((1/2-1/p)/8)≤ballOrdinaryNorm 2 N p:=by
  obtain ⟨c,C₀,hc,hC₀,M₀,hM₀,H⟩:=actual_corner_ordinary_witness hp hp4
  let g:=1/2-1/p
  have hg:0≤g:=by
    unfold g
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith:0<p)).mpr (by linarith)
  let d:=2*C₀^(1/8:ℝ)
  have hd:0<d:=by unfold d;positivity
  let N₀:=⌈C₀*(2*(M₀:ℝ))^8⌉₊
  refine ⟨c/d^g,by positivity,N₀,?_⟩
  intro N hN
  have hN': C₀*(2*(M₀:ℝ))^8≤N:= (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  obtain ⟨M,hM,hNM,hNM'⟩:=cornerOrdinary_scale hC₀ M₀ hM₀ hN'
  apply le_csInf ⟨_,actual_ballOrdinaryBounds_nonempty 2 N (by linarith:1<p)⟩
  intro C hC
  have HL:=H M hM N hNM C hC
  have Hpow:=Real.rpow_le_rpow (show 0≤(N:ℝ)^(1/8:ℝ)/d by positivity) hNM' hg
  rw [Real.div_rpow (by positivity) hd.le,←Real.rpow_mul (Nat.cast_nonneg N),mul_comm (1/8:ℝ)] at Hpow
  have he:(c/d^g)*(N:ℝ)^((1/2-1/p)/8)=c*((N:ℝ)^(g*(1/8))/d^g):=by
    change c/d^g*(N:ℝ)^(g/8)=_
    rw [show g/8=g*(1/8) by ring]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left Hpow hc.le).trans HL

end PaperGenerator
end R587
