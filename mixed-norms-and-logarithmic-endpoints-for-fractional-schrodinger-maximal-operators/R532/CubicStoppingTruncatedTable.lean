module
public import R532.CubicStoppingPhysicalTerminal

@[expose] public section
namespace R532
open Filter Set Finset
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 6000000

theorem cubicTable_truncated_depth {N₀:ℝ}(hN₀:Real.exp 1≤N₀){D:ℕ}(hD:16≤D):
    ∃c>0,∀ᶠ M:ℝ in atTop,∃n:ℕ,0<n∧c*Real.log (Real.log M)≤n∧2*cubicTableFreq N₀ D n<M:=by
  have hNpos:0<N₀:=(Real.exp_pos _).trans_le hN₀
  have hNlog:1≤Real.log N₀:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hN₀
  have hDpos:0<(D:ℝ):=by exact_mod_cast (by omega:0<D)
  have hDlog:0<Real.log D:=Real.log_pos (by exact_mod_cast (by omega:1<D))
  let c:=1/(4*Real.log D)
  have hc:0<c:=by dsimp [c];positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((2*Real.log N₀)^2),
    Real.tendsto_log_atTop.eventually_gt_atTop (2*Real.log 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4*Real.log D)]
    with M hM hMlog hMlog2 hLL
  let x:=Real.log M
  let y:=Real.log x
  have hx:0<x:=Real.log_pos hM
  have hy:0<y:=by change 4*Real.log D≤y at hLL;linarith
  let z:=y/(2*Real.log D)
  let n:=⌊z⌋₊
  have hz:0≤z:=by dsimp [z];positivity
  have hZ:2≤z:=(le_div_iff₀ (by positivity)).mpr (by dsimp [y,x] at *;linarith)
  have hnU:(n:ℝ)≤z:=Nat.floor_le hz
  have hnL:z<(n:ℝ)+1:=Nat.lt_floor_add_one z
  have hn:0<n:=by
    by_contra h
    have HH:n=0:=by omega
    rw [HH] at hnL;norm_num at hnL;linarith
  have hnRate:c*y≤(n:ℝ):=by
    have H:c*y=z/2:=by dsimp [c,z];ring
    rw [H];linarith
  have hPow:(D:ℝ)^n≤Real.sqrt x:=by
    have HD:0<(D:ℝ)^n:=by positivity
    have hE:(D:ℝ)^n=Real.exp ((n:ℝ)*Real.log D):=by rw [←Real.log_pow,Real.exp_log HD]
    rw [hE,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    have H:(n:ℝ)*(2*Real.log D)≤y:=(le_div_iff₀ (by positivity)).mp hnU
    dsimp [y] at *
    linarith
  have hxS:2*Real.log N₀≤Real.sqrt x:=(Real.le_sqrt (by linarith) hx.le).mpr hMlog
  have hNlogU:Real.log (cubicTableFreq N₀ D n)≤x/2:=by
    rw [cubicTableFreq_log hNpos]
    have H:=mul_le_mul_of_nonneg_right hPow (by linarith : 0≤Real.log N₀)
    have hS:=mul_le_mul_of_nonneg_left hxS (Real.sqrt_nonneg x)
    nlinarith [Real.sq_sqrt hx.le]
  refine ⟨n,hn,hnRate,?_⟩
  have hProd:0<2*cubicTableFreq N₀ D n:=by unfold cubicTableFreq;positivity
  apply (Real.log_lt_log_iff hProd (by linarith)).mp
  rw [Real.log_mul (by norm_num) (by unfold cubicTableFreq;positivity)]
  change 2*Real.log 2<x at hMlog2
  change Real.log 2+Real.log (cubicTableFreq N₀ D n)<x
  linarith

end
end R532
