module
public import R532.ActualOSWConcentratedLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswScale_rpow_tendsto {η:ℝ}(hη:0<η):
    Tendsto (fun n:ℕ=>(rwScale 2 n)^η) atTop (𝓝 0):=by
  simp_rw [oswScale_geo_rpow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem oswScale_poly_tendsto {η:ℝ}(hη:0<η):
    Tendsto (fun n:ℕ=>((n:ℝ)+3)^2*(rwScale 2 n)^η) atTop (𝓝 0):=by
  let q:ℝ:=(2:ℝ)^(-η)
  have hq:0 ≤ q:=Real.rpow_nonneg (by norm_num) _
  have hq1:q<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2:=tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq1
  have h1:=tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq1
  have h0:=tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  have H:Tendsto (fun n:ℕ=>(n:ℝ)^2*q^n + 6*((n:ℝ)^1*q^n)+9*q^n) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using (h2.add (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul h0)
  apply H.congr'
  exact Eventually.of_forall (fun n=>by change _=((n:ℝ)+3)^2*(rwScale 2 n)^η;rw [oswScale_geo_rpow];change _=((n:ℝ)+3)^2*q^n;ring)

theorem oswAnnular_schedule (n:ℕ){R:ℝ}(hR:rwScale 2 n ≤ R)(hR1:R ≤ 1/12):
    ∃M:ℕ,0<M ∧ M ≤ n+3 ∧ 6*R ≤ (2:ℝ)^M*rwScale 2 n ∧
      ∀j<M,(2:ℝ)^j*rwScale 2 n<6*R:=by
  let δ:=rwScale 2 n
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hN:δ*(2:ℝ)^n=1:=by exact_mod_cast rwScale_total_width (show 1 ≤ (2:ℕ) by norm_num) n
  have hEx:∃M:ℕ,6*R ≤ (2:ℝ)^M*δ:=by
    refine ⟨n+3,?_⟩
    rw [pow_add]
    norm_num
    nlinarith only [hR1,hN]
  let M:=Nat.find hEx
  have hM:6*R ≤ (2:ℝ)^M*δ:=Nat.find_spec hEx
  have hM0:0<M:=by
    by_contra! h
    have h0:M=0:=by omega
    rw [h0,pow_zero,one_mul] at hM
    linarith
  have hMN:M ≤ n+3:=Nat.find_min' hEx (by rw [pow_add];norm_num;nlinarith only [hR1,hN])
  exact ⟨M,hM0,hMN,hM,fun j hj=>lt_of_not_ge (Nat.find_min hEx hj)⟩

end
end R532
