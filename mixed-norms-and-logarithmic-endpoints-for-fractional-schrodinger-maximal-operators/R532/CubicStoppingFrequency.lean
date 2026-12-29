module
public import R532.CubicStoppingFinal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Finset Filter
open scoped Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def cubicTableFreq (N₀:ℝ)(D j:ℕ):ℝ:=N₀^(D^j)

theorem cubicTableFreq_succ (N₀:ℝ)(D j:ℕ):cubicTableFreq N₀ D (j+1)=(cubicTableFreq N₀ D j)^D:=by
  unfold cubicTableFreq
  rw [pow_succ,pow_mul]

theorem cubicTableFreq_ge {N₀:ℝ}(hN:1≤N₀){D:ℕ}(hD:1≤D)(j:ℕ):
    N₀≤cubicTableFreq N₀ D j:=by
  unfold cubicTableFreq
  exact le_self_pow₀ hN (by exact pow_ne_zero _ (by omega))

theorem cubicTableFreq_ge_geom {N₀:ℝ}(hN:2≤N₀){D:ℕ}(hD:2≤D)(j:ℕ):
    N₀*2^j≤cubicTableFreq N₀ D j:=by
  induction j with
  |zero=>simp [cubicTableFreq]
  |succ j ih=>
    have h1:2≤cubicTableFreq N₀ D j:=hN.trans (cubicTableFreq_ge (by linarith) (by omega) j)
    rw [cubicTableFreq_succ,pow_succ,←mul_assoc]
    calc
      _ ≤ cubicTableFreq N₀ D j*2:=mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ (cubicTableFreq N₀ D j)^2:=by nlinarith [h1]
      _ ≤ _:=pow_le_pow_right₀ (by linarith) hD

theorem cubicTableFreq_inv_geom {N₀:ℝ}(hN:2≤N₀){D:ℕ}(hD:2≤D)(j:ℕ):
    (cubicTableFreq N₀ D j)⁻¹≤N₀⁻¹*(1/2:ℝ)^j:=by
  have h:=cubicTableFreq_ge_geom hN hD j
  calc
    _ ≤ (N₀*2^j)⁻¹:=(inv_le_inv₀ (by unfold cubicTableFreq; positivity : 0 < cubicTableFreq N₀ D j) (by positivity : 0 < N₀*2^j)).mpr h
    _ = _:=by rw [mul_inv,←inv_pow];norm_num

theorem cubicTableFreq_log {N₀:ℝ}(hN:0<N₀)(D j:ℕ):
    Real.log (cubicTableFreq N₀ D j)=(D:ℝ)^j*Real.log N₀:=by
  simp [cubicTableFreq,Real.log_pow]

theorem cubicTableFreq_tendsto {N₀:ℝ}(hN:2≤N₀){D:ℕ}(hD:2≤D):
    Tendsto (cubicTableFreq N₀ D) atTop atTop:=by
  apply tendsto_atTop_mono (cubicTableFreq_ge_geom hN hD)
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop (by linarith)

theorem cubicTable_exponent_choice {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃D:ℕ,16≤D ∧ 96≤(D:ℝ)*α ∧ 16≤(D:ℝ)*(1-α):=by
  obtain ⟨D,hD⟩:=exists_nat_ge (max 16 (max (96/α) (16/(1-α))))
  refine ⟨D,by exact_mod_cast (le_max_left (16:ℝ) _).trans hD,?_,?_⟩
  · exact (div_le_iff₀ hα).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  · exact (div_le_iff₀ (by linarith:0<1-α)).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))

theorem cubicTable_eventual_small {C p ε:ℝ}(hp:p<0)(hε:0<ε):
    ∀ᶠ x:ℝ in atTop,C*x^p≤ε:=by
  have H:= (tendsto_rpow_neg_atTop (show 0 < -p by linarith)).const_mul C
  rw [neg_neg,mul_zero] at H
  exact (H.eventually (Iio_mem_nhds hε)).mono (fun x hx=>hx.le)

theorem cubicTable_pair_pow {x:ℝ}(hx:1≤x)(D:ℕ)(p q:ℝ)(h:p+(D:ℝ)*q≤0):
    x^p*(x^D)^q≤1:=by
  rw [←Real.rpow_natCast_mul (by positivity:x≥0),←Real.rpow_add (by positivity:0<x)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx h

theorem cubicTable_pair_pow_le {x:ℝ}(hx:1≤x)(D:ℕ)(p q u:ℝ)(h:p+(D:ℝ)*q≤u):
    x^p*(x^D)^q≤x^u:=by
  rw [←Real.rpow_natCast_mul (by positivity:x≥0),←Real.rpow_add (by positivity:0<x)]
  exact Real.rpow_le_rpow_of_exponent_le hx h

end
end R532
