module
public import R532.ActualWWUniformLeafCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem ww_natLog_real_bound {M:ℕ}(hM:0<M):
    (Nat.log 2 M:ℝ)≤Real.log M/Real.log 2:=by
  have hL:0<Real.log 2:=Real.log_pos (by norm_num)
  apply (le_div_iff₀ hL).2
  have hP:(2:ℝ)^(Nat.log 2 M)≤(M:ℝ):=by
    exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  have H:=Real.log_le_log (by positivity) hP
  rw [Real.log_pow] at H
  simpa only [mul_comm] using H

theorem ww_uniform_branching_subpower {ε:ℝ}(hε:0<ε):
    ∃M₀:ℕ,1≤M₀∧∀M≥M₀,(2*(Nat.log 2 M+1):ℝ)≤(M:ℝ)^ε:=by
  have hOne:Tendsto (fun x:ℝ=>1/x^ε) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hε)
  have hLog:Tendsto (fun x:ℝ=>Real.log x/x^ε) atTop (𝓝 0):=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have H:Tendsto (fun x:ℝ=>2*(Real.log x/Real.log 2+1)/x^ε) atTop (𝓝 0):=by
    have H':Tendsto (fun x:ℝ=>2*((Real.log x/x^ε)/Real.log 2+1/x^ε)) atTop (𝓝 0):=by
      convert ((hLog.div_const (Real.log 2)).add hOne).const_mul (2:ℝ) using 1 <;> simp
    apply H'.congr
    intro x;ring
  obtain ⟨R,hR⟩:=eventually_atTop.1 (H.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  obtain ⟨M₀,hM₀⟩:=exists_nat_gt (max R 1)
  refine ⟨M₀,?_,?_⟩
  · exact_mod_cast (show (1:ℝ)≤(M₀:ℝ) from (le_max_right _ _).trans hM₀.le)
  · intro M hM
    have hMreal:(M₀:ℝ)≤M:=by exact_mod_cast hM
    have hMR:R≤(M:ℝ):=(le_max_left _ _).trans (hM₀.le.trans hMreal)
    have hMpos:0<(M:ℝ):=by linarith [(le_max_right R (1:ℝ)),hM₀,hMreal]
    have hNat:0<M:=by exact_mod_cast hMpos
    have hActual:= (div_lt_one (Real.rpow_pos_of_pos hMpos ε)).1 (hR _ hMR)
    have hBound:=ww_natLog_real_bound hNat
    nlinarith only [hActual,hBound]

/-- Quantitative subpower loss for exact regular-tree refinement. The
exponent is arbitrary and the result is uniform in the number of
scales and actual initial leaf set. -/
theorem ww_uniform_tree_subpower {ε:ℝ}(hε:0<ε):
    ∃M₀:ℕ,1≤M₀∧∀M≥M₀,∀N:ℕ,∀S:Finset ℕ,
      ∃T⊆S,wwRegularTree M N T ∧
        (S.card:ℝ)≤(M:ℝ)^(ε*(N:ℝ))*(T.card:ℝ):=by
  obtain ⟨M₀,hM₀,hBound⟩:=ww_uniform_branching_subpower hε
  refine ⟨M₀,hM₀,?_⟩
  intro M hM N S
  have hMpos:0<M:=by omega
  obtain ⟨T,hT,hReg,hLoss⟩:=ww_uniform_tree hMpos N S
  refine ⟨T,hT,hReg,?_⟩
  have H:(S.card:ℝ)≤(2*(Nat.log 2 M+1):ℝ)^N*(T.card:ℝ):=by exact_mod_cast hLoss
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (hBound M hM) N

end
end R532
