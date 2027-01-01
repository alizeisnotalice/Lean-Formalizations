module
public import R587.ActualGapShellBound
@[expose] public section
noncomputable section
namespace R587
open scoped BigOperators ENNReal Topology
open Set

theorem inv_square_step (m:ℕ)(hm:2 ≤ m):
    1/(m:ℝ)^2≤1/((m-1:ℕ):ℝ)-1/(m:ℝ):=by
  have hp:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hp':0<((m-1:ℕ):ℝ):=by exact_mod_cast (show 0 < m - 1 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at hp' ⊢
  field_simp [hp.ne',hp'.ne']
  nlinarith

/-- Finite telescoping on integer shells, with a genuine uniform tail
constant independent of the terminal truncation. -/
theorem inv_square_tail_finite (N:ℕ)(hN:0 < N)(M:ℕ):
    (∑ m∈Finset.range M,if N < m then (1:ℝ)/(m:ℝ)^2 else 0)≤
      1/(N:ℝ)-1/((max N (M-1):ℕ):ℝ):=by
  induction M with
  | zero=>simp
  | succ M ih=>
    rw [Finset.sum_range_succ]
    by_cases h:N < M
    · rw [if_pos h]
      have hh:=inv_square_step M (by omega)
      rw [Nat.max_eq_right (by omega : N ≤ M-1)] at ih
      rw [Nat.succ_sub_one,Nat.max_eq_right h.le]
      linarith
    · rw [if_neg h,add_zero]
      rw [Nat.max_eq_left (by omega : M-1 ≤ N)] at ih
      simpa [Nat.max_eq_left (by omega : M ≤ N)] using ih

theorem inv_square_tail_sum (N:ℕ)(hN:0 < N):
    (∑' m:ℕ,if N < m then (1:ℝ)/(m:ℝ)^2 else 0)≤1/(N:ℝ):=by
  apply Real.tsum_le_of_sum_range_le (fun m=>by split <;> positivity)
  intro M
  exact (inv_square_tail_finite N hN M).trans (sub_le_self _ (by positivity))

theorem groupColumn_square_summable (x:GroupHilbert FreeRankTwo):
    Summable (fun g:FreeRankTwo=>‖x g‖^2):=by
  have H:Summable (fun g:FreeRankTwo=>‖x g‖^(2:ℝ≥0∞).toReal):=(lp.memℓp x).summable (by norm_num)
  simpa [Real.rpow_natCast] using H

theorem groupColumn_square_sum (x:GroupHilbert FreeRankTwo):
    (∑' g:FreeRankTwo,‖x g‖^2)=‖x‖^2:=by
  have H:=lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) x
  simpa [Real.rpow_natCast] using H.symm

theorem groupColumn_tail_fiber (x:GroupHilbert FreeRankTwo)(N:ℕ):
    (∑' g:FreeRankTwo,if N < g.norm then ‖x g‖^2 else 0)=
      ∑' m:ℕ,if N < m then ∑g∈wordShell m,‖x g‖^2 else 0:=by
  let f:FreeRankTwo→ℝ:=fun g=>if N < g.norm then ‖x g‖^2 else 0
  have hf:Summable f:=(groupColumn_square_summable x).of_nonneg_of_le
    (fun g=>by dsimp [f];split <;> positivity)
    (fun g=>by dsimp [f];split <;> simp)
  let e:=Equiv.sigmaFiberEquiv (FreeGroup.norm : FreeRankTwo→ℕ)
  have hs : Summable (fun a=>f (e a)):=e.summable_iff.mpr hf
  change ∑' g,f g = _
  rw [←e.tsum_eq f,hs.tsum_sigma' (fun m=>hf.comp_injective Subtype.val_injective)]
  apply tsum_congr
  intro m
  have he:FreeGroup.norm ⁻¹' ({m}:Set ℕ)=(wordShell m:Set FreeRankTwo):=by
    ext g
    simp [mem_wordShell]
  change (∑' g:(FreeGroup.norm : FreeRankTwo→ℕ) ⁻¹' ({m}:Set ℕ), f g.val)=_
  rw [he]
  change (∑' g:wordShell m, f g.val)=_
  rw [Finset.tsum_subtype]
  by_cases h:N < m
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro g hg
    simp [f,(mem_wordShell _ _).mp hg,h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g hg
    simp [f,(mem_wordShell _ _).mp hg,h]

/-- True countable length-tail estimate from the full radial measure.
No finite-support approximation of Q is used. -/
theorem gapWordLength_tail {a:ℝ}(ha:a∈Icc 0 Real.pi)(Q:GPPWOp)
    (hQ:∀x,Filter.Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos a) n x) Filter.atTop (𝓝 (Q x)))
    (N:ℕ)(hN:0 < N):
    (∑' g:FreeRankTwo,if N < g.norm then ‖(Q deltaIdentity) g‖^2 else 0)≤
      (144/Real.pi)^2*a^2/N:=by
  rw [groupColumn_tail_fiber]
  let K:ℝ:=(144/Real.pi)^2*a^2
  have hK:0≤K:=by dsimp [K]; positivity
  have hf:Summable (fun m:ℕ=>if N < m then (1:ℝ)/(m:ℝ)^2 else 0):=
    summable_of_sum_range_le (fun m=>by split <;> positivity)
      (fun M=>(inv_square_tail_finite N hN M).trans (sub_le_self _ (by positivity)))
  have hg:Summable (fun m:ℕ=>K*(if N < m then (1:ℝ)/(m:ℝ)^2 else 0)):=hf.mul_left K
  have hc:∀m:ℕ,(if N < m then ∑g∈wordShell m,‖(Q deltaIdentity) g‖^2 else 0)≤
      K*(if N < m then (1:ℝ)/(m:ℝ)^2 else 0):=by
    intro m
    by_cases h:N < m
    · rw [if_pos h,if_pos h]
      exact (gapShell_square_bound ha Q hQ _ (by omega)).trans_eq (by dsimp [K];ring)
    · simp [h]
  have hnon:∀m:ℕ,0≤(if N < m then ∑g∈wordShell m,‖(Q deltaIdentity) g‖^2 else 0):=by
    intro m
    split <;> positivity
  have hf':Summable (fun m:ℕ=>if N < m then ∑g∈wordShell m,‖(Q deltaIdentity) g‖^2 else 0):=
    hg.of_nonneg_of_le hnon hc
  calc
    _≤∑' m:ℕ,K*(if N < m then (1:ℝ)/(m:ℝ)^2 else 0):=hf'.tsum_le_tsum hc hg
    _=K*(∑' m:ℕ,if N < m then (1:ℝ)/(m:ℝ)^2 else 0):=tsum_mul_left
    _≤K*(1/(N:ℝ)):=mul_le_mul_of_nonneg_left (inv_square_tail_sum N hN) hK
    _=_:=by dsimp [K];ring

end R587
