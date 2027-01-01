module
public import R604.ActualGroupPreparationReceiver
public import R604.HelperParamPolynomialBudget
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem groupScaleSquared_phi (k N:ℕ):
    groupScaleSquared k N=(ENNReal.ofReal (directionalPhi k N))^2:=by
  unfold groupScaleSquared directionalPhi
  split
  · norm_num
  split
  · rfl
  rename_i h0 h1
  have hk:(2:ℝ)≤k:=by exact_mod_cast (show 2≤k by omega)
  have hExp:0≤((k:ℝ)-1)/(2*(k:ℝ)):=div_nonneg (by linarith) (by positivity)
  rw [←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) hExp,ENNReal.ofReal_natCast,
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  congr 1
  push_cast
  field_simp
  <;> ring

/-- The full original geometric preparation premise is now discharged
by the independently checked explicit polynomial construction. -/
theorem actual_group_all_dimensions (a n s k:ℕ):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound a n s k p C:=by
  apply actual_group_all_dimensions_receiver (k:=k)
  intro m n s hm
  exact ⟨_,_,_,actual_group_preparation_polynomial m n s⟩

theorem actual_group_bound_power (p:ℕ[X])(C:ℝ≥0∞)(hC:C≠⊤):
    ∃M:ℕ,1≤M∧∀D:ℕ,2≤D→C*((p.eval D:ℕ):ℝ≥0∞)≤((M:ℝ≥0∞)*(D:ℝ≥0∞)^M)^2:=by
  obtain ⟨c,hc⟩:=exists_nat_ge C.toReal
  let M:=max 1 (max (c*p.eval 1*2^p.natDegree) p.natDegree)
  have hM:1≤M:=le_max_left _ _
  refine ⟨M,hM,?_⟩
  intro D hD
  have hC':C≤(c:ℝ≥0∞):=by
    rw [←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hc
  have hP:p.eval D≤p.eval 1*(2*D)^p.natDegree:=
    (actual_nat_polynomial_power_bound p D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have H:c*p.eval D≤M*D^M:=by
    calc
      _≤c*(p.eval 1*(2*D)^p.natDegree):=Nat.mul_le_mul_left _ hP
      _=(c*p.eval 1*2^p.natDegree)*D^p.natDegree:=by rw [mul_pow];ring
      _≤_:=Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
  have hh:((c:ℝ≥0∞)*((p.eval D:ℕ):ℝ≥0∞))≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M:=by exact_mod_cast H
  have hPos:1≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M:=by
    simpa only [one_mul] using (mul_le_mul' (show (1:ℝ≥0∞)≤(M:ℝ≥0∞) by exact_mod_cast hM) (show (1:ℝ≥0∞)≤(D:ℝ≥0∞)^M from one_le_pow₀ (by exact_mod_cast (show 1≤D by omega))))
  exact (mul_le_mul' hC' le_rfl).trans (hh.trans (by simpa [pow_two] using le_mul_of_one_le_right' hPos))

/-- Original Theorem 2.1. All independent positive real radii,
arbitrary finite labels (including empty set, repeated and zero
directions), true parameter and joint-vector semialgebraic graphs,
intrinsic dimension at most k, and literal Phi_k(N).
As stated in the paper, ambient label and vector dimensions, s,k
are fixed before D,N, the carrier, finite subset and input. -/
theorem actual_theorem_2_1 (a n s k:ℕ):
    ∃M:ℕ,1≤M∧∀{D N:ℕ},2≤D→1≤N→∀{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)},
      GroupCarrier D k S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→E.card≤N→
      strongOperatorNorm 2 (groupMaximal E V)≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  obtain ⟨p,C,hC,H⟩:=actual_group_all_dimensions a n s k
  obtain ⟨M,hM,HP⟩:=actual_group_bound_power p C hC
  refine ⟨M,hM,?_⟩
  intro D N hD hN S V hS E hE hCard
  apply actual_group_strong_norm_receiver
  intro f
  apply (H hS E hE f).trans
  have hs:=groupScaleSquared_mono_labels k E.card N hCard
  have hC':=HP D hD
  have HH:=mul_le_mul' (mul_le_mul' hC' hs) (le_refl (ENNReal.ofReal ‖f‖^2))
  rw [groupScaleSquared_phi k N] at HH
  simpa only [mul_pow] using HH

/-- Original Proposition 8.2, after the actual common dyadic
sample telescope and complete arbitrary parameter preparation. -/
theorem actual_proposition_8_2 (a n s:ℕ):
    ∃M:ℕ,1≤M∧∀{D N:ℕ},2≤D→1≤N→∀{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)},
      GroupCarrier D 2 S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→E.card≤N→
      strongOperatorNorm 2 (groupMaximal E V)≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal ((N:ℝ)^(1/4:ℝ)):=by
  obtain ⟨M,hM,H⟩:=actual_theorem_2_1 a n s 2
  refine ⟨M,hM,?_⟩
  intro D N hD hN S V hS E hE hCard
  simpa [directionalPhi,show (((2:ℝ)-1)/(2*(2:ℝ)))=1/4 by norm_num] using H hD hN hS E hE hCard

end
end R604
