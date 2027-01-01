module
public import R604.ActualConflictSecondMoment

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflict_rpow_scale (b:ℝ)(hb:0<b)(r:ℕ)(hr:0<r):
    let m:ℝ≥0∞:=((r-r/2+1:ℕ):ℝ≥0∞)
    m^(-b)≤(2:ℝ≥0∞)^b*(r:ℝ≥0∞)^(-b):=by
  dsimp
  let m:ℝ≥0∞:=((r-r/2+1:ℕ):ℝ≥0∞)
  let R:ℝ≥0∞:=(r:ℕ)
  have hm:m≠0:=by dsimp [m];positivity
  have hmTop:m≠⊤:=by dsimp [m];finiteness
  have hR:R≠0:=by dsimp [R];exact_mod_cast hr.ne'
  have hRT:R≠⊤:=by dsimp [R];finiteness
  have h2:R≤2*m:=by
    dsimp [R,m]
    exact_mod_cast (show r≤2*(r-r/2+1) by omega)
  have hp:=ENNReal.rpow_le_rpow h2 hb.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hb.le] at hp
  have hInv:=ENNReal.inv_le_inv.mpr hp
  rw [ENNReal.mul_inv (Or.inr (ENNReal.rpow_lt_top_of_nonneg hb.le hmTop).ne) (Or.inl (ENNReal.rpow_lt_top_of_nonneg hb.le (by norm_num : (2:ℝ≥0∞)≠⊤)).ne),←ENNReal.rpow_neg,←ENNReal.rpow_neg] at hInv
  have H:=mul_le_mul' (a:=(2:ℝ≥0∞)^b) le_rfl hInv
  have H0:(2:ℝ≥0∞)^b*(2:ℝ≥0∞)^(-b)=1:=by rw [←ENNReal.rpow_add _ _ (by norm_num) (by norm_num),add_neg_cancel,ENNReal.rpow_zero]
  rw [←mul_assoc,H0,one_mul] at H
  rw [←ENNReal.rpow_neg] at H
  exact H

theorem conflict_first_scalar_scale (B P r:ℕ)(hr:2≤r)(b:ℝ)(hb:0<b):
    (conflictSegmentCountBound B P (r/2):ℝ≥0∞)*((r-r/2+1:ℕ):ℝ≥0∞)^(-b)≤
      (conflictSegmentCountBound B P 1:ℝ≥0∞)*(2:ℝ≥0∞)^b*(r:ℝ≥0∞)^(2-b):=by
  have H0:conflictSegmentCountBound B P (r/2)≤conflictSegmentCountBound B P 1*r^2:=
    (conflictSegmentCountBound_quadratic B P (r/2)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have H:(conflictSegmentCountBound B P (r/2):ℝ≥0∞)≤(conflictSegmentCountBound B P 1:ℝ≥0∞)*(r:ℝ≥0∞)^2:=by exact_mod_cast H0
  apply (mul_le_mul' H (conflict_rpow_scale b hb r (by omega))).trans_eq
  have h:(r:ℝ≥0∞)^2*(r:ℝ≥0∞)^(-b)=(r:ℝ≥0∞)^(2-b):=by
    rw [sub_eq_add_neg,ENNReal.rpow_add _ _ (by positivity) (by finiteness)]
    norm_num
  rw [mul_assoc (conflictSegmentCountBound B P 1:ℝ≥0∞),←mul_assoc ((r:ℝ≥0∞)^2),mul_comm ((r:ℝ≥0∞)^2),mul_assoc,h,←mul_assoc]

/-- Uniform first conflict moment in the original r^(2-b) scaling,
with polynomial deterministic marker-change prefactor. -/
theorem actual_finite_mark_conflict_moment_power (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{β:Type*}{Ω:Type*}{κ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
      [MeasurableSpace κ][LinearOrder κ] {B L P:ℕ}(D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
      (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
      (hR:1≤Fintype.card β)(hBudget:∀H:Finset β,∀x:H→Ω,D.ChangeBudget H x L P),
      (∫⁻x:β→Ω,∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val),(μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c))^b
        ∂Measure.pi (fun _=>μ))≤
          (conflictSegmentCountBound B P 1:ℝ≥0∞)*C*(Fintype.card β:ℝ≥0∞)^(2-b):=by
  obtain ⟨C,hC,H⟩:=actual_finite_mark_conflict_moment b hb
  let C':ℝ≥0∞:=C*2^b+16^(b+2)
  refine ⟨C',by dsimp [C'];finiteness,?_⟩
  intro β Ω κ _ _ _ _ _ B L P D μ _ hEx hKey hLt hEq hR hBudget
  let r:=Fintype.card β
  let Q:=conflictSegmentCountBound B P 1
  by_cases h:r≥16
  · apply (H D μ hEx hKey hLt hEq h (hBudget)).trans
    have HH:=conflict_first_scalar_scale B P r (by omega) b hb
    change (conflictSegmentCountBound B P (r/2):ℝ≥0∞)*C*((r-r/2+1:ℕ):ℝ≥0∞)^(-b)≤(Q:ℝ≥0∞)*C'*(r:ℝ≥0∞)^(2-b)
    calc
      _=C*((conflictSegmentCountBound B P (r/2):ℝ≥0∞)*((r-r/2+1:ℕ):ℝ≥0∞)^(-b)):=by ac_rfl
      _≤C*((Q:ℝ≥0∞)*2^b*(r:ℝ≥0∞)^(2-b)):=mul_le_mul' le_rfl HH
      _=(Q:ℝ≥0∞)*(C*2^b)*(r:ℝ≥0∞)^(2-b):=by ac_rfl
      _≤_:=mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
  · have Hr:r<16:=lt_of_not_ge h
    have hr1:1≤r:=hR
    have hRPos:(r:ℝ≥0∞)≠0:=by exact_mod_cast (by omega: r≠0)
    have hRT:(r:ℝ≥0∞)≠⊤:=by finiteness
    have hCount:∀x:β→Ω,(D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val)).card≤Q*(1+r)^2:=by
      intro x
      have H0:=D.actual_count (L:=L) Finset.univ (fun i=>x i.val) (hBudget Finset.univ (fun i=>x i.val))
      simp only [Finset.card_univ] at H0
      exact H0.trans (conflictSegmentCountBound_quadratic B P r)
    have hP:∀x:β→Ω,∀c:MarkSegmentName β L B,μ (D.conflictSet Finset.univ (fun i=>x i.val) c)≤1:=
      fun x c=>by simpa using measure_mono (μ:=μ) (Set.subset_univ (D.conflictSet Finset.univ (fun i=>x i.val) c))
    have hInt:∀x:β→Ω,(∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val),
        (μ (D.conflictSet Finset.univ (fun i=>x i.val) c))^b)≤(Q:ℝ≥0∞)*(1+(r:ℝ≥0∞))^2:=by
      intro x
      calc
        _≤∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val),(1:ℝ≥0∞):=
          Finset.sum_le_sum (fun c _=>by simpa using ENNReal.rpow_le_rpow (hP x c) hb.le)
        _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hCount x
    apply (lintegral_mono hInt).trans
    rw [lintegral_const,measure_univ,mul_one]
    have hUp:(1+(r:ℝ≥0∞))^2≤(16:ℝ≥0∞)^2:=pow_le_pow_left' (by exact_mod_cast (show 1+r≤16 by omega)) _
    have hRpow:(16:ℝ≥0∞)^b*(r:ℝ≥0∞)^(-b)≥1:=by
      have hp':(r:ℝ≥0∞)^b≤(16:ℝ≥0∞)^b:=ENNReal.rpow_le_rpow (by exact_mod_cast Hr.le) hb.le
      have H':=(mul_le_mul' hp' (le_rfl:(r:ℝ≥0∞)^(-b)≤_))
      rw [←ENNReal.rpow_add _ _ hRPos hRT,add_neg_cancel,ENNReal.rpow_zero] at H'
      exact H'
    have hRtwo:1≤(r:ℝ≥0∞)^2:=one_le_pow₀ (by exact_mod_cast hr1)
    have HB:(16:ℝ≥0∞)^2≤(16:ℝ≥0∞)^(b+2)*(r:ℝ≥0∞)^(2-b):=by
      rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num),sub_eq_add_neg,ENNReal.rpow_add _ _ hRPos hRT]
      have h16:(16:ℝ≥0∞)^ (2:ℝ)=(16:ℝ≥0∞)^(2:ℕ):=by exact_mod_cast ENNReal.rpow_natCast (16:ℝ≥0∞) 2
      have hr2:(r:ℝ≥0∞)^ (2:ℝ)=(r:ℝ≥0∞)^(2:ℕ):=by exact_mod_cast ENNReal.rpow_natCast (r:ℝ≥0∞) 2
      rw [h16,hr2]
      calc
        _≤(16:ℝ≥0∞)^2*(1*((r:ℝ≥0∞)^2)):=by
          rw [one_mul];exact le_mul_of_one_le_right' hRtwo
        _≤(16:ℝ≥0∞)^2*((16:ℝ≥0∞)^b*(r:ℝ≥0∞)^(-b)*((r:ℝ≥0∞)^2)):=mul_le_mul' le_rfl (mul_le_mul' hRpow le_rfl)
        _=_:=by ac_rfl
    exact (mul_le_mul' le_rfl (hUp.trans HB)).trans (by rw [←mul_assoc];exact mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl)

end
end R604
