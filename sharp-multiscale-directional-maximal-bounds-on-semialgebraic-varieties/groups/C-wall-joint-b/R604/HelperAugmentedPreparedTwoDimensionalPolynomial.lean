module
public import R604.HelperAugmentedPreparedTwoDimensionalSquare
public import R604.ActualPreparedTwoDimensionalPolynomial
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def augmentedPrepared2TotalPoly (n s q:ℕ)(b:Fin (s+q)→ℕ)(Q:ℕ[X])(Mi Mt Md:ℕ):ℕ[X]:=
  (samplingAnalyticPoly 1 n (s+q) b Q)^Mi*(augmentedDyadicCurveCostPoly n s q b)*(augmentedCanonicalSampleGroupCountPoly 1 n s q 1 b)
  +(samplingAnalyticPoly 1 n (s+q) b Q)^Mt
  +(samplingAnalyticPoly 1 n (s+q) b Q)^Md*(augmentedDyadicCurveCostPoly n s q b)*(1+augmentedDyadicMomentCostPoly n s q b)

theorem augmented_prepared2_total_poly_majorant {n s q E:ℕ}{α:Type*}
    (P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])(Mi Mt Md:ℕ)(Ci Ct Cd:ℝ≥0∞):
    let c:=ENNReal.ofReal (samplingAnalyticConstant 1 n (s+q) P.b)
    let C:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
    augmentedPrepared2InitialCost (s:=s) (q:=q) P Q Mi Ci+augmentedPrepared2TerminalCost (s:=s) (q:=q) P Q Mt Ct+augmentedPrepared2DifferenceCost (s:=s) (q:=q) P Q Md Cd≤
      C*(((augmentedPrepared2TotalPoly n s q P.b Q Mi Mt Md).eval E:ℕ):ℝ≥0∞):=by
  dsimp only
  let c:=ENNReal.ofReal (samplingAnalyticConstant 1 n (s+q) P.b)
  let C:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
  let a:ℝ≥0∞:=((samplingAnalyticPoly 1 n (s+q) P.b Q).eval E:ℕ)
  let p:ℝ≥0∞:=((augmentedDyadicCurveCostPoly n s q P.b).eval E:ℕ)
  let j0:ℝ≥0∞:=((augmentedCanonicalSampleGroupCountPoly 1 n s q 1 P.b).eval E:ℕ)
  let r:ℝ≥0∞:=((augmentedDyadicMomentCostPoly n s q P.b).eval E:ℕ)
  have hB:ENNReal.ofReal (samplingAnalyticBudget 1 n (s+q) P.b Q E)=c*a:=by
    unfold samplingAnalyticBudget c a
    rw [ENNReal.ofReal_mul ((samplingAnalyticConstant_ge_one 1 n (s+q) P.b).trans' zero_le_one),ENNReal.ofReal_natCast]
  have hCi:Ci*c^Mi≤C:=le_self_add.trans le_self_add
  have hCt:Ct*c^Mt≤C:=le_add_self.trans le_self_add
  have hCd:Cd*c^Md≤C:=le_add_self
  have h₀:augmentedPrepared2InitialCost (s:=s) (q:=q) P Q Mi Ci≤C*(a^Mi*p*j0):=by
    unfold augmentedPrepared2InitialCost
    rw [hB,mul_pow]
    change Ci*(c^Mi*a^Mi)*p*j0≤_
    exact (by rw [←mul_assoc,←mul_assoc,←mul_assoc]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hCi le_rfl) le_rfl) le_rfl |>.trans_eq (by ring))
  have h₁:augmentedPrepared2TerminalCost (s:=s) (q:=q) P Q Mt Ct≤C*a^Mt:=by
    unfold augmentedPrepared2TerminalCost
    rw [hB,mul_pow,←mul_assoc]
    exact mul_le_mul' hCt le_rfl
  have h₂:augmentedPrepared2DifferenceCost (s:=s) (q:=q) P Q Md Cd≤C*(a^Md*p*(1+r)):=by
    unfold augmentedPrepared2DifferenceCost
    rw [hB,mul_pow]
    change Cd*(c^Md*a^Md)*p*r^(3/4:ℝ)≤_
    rw [←mul_assoc,←mul_assoc,←mul_assoc]
    exact (mul_le_mul' (mul_le_mul' (mul_le_mul' hCd le_rfl) le_rfl)
      (ennreal_rpow_le_one_add (by norm_num:0≤(3/4:ℝ)) (by norm_num))).trans_eq (by ring)
  apply (add_le_add (add_le_add h₀ h₁) h₂).trans_eq
  unfold augmentedPrepared2TotalPoly
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  change C*(a^Mi*p*j0)+C*a^Mt+C*(a^Md*p*(1+r))=C*(a^Mi*p*j0+a^Mt+a^Md*p*(1+r))
  ring

/-- The true prepared two-dimensional estimate with a fixed explicit
polynomial in complexity and the sharp N^(1/4) norm exponent. -/
theorem actual_augmented_prepared_twoDimensional_polynomial (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(b:Fin (s+q)→ℕ)(Q:ℕ[X]):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        C*((p.eval E:ℕ):ℝ≥0∞)*(ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨Mi,Mt,Md,Ci,Ct,Cd,hCi,hCt,hCd,H⟩:=actual_augmented_prepared_twoDimensional_square n s q Ψ hΨ
  let c:=ENNReal.ofReal (samplingAnalyticConstant 1 (n+1) (s+q) b)
  let C':ℝ≥0∞:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
  refine ⟨augmentedPrepared2TotalPoly (n+1) s q b Q Mi Mt Md,31^2*C',by dsimp [C',c];finiteness,?_⟩
  intro E α _ P hb hQ hN f
  have H':=augmented_prepared2_total_poly_majorant (s:=s) (q:=q) P Q Mi Mt Md Ci Ct Cd
  rw [hb] at H'
  apply (H P Q hQ hN f).trans
  exact (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl H') le_rfl) le_rfl).trans_eq (by dsimp [C',c];ring)

end
end R604
