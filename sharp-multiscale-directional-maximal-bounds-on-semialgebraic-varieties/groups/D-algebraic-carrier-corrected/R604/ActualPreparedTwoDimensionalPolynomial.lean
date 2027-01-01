module
public import R604.ActualPreparedTwoDimensionalHard
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem ennreal_rpow_le_one_add {x:ℝ≥0∞}{u:ℝ}(hu:0≤u)(hu':u≤1):x^u≤1+x:=by
  rcases le_total x 1 with h|h
  · exact ((ENNReal.rpow_le_rpow h hu).trans_eq (ENNReal.one_rpow _)).trans le_self_add
  · exact ((ENNReal.rpow_le_rpow_of_exponent_le h hu').trans_eq (ENNReal.rpow_one _)).trans le_add_self

def prepared2TotalPoly (n s:ℕ)(b:Fin s→ℕ)(Q:ℕ[X])(Mi Mt Md:ℕ):ℕ[X]:=
  (samplingAnalyticPoly 1 n s b Q)^Mi*(dyadicCurveCostPoly n s b)*(canonicalSampleGroupCountPoly 1 n s 1 b)
  +(samplingAnalyticPoly 1 n s b Q)^Mt
  +(samplingAnalyticPoly 1 n s b Q)^Md*(dyadicCurveCostPoly n s b)*(1+dyadicMomentCostPoly n s b)

theorem prepared2_total_poly_majorant {n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell 1 n s E α)(Q:ℕ[X])(Mi Mt Md:ℕ)(Ci Ct Cd:ℝ≥0∞):
    let c:=ENNReal.ofReal (samplingAnalyticConstant 1 n s P.b)
    let C:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
    prepared2InitialCost P Q Mi Ci+prepared2TerminalCost P Q Mt Ct+prepared2DifferenceCost P Q Md Cd≤
      C*(((prepared2TotalPoly n s P.b Q Mi Mt Md).eval E:ℕ):ℝ≥0∞):=by
  dsimp only
  let c:=ENNReal.ofReal (samplingAnalyticConstant 1 n s P.b)
  let C:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
  let a:ℝ≥0∞:=((samplingAnalyticPoly 1 n s P.b Q).eval E:ℕ)
  let p:ℝ≥0∞:=((dyadicCurveCostPoly n s P.b).eval E:ℕ)
  let q:ℝ≥0∞:=((canonicalSampleGroupCountPoly 1 n s 1 P.b).eval E:ℕ)
  let r:ℝ≥0∞:=((dyadicMomentCostPoly n s P.b).eval E:ℕ)
  have hB:ENNReal.ofReal (samplingAnalyticBudget 1 n s P.b Q E)=c*a:=by
    unfold samplingAnalyticBudget c a
    rw [ENNReal.ofReal_mul ((samplingAnalyticConstant_ge_one 1 n s P.b).trans' zero_le_one),ENNReal.ofReal_natCast]
  have hCi:Ci*c^Mi≤C:=le_self_add.trans le_self_add
  have hCt:Ct*c^Mt≤C:=le_add_self.trans le_self_add
  have hCd:Cd*c^Md≤C:=le_add_self
  have h₀:prepared2InitialCost P Q Mi Ci≤C*(a^Mi*p*q):=by
    unfold prepared2InitialCost
    rw [hB,mul_pow]
    change Ci*(c^Mi*a^Mi)*p*q≤_
    exact (by rw [←mul_assoc,←mul_assoc,←mul_assoc]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hCi le_rfl) le_rfl) le_rfl |>.trans_eq (by ring))
  have h₁:prepared2TerminalCost P Q Mt Ct≤C*a^Mt:=by
    unfold prepared2TerminalCost
    rw [hB,mul_pow,←mul_assoc]
    exact mul_le_mul' hCt le_rfl
  have h₂:prepared2DifferenceCost P Q Md Cd≤C*(a^Md*p*(1+r)):=by
    unfold prepared2DifferenceCost
    rw [hB,mul_pow]
    change Cd*(c^Md*a^Md)*p*r^(3/4:ℝ)≤_
    rw [←mul_assoc,←mul_assoc,←mul_assoc]
    exact (mul_le_mul' (mul_le_mul' (mul_le_mul' hCd le_rfl) le_rfl)
      (ennreal_rpow_le_one_add (by norm_num:0≤(3/4:ℝ)) (by norm_num))).trans_eq (by ring)
  apply (add_le_add (add_le_add h₀ h₁) h₂).trans_eq
  unfold prepared2TotalPoly
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  change C*(a^Mi*p*q)+C*a^Mt+C*(a^Md*p*(1+r))=C*(a^Mi*p*q+a^Mt+a^Md*p*(1+r))
  ring

/-- The true prepared two-dimensional estimate with a fixed explicit
polynomial in complexity and the sharp N^(1/4) norm exponent. -/
theorem actual_prepared_twoDimensional_polynomial (n s:ℕ)(b:Fin s→ℕ)(Q:ℕ[X]):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*((p.eval E:ℕ):ℝ≥0∞)*(ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨Mi,Mt,Md,Ci,Ct,Cd,C,hCi,hCt,hCd,hC,H⟩:=actual_prepared_twoDimensional_hard n s
  let c:=ENNReal.ofReal (samplingAnalyticConstant 1 (n+1) s b)
  let C':ℝ≥0∞:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
  refine ⟨prepared2TotalPoly (n+1) s b Q Mi Mt Md,C*C',by dsimp [C',c];finiteness,?_⟩
  intro E α _ P hb hQ hN f
  have H':=prepared2_total_poly_majorant P Q Mi Mt Md Ci Ct Cd
  rw [hb] at H'
  apply (H P Q hQ hN f).trans
  exact (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl H') le_rfl) le_rfl).trans_eq (by dsimp [C',c];ring)

end
end R604
