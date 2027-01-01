module
public import R604.HelperAugmentedPrepared2SquareClass
public import R604.HelperAugmentedPreparedTwoDimensionalPolynomial
public import R604.ActualPreparedTwoDimensionalPolynomial
public import R604.ActualBranchCountPowerForm

@[expose] public section
namespace R604
open Set MeasureTheory Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The true prepared two-dimensional estimate with a fixed explicit
polynomial in complexity and the sharp N^(1/4) norm exponent. -/
theorem actual_augmented_prepared_twoDimensional_polynomial_class (n s q:ℕ)(b:Fin (s+q)→ℕ)(Q:ℕ[X]):
    ∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→(hΨ:JointPsiUnitSupport Ψ)→jointPsiDerivativeClass Ψ L M→∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P0*((p.eval E:ℕ):ℝ≥0∞)*(ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨Mi,Mt,Md,L,Pi,Pt,Pd,Ci,Ct,Cd,hCi,hCt,hCd,H⟩:=actual_augmented_prepared_twoDimensional_square_class n s q
  let c:=ENNReal.ofReal (samplingAnalyticConstant 1 (n+1) (s+q) b)
  let C':ℝ≥0∞:=Ci*c^Mi+Ct*c^Mt+Cd*c^Md
  refine ⟨L,max (max Pi Pt) Pd,augmentedPrepared2TotalPoly (n+1) s q b Q Mi Mt Md,31^2*C',by dsimp [C',c];finiteness,?_⟩
  intro Ψ M hM hΨ hMD E α _ P hb hQ hN f
  let A:=ENNReal.ofReal (M+1)
  have hA:1≤A:=by simpa [A] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  let p0:=max (max Pi Pt) Pd
  have hPi:A^Pi≤A^p0:=pow_le_pow_right' hA ((le_max_left Pi Pt).trans (le_max_left _ _))
  have hPt:A^Pt≤A^p0:=pow_le_pow_right' hA ((le_max_right Pi Pt).trans (le_max_left _ _))
  have hPd:A^Pd≤A^p0:=pow_le_pow_right' hA (le_max_right _ _)
  have H':=augmented_prepared2_total_poly_majorant (s:=s) (q:=q) P Q Mi Mt Md (Ci*A^Pi) (Ct*A^Pt) (Cd*A^Pd)
  rw [hb] at H'
  apply (H Ψ M hM hΨ hMD P Q hQ hN f).trans
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl H') le_rfl) le_rfl).trans
  have hSum:Ci*A^Pi*c^Mi+Ct*A^Pt*c^Mt+Cd*A^Pd*c^Md≤C'*A^p0:=by
    apply (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hPi) le_rfl)
      (mul_le_mul' (mul_le_mul' le_rfl hPt) le_rfl)) (mul_le_mul' (mul_le_mul' le_rfl hPd) le_rfl)).trans_eq
    unfold C'
    ring
  let B:ℝ≥0∞:=((augmentedPrepared2TotalPoly (n+1) s q b Q Mi Mt Md).eval E:ℕ)
  let R:ℝ≥0∞:=(ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ)))^2*ENNReal.ofReal ‖f‖^2
  change 31^2*((Ci*A^Pi*c^Mi+Ct*A^Pt*c^Mt+Cd*A^Pd*c^Md)*B)*_ * _ ≤ _
  calc
    _ = 31^2*(Ci*A^Pi*c^Mi+Ct*A^Pt*c^Mt+Cd*A^Pd*c^Md)*B*R := by unfold R;ring
    _ ≤ 31^2*(C'*A^p0)*B*R := mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl _) hSum) le_rfl) le_rfl
    _ = _ := by unfold B R A p0;ring

end
end R604
