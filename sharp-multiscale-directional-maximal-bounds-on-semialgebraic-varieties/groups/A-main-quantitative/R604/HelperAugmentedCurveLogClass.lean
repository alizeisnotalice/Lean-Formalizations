module
public import R604.ActualPreparedCurveLog
public import R604.HelperAugmentedCurveTreeClass
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Literal prepared one-dimensional group bound with logarithmic
growth for every finite subset. The global semialgebraic preparation
theorem is not presumed here. -/
theorem actual_prepared_augmented_curve_log_square_class (n s q:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c) (hac:a<c)
      (E:Finset ℝ) (hE:∀t∈E,t∈Ioo a c) (f:AmbientL2 (n+1)),
    (∫⁻x,(augmentedPsiMaxRat Ψ E (curveDirections (augmentedCurveSmooth (q:=q) D)) (curveDirections (augmentedCurveSign (s:=s) D)) f x)^2∂volume)≤
      C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,P,C,hC,H⟩:=actual_prepared_augmented_curve_tree_class n s q (n+1)
  let W:ℝ:=3/Real.log 2
  have hW:0<W:=div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨N,P,C*(ENNReal.ofReal W)^2,by finiteness,fun Ψ M hM hΨ hD {a c} D hac E hE f=>?_⟩
  let t:Fin E.card→ℝ:=fun i=>(E.orderIsoOfFin rfl i).val
  have ht:StrictMono t:=fun i j hij=>(E.orderIsoOfFin rfl).strictMono hij
  have hT:∀i,t i∈Ioo a c:=fun i=>hE _ (E.orderIsoOfFin rfl i).property
  have hImg:Finset.univ.image t=E:=by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
      exact (E.orderIsoOfFin rfl i).property
    · intro hz
      exact Finset.mem_image.mpr ⟨(E.orderIsoOfFin rfl).symm ⟨z,hz⟩,Finset.mem_univ _,
        congrArg Subtype.val ((E.orderIsoOfFin rfl).apply_symm_apply ⟨z,hz⟩)⟩
  have h:=H Ψ M hM hΨ hD D hac (fun i=>(D i).length_lt_dim hac) t ht hT (Nat.clog 2 E.card) (Nat.le_pow_clog (by norm_num) _) f
  rw [hImg] at h
  apply h.trans
  have hL:(((Nat.clog 2 E.card+1:ℕ):ℝ≥0∞))≤ENNReal.ofReal W*ENNReal.ofReal (Real.log (2+E.card)):=by
    have HH:=ENNReal.ofReal_le_ofReal (curveClog_log_bound E.card)
    rw [←Nat.cast_succ,ENNReal.ofReal_natCast,ENNReal.ofReal_mul hW.le] at HH
    exact HH
  apply (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hL 2)) le_rfl).trans_eq
  rw [mul_pow]
  ac_rfl

end
end R604
