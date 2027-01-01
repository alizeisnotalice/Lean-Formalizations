module
public import R604.ActualPreparedCurveBound
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem curveClog_log_bound (N:ℕ):
    (Nat.clog 2 N:ℝ)+1≤(3/Real.log 2)*Real.log (2+N):=by
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hNlog:Real.log 2≤Real.log (2+(N:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  by_cases hN:N≤1
  · rw [Nat.clog_of_right_le_one hN]
    push_cast
    rw [show 3/Real.log 2*Real.log (2+N)=3*Real.log (2+N)/Real.log 2 by ring]
    apply (le_div_iff₀ hLog).mpr
    nlinarith
  · have hN':1<N:=by omega
    have hh:0<Nat.clog 2 N:=Nat.clog_pos (by norm_num) hN'
    have H:=Nat.pow_pred_clog_lt_self 2 hN'
    have H':(2:ℝ)^(Nat.clog 2 N-1)<(N:ℝ):=by exact_mod_cast H
    have Hlog:=Real.log_lt_log (by positivity) H'
    rw [Real.log_pow,Nat.cast_sub (by omega : 1≤Nat.clog 2 N)] at Hlog
    push_cast at Hlog
    have hL:Real.log (N:ℝ)≤Real.log (2+N):=Real.log_le_log (by exact_mod_cast (show 0<N by omega)) (by linarith)
    have h:=show ((Nat.clog 2 N:ℝ)+1)*Real.log 2≤3*Real.log (2+N) by nlinarith
    calc
      _≤(3*Real.log (2+N))/Real.log 2:=(le_div_iff₀ hLog).mpr h
      _=_:=by ring

/-- Literal prepared one-dimensional group bound with logarithmic
growth for every finite subset. The global semialgebraic preparation
theorem is not presumed here. -/
theorem actual_prepared_curve_log_square (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{a c:ℝ}(D:Fin s→FiberChainData (n+1) a c) (hac:a<c)
      (E:Finset ℝ) (hE:∀t∈E,t∈Ioo a c) (f:AmbientL2 (n+1)),
    (∫⁻x,(groupMaximal E (curveDirections D) f x)^2∂volume)≤
      C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_prepared_curve_hard_tree n s (n+1)
  let W:ℝ:=3/Real.log 2
  have hW:0<W:=div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨C*(ENNReal.ofReal W)^2,by finiteness,fun {a c} D hac E hE f=>?_⟩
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
  have h:=H D hac (fun i=>(D i).length_lt_dim hac) t ht hT (Nat.clog 2 E.card) (Nat.le_pow_clog (by norm_num) _) f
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
