module
public import R604.ActualParameterizedThomGraph

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def realSignCode (x:ℝ):ℕ:=if x<0 then 0 else if 0<x then 2 else 1

theorem realSignCode_eq_iff (x y:ℝ):realSignCode x=realSignCode y↔sameRealSign x y:=by
  rcases lt_trichotomy x 0 with hX|rfl|hX <;>
    rcases lt_trichotomy y 0 with hY|rfl|hY <;>
    simp_all [realSignCode,sameRealSign,not_lt_of_gt]

theorem realSignCode_monotone:Monotone realSignCode:=by
  intro x y hxy
  unfold realSignCode
  split_ifs <;> first | omega | linarith

theorem actual_thom_separated_order {D j:ℕ}{p:Polynomial ℝ}
    (hD:p.natDegree≤D)(hj:j<D){x y:ℝ}(hxy:x<y)
    (hHigher:∀ (i:ℕ), j < i → i ≤ D → sameRealSign ((Polynomial.derivative^[i] p).eval x)
      ((Polynomial.derivative^[i] p).eval y))
    (hDiff:¬sameRealSign ((Polynomial.derivative^[j] p).eval x)
      ((Polynomial.derivative^[j] p).eval y)):
    let q:=Polynomial.derivative^[j] p
    (0<q.derivative.eval x ∧ realSignCode (q.eval x)<realSignCode (q.eval y))∨
      (q.derivative.eval x<0 ∧ realSignCode (q.eval y)<realSignCode (q.eval x)):=by
  dsimp
  let q:=Polynomial.derivative^[j] p
  let d:=D-(j+1)
  have hDer: q.derivative=Polynomial.derivative^[j+1] p:=by
    rw [Function.iterate_succ_apply']
  have hDeg:q.derivative.natDegree≤d:=by
    rw [hDer]
    exact (Polynomial.natDegree_iterate_derivative p (j+1)).trans (Nat.sub_le_sub_right hD _)
  have hSign:∀i≤d,sameRealSign ((Polynomial.derivative^[i] q.derivative).eval x)
      ((Polynomial.derivative^[i] q.derivative).eval y):=by
    intro i hi
    rw [hDer,←Function.iterate_add_apply]
    exact hHigher _ (by omega) (by omega)
  have hSame:=actual_polynomial_thom_sign_segment d q.derivative hDeg hxy.le hSign
  have hNE:realSignCode (q.eval x)≠realSignCode (q.eval y):=
    fun h=>hDiff ((realSignCode_eq_iff _ _).mp h)
  have hU:0≤q.derivative.eval x→MonotoneOn q.eval (Icc x y):=by
    intro hp
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) q.continuous.continuousOn
      q.differentiable.differentiableOn
    intro u hu
    rw [q.deriv]
    exact le_of_not_gt (fun H=>hp.not_gt ((hSame u (interior_subset hu)).1.mpr H))
  have hV:q.derivative.eval x≤0→AntitoneOn q.eval (Icc x y):=by
    intro hn
    apply antitoneOn_of_deriv_nonpos (convex_Icc x y) q.continuous.continuousOn
      q.differentiable.differentiableOn
    intro u hu
    rw [q.deriv]
    exact le_of_not_gt (fun H=>hn.not_gt ((hSame u (interior_subset hu)).2.mpr H))
  have hx:x∈Icc x y:=⟨le_rfl,hxy.le⟩
  have hy:y∈Icc x y:=⟨hxy.le,le_rfl⟩
  rcases lt_trichotomy (q.derivative.eval x) 0 with hn|h0|hp
  · right
    exact ⟨hn,lt_of_le_of_ne (realSignCode_monotone (hV hn.le hx hy hxy.le)) hNE.symm⟩
  · have H: q.eval x=q.eval y:=le_antisymm (hU h0.ge hx hy hxy.le) (hV h0.le hx hy hxy.le)
    exact (hNE (congrArg realSignCode H)).elim
  · left
    exact ⟨hp,lt_of_le_of_ne (realSignCode_monotone (hU hp.le hx hy hxy.le)) hNE⟩

/-- Two distinct ordered real roots of any nonzero polynomial
admit a largest differing derivative sign index; their order is
determined solely by this first differing code and its next common
derivative sign, including multiple roots. -/
theorem actual_thom_ordered_roots {D:ℕ}{p:Polynomial ℝ}
    (hp:p≠0)(hD:p.natDegree≤D){x y:ℝ}(hxy:x<y)(hx:p.eval x=0)(hy:p.eval y=0):
    ∃j:ℕ,0<j ∧ j<D ∧
      (∀ (i:ℕ), j < i → i ≤ D → sameRealSign ((Polynomial.derivative^[i] p).eval x)
        ((Polynomial.derivative^[i] p).eval y))∧
      let q:=Polynomial.derivative^[j] p
      (0<q.derivative.eval x ∧ realSignCode (q.eval x)<realSignCode (q.eval y))∨
        (q.derivative.eval x<0 ∧ realSignCode (q.eval y)<realSignCode (q.eval x)):=by
  classical
  let T:=(Finset.range (D+1)).filter fun j=>
    ¬sameRealSign ((Polynomial.derivative^[j] p).eval x) ((Polynomial.derivative^[j] p).eval y)
  have hT:T.Nonempty:=by
    by_contra h
    have hS:∀i≤D,sameRealSign ((Polynomial.derivative^[i] p).eval x)
        ((Polynomial.derivative^[i] p).eval y):=by
      intro i hi
      by_contra hN
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hN⟩⟩
    exact hxy.ne (actual_polynomial_thom_root_unique hp hD hx hy hS)
  let j:=T.max' hT
  obtain ⟨hjD,hDiff⟩:=Finset.mem_filter.mp (Finset.max'_mem T hT)
  change ¬sameRealSign ((Polynomial.derivative^[j] p).eval x) ((Polynomial.derivative^[j] p).eval y) at hDiff
  have hjle:j≤D:=Nat.le_of_lt_succ (Finset.mem_range.mp hjD)
  have hTop:sameRealSign ((Polynomial.derivative^[D] p).eval x)
      ((Polynomial.derivative^[D] p).eval y):=by
    have hDeg:(Polynomial.derivative^[D] p).natDegree=0:=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative p D).trans (by omega))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hDeg]
    simp only [Polynomial.eval_C]
    exact sameRealSign_refl _
  have hjlt:j<D:=lt_of_le_of_ne hjle (fun he=>hDiff (by rw [he];exact hTop))
  have hjpos:0<j:=by
    by_contra! H
    have hj:j=0:=Nat.eq_zero_of_le_zero H
    apply hDiff
    rw [hj,Function.iterate_zero_apply,hx,hy]
    exact sameRealSign_refl 0
  have hHigher:∀ (i:ℕ), j < i → i ≤ D → sameRealSign ((Polynomial.derivative^[i] p).eval x)
      ((Polynomial.derivative^[i] p).eval y):=by
    intro i hi hID
    by_contra h
    exact hi.not_ge (Finset.le_max' T i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hID),h⟩))
  exact ⟨j,hjpos,hjlt,hHigher,actual_thom_separated_order hD hjlt hxy hHigher hDiff⟩

end
end R604
