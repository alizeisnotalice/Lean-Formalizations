module
public import R604.ActualUniformRootRoster
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
namespace R604
open Polynomial
noncomputable section

theorem splitLastPolynomial_rotate {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):
    splitLastPolynomial p=MvPolynomial.finSuccEquiv ℝ n
      (MvPolynomial.rename (finRotate (n+1)) p):=by
  let f:MvPolynomial (Fin (n+1)) ℝ→+*ParameterPolynomial n:=
    (MvPolynomial.finSuccEquiv ℝ n).toRingHom.comp
      (MvPolynomial.rename (finRotate (n+1))).toRingHom
  have he:splitLastPolynomial=f:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [splitLastPolynomial,f,MvPolynomial.finSuccEquiv_apply]
    · intro i
      induction i using Fin.lastCases with
      | last=>
        change splitLastPolynomial (.X (Fin.last n))=MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.rename (finRotate (n+1)) (.X (Fin.last n)))
        rw [MvPolynomial.rename_X,finRotate_last,MvPolynomial.finSuccEquiv_X_zero]
        simp [splitLastPolynomial,show Fin.last n=Fin.natAdd n (0:Fin 1) from rfl]
      | cast i=>
        have hi:finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
        change splitLastPolynomial (.X i.castSucc)=MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.rename (finRotate (n+1)) (.X i.castSucc))
        rw [MvPolynomial.rename_X,hi,MvPolynomial.finSuccEquiv_X_succ]
        simp [splitLastPolynomial,show i.castSucc=Fin.castAdd 1 i from rfl]
  exact congrArg (fun g:MvPolynomial (Fin (n+1)) ℝ→+*ParameterPolynomial n=>g p) he

theorem splitLastPolynomial_coeff_degree {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(i:ℕ)
    (hi:(splitLastPolynomial p).coeff i≠0):
    ((splitLastPolynomial p).coeff i).totalDegree+i≤p.totalDegree:=by
  rw [splitLastPolynomial_rotate] at hi ⊢
  exact (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ hi).trans
    (MvPolynomial.totalDegree_rename_le _ _)

theorem splitLastPolynomial_natDegree {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):
    (splitLastPolynomial p).natDegree≤p.totalDegree:=by
  by_cases hp:splitLastPolynomial p=0
  · simp [hp]
  · have h:=splitLastPolynomial_coeff_degree p (splitLastPolynomial p).natDegree
      (by rw [Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
    omega

theorem actual_original_root_roster_length {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):
    (parameterRootRoster (splitLastPolynomial p)).length≤p.totalDegree:=by
  rw [parameterRootRoster_length]
  exact splitLastPolynomial_natDegree p

end
end R604
