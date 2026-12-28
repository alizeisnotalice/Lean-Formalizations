module
public import R533.ActualContactClearNumerator
@[expose] public section
noncomputable section
namespace R533
open MvPolynomial
variable {R ι:Type*} [CommRing R]

theorem affine_weighted_add_le (w : ι→ℕ) (p q : MvPolynomial ι R) (M:ℕ)
    (hp : p.weightedTotalDegree w ≤ M) (hq : q.weightedTotalDegree w ≤ M) :
    (p+q).weightedTotalDegree w ≤ M := by
  classical
  rw [weightedTotalDegree,Finset.sup_le_iff]
  intro m hm
  by_contra! hc
  have h₁ : p.coeff m = 0 := by
    by_contra h
    exact (not_le_of_gt hc) ((le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr h)).trans hp)
  have h₂ : q.coeff m = 0 := by
    by_contra h
    exact (not_le_of_gt hc) ((le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr h)).trans hq)
  exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_add,h₁,h₂,add_zero])

theorem affine_weighted_neg_le (w:ι→ℕ) (p:MvPolynomial ι R) :
    (-p).weightedTotalDegree w ≤ p.weightedTotalDegree w := by
  classical
  rw [weightedTotalDegree,Finset.sup_le_iff]
  intro m hm
  apply le_weightedTotalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro h
  exact (MvPolynomial.mem_support_iff.mp hm) (by simp [h])

theorem affine_weighted_sub_le (w:ι→ℕ) (p q:MvPolynomial ι R) (M:ℕ)
    (hp:p.weightedTotalDegree w≤M) (hq:q.weightedTotalDegree w≤M) :
    (p-q).weightedTotalDegree w≤M := by
  rw [sub_eq_add_neg]
  exact affine_weighted_add_le w p (-q) M hp ((affine_weighted_neg_le w q).trans hq)

namespace Actual
open ContactExpr
variable {F K R U I:Type*} [Field F] [Field K]

/-- A padded denominator in the position variable increases only its own
degree, leaving the entire collection of noncontact degrees bounded. -/
theorem clearNumerator_degree (η:F→+*K) (i:I) (W:ℕ)
    (E:ContactExpr F R (Option U)) :
    weightedTotalDegree (clearedContactWeight W) (clearNumerator η i E) ≤
      W*clearBase E+clearPos E+clearNeg E := by
  induction E with
  | const c =>
    simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree] using
      affine_weighted_C_le (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (η c)
  | realVar r =>
    simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree,clearedContactWeight,clearRealVar] using
      affine_weighted_X_le (R:=K) (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (clearRealVar r)
  | unitVar u =>
    cases u with
    | none =>
      simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree,clearedContactWeight,clearZVar] using
        affine_weighted_X_le (R:=K) (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (clearZVar i)
    | some u =>
      simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree,clearedContactWeight,clearUnitVar] using
        affine_weighted_X_le (R:=K) (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (clearUnitVar u)
  | invVar u =>
    cases u with
    | none =>
      have h := affine_weighted_C_le (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (1:K)
      simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree] using h.trans (show 0≤1 by decide)
    | some u =>
      simpa [clearNumerator,clearBase,clearPos,clearNeg,syntaxDegree,clearedContactWeight,clearUnitInvVar] using
        affine_weighted_X_le (R:=K) (clearedContactWeight (R:=R) (U:=U) (I:=I) W) (clearUnitInvVar u)
  | add p q hp hq =>
    let w := clearedContactWeight (R:=R) (U:=U) (I:=I) W
    have hz : (X (clearZVar i) : ClearedContactPoly K R U I).weightedTotalDegree w ≤ 1 :=
      affine_weighted_X_le (R:=K) w _
    let N := max (clearNeg p) (clearNeg q)
    let B := W*max (clearBase p) (clearBase q)+max (clearPos p) (clearPos q)+N
    have hA (E : ContactExpr F R (Option U))
        (h₁ : clearBase E ≤ max (clearBase p) (clearBase q))
        (h₂ : clearPos E ≤ max (clearPos p) (clearPos q))
        (h₃ : clearNeg E ≤ N)
        (hE : weightedTotalDegree w (clearNumerator η i E) ≤
           W*clearBase E+clearPos E+clearNeg E) :
        weightedTotalDegree w (X (clearZVar i) ^ (N-clearNeg E)*clearNumerator η i E) ≤ B := by
      have hPow := (affine_weighted_pow_le w (X (clearZVar i) : ClearedContactPoly K R U I)
        (N-clearNeg E)).trans (Nat.mul_le_mul_left _ hz)
      refine (affine_weighted_mul_le w _ _).trans ((add_le_add hPow hE).trans ?_)
      have hW := Nat.mul_le_mul_left W h₁
      simp only [Nat.mul_one] at *
      dsimp [B]
      omega
    change weightedTotalDegree w
      (X (clearZVar i)^(N-clearNeg p)*clearNumerator η i p+
       X (clearZVar i)^(N-clearNeg q)*clearNumerator η i q) ≤ B
    exact affine_weighted_add_le w _ _ B
      (hA p (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hp)
      (hA q (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hq)
  | mul p q hp hq =>
    let w := clearedContactWeight (R:=R) (U:=U) (I:=I) W
    change weightedTotalDegree w (clearNumerator η i p * clearNumerator η i q) ≤
      W*(clearBase p+clearBase q)+(clearPos p+clearPos q)+(clearNeg p+clearNeg q)
    refine (affine_weighted_mul_le w _ _).trans ((add_le_add hp hq).trans ?_)
    rw [Nat.mul_add]
    omega

theorem clearPaddedNumerator_degree (η:F→+*K) (i:I) (W N:ℕ)
    (E:ContactExpr F R (Option U)) (hN:clearNeg E≤N) :
    weightedTotalDegree (clearedContactWeight W) (clearPaddedNumerator η i N E) ≤
      W*clearBase E+clearPos E+N := by
  let w := clearedContactWeight (R:=R) (U:=U) (I:=I) W
  have hz : (X (clearZVar i):ClearedContactPoly K R U I).weightedTotalDegree w ≤ 1 :=
    affine_weighted_X_le (R:=K) w _
  have hPow := (affine_weighted_pow_le w (X (clearZVar i):ClearedContactPoly K R U I)
    (N-clearNeg E)).trans (Nat.mul_le_mul_left _ hz)
  rw [Nat.mul_one] at hPow
  refine (affine_weighted_mul_le w _ _).trans ((add_le_add hPow
    (clearNumerator_degree η i W E)).trans ?_)
  omega

end Actual
end R533
