module
public import R533.ActualBezoutSpecialization
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section
namespace R533.Actual
open MvPolynomial
noncomputable section

/-- Every maximal ideal of a finite polynomial ring over a field has full
height. This is the precise input to the deformation argument. -/
theorem bezout_maximal_height (K ι:Type*)[Field K][Finite ι]
    (M:Ideal (MvPolynomial ι K))[M.IsMaximal]:
    M.height=(Nat.card ι:ℕ∞):=by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let E:=(MvPolynomial.renameEquiv K e.symm).toRingEquiv
    let P:=M.map E.toRingHom
    haveI:P.IsMaximal:=Ideal.map_isMaximal_of_equiv E
    have H:=ih P
    rw[show P.height=M.height from E.height_map M] at H
    exact H.trans (by rw[Nat.card_congr e])
  | h_empty =>
    let E:=MvPolynomial.isEmptyRingEquiv K PEmpty
    let P:=M.map E.toRingHom
    haveI:P.IsMaximal:=Ideal.map_isMaximal_of_equiv E
    have hP:P=⊥:=(Ideal.eq_bot_or_top P).resolve_right (Ideal.IsMaximal.ne_top inferInstance)
    rw[←E.height_map M]
    change P.height=_
    rw[hP,Ideal.height_bot]
    simp
  | h_option ih =>
    rename_i α instF instMax
    let E:=(MvPolynomial.optionEquivLeft K α).toRingEquiv
    let P:=M.map E.toRingHom
    haveI:P.IsMaximal:=Ideal.map_isMaximal_of_equiv E
    let p:=P.comap Polynomial.C
    haveI:p.IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    haveI:P.LiesOver p:=⟨rfl⟩
    have H:=Polynomial.height_eq_height_add_one p P
    rw[ih p] at H
    rw[←E.height_map M]
    change P.height=_
    rw[H]
    simp [Nat.card_eq_fintype_card,Fintype.card_option]

theorem bezout_special_maximal_height {K ι:Type*}[Field K][Fintype ι]
    (M:Ideal (MvPolynomial ι K))[M.IsMaximal]:
    (M.comap bezoutSpec).height=(Fintype.card ι:ℕ∞)+1:=by
  let E:=(MvPolynomial.optionEquivRight K ι).toRingEquiv
  let P:=(M.comap (bezoutSpec (K:=K) (ι:=ι))).map E.symm.toRingHom
  haveI:(M.comap (bezoutSpec (K:=K) (ι:=ι))).IsMaximal:=Ideal.comap_isMaximal_of_surjective _ (bezout_spec_surjective K ι)
  haveI:P.IsMaximal:=Ideal.map_isMaximal_of_equiv E.symm
  have H:=bezout_maximal_height K (Option ι) P
  rw[show P.height=(M.comap bezoutSpec).height from E.symm.height_map _] at H
  simpa [Nat.card_eq_fintype_card,Fintype.card_option] using H

end
end R533.Actual
