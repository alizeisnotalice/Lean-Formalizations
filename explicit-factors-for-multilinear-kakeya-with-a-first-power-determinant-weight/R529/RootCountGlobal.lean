module
public import R529.RootCountIFT
public import Mathlib.Data.Set.Card

@[expose] public section
namespace R529
open Finset Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 500000

def regularPolynomialZeros {n:ℕ}(Q:Fin n→Poly n):Set (Fin n→ℝ):=
  {x|polynomialSystem Q x=0 ∧ (fderiv ℝ (polynomialSystem Q) x).IsInvertible}

theorem actual_regularPolynomialZeros_encard {n:ℕ}(Q:Fin n→Poly n)(D:Fin n→ℕ)
    (hD:∀i,(Q i).totalDegree≤D i):
    (regularPolynomialZeros Q).encard≤((∏i:Fin n,(D i+1):ℕ):ℕ∞):=by
  classical
  let S:=regularPolynomialZeros Q
  let M:=∏i:Fin n,(D i+1)
  change S.encard≤(M:ℕ∞)
  by_contra! h
  have hM:((M+1:ℕ):ℕ∞)≤S.encard:=by
    by_cases ht:S.encard=⊤
    · rw [ht];exact le_top
    · have he:((S.encard.toNat:ℕ):ℕ∞)=S.encard:=ENat.natCast_toNat_eq_self.mpr ht
      rw [←he] at h ⊢
      exact_mod_cast (Nat.succ_le_of_lt (show M<S.encard.toNat by exact_mod_cast h))
  obtain ⟨T,hTS,hTc⟩:=Set.exists_subset_encard_eq hM
  have hfin:T.Finite:=Set.finite_of_encard_eq_coe hTc
  letI:=hfin.fintype
  have H:=actual_nondegenerate_root_count Q D hD (fun t:T=>t.val) Subtype.val_injective
    (fun t=>((hTS t.property):polynomialSystem Q t.val=0 ∧ (fderiv ℝ (polynomialSystem Q) t.val).IsInvertible).1)
    (fun t=>((hTS t.property):polynomialSystem Q t.val=0 ∧ (fderiv ℝ (polynomialSystem Q) t.val).IsInvertible).2)
  have hcard:Fintype.card T=M+1:=by
    rw [Set.encard,ENat.card_eq_coe_fintype_card] at hTc
    exact ENat.coe_inj.mp hTc
  rw [hcard] at H
  exact (Nat.not_succ_le_self M) H

theorem actual_regularPolynomialZeros_finite {n:ℕ}(Q:Fin n→Poly n):
    (regularPolynomialZeros Q).Finite:=Set.finite_of_encard_le_coe
      (actual_regularPolynomialZeros_encard Q (fun i=>(Q i).totalDegree) (fun _=>le_rfl))

end
end R529
