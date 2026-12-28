module
public import R533.ActualContactProjectedDegree
public import R533.ActualContactDegreeBudget
public import R533.ActualFourContactDegreeBounds

@[expose] public section
namespace R533.Actual
open Finset Set Polynomial ContactExpr
open scoped BigOperators
noncomputable section

theorem fourContact_constant_le {m:ℕ}(hm:m≤6):
    contactDimensionConstant (Fin 3) (Fin 2) (Fin m) 4≤2^21*(21*14+1)^21:=by
  unfold contactDimensionConstant
  have hn:Fintype.card (ClearedContactVar (Fin 3) (Fin 2) (Fin m))≤21:=by
    simp[ClearedContactVar];omega
  have hd:4+4+Fintype.card (Fin m)≤14:=by simp;omega
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul hn hd) 1) _).trans
    (Nat.pow_le_pow_right (by decide) hn)

theorem actualFourEliminantFactor_degree {A B H m:ℕ}(hn:normalizedTuple A B H)(hm:m≤6):
    (actualFourEliminantFactor (fourTuple A B H) m).natDegree≤
      (2^21*(21*14+1)^21)*(H+1)^6:=by
  let E:=fourContactE (fourTuple A B H)
  have h:=fourTuple_contact_complexity hn
  have hG:=actual_contact_projected_degree (K:=ℂ) (I:=Fin m) E H 4 h.1 h.2.1 h.2.2
  change (contactExactEliminant (I:=Fin m) E).natDegree≤_
  rw[contactExactEliminant_degree_eq_projected_count (K:=ℂ)]
  refine hG.trans ?_
  rw[Fintype.card_fin]
  exact Nat.mul_le_mul (fourContact_constant_le hm) (Nat.pow_le_pow_right (Nat.succ_pos H) hm)

theorem actualFourCandidate_degree_uniform:
    ∃C:ℕ,0<C∧∀A B H:ℕ,normalizedTuple A B H→(actualFourCandidate A B H).natDegree≤C*H^6:=by
  let B0:ℕ:=2^21*(21*14+1)^21
  refine ⟨64*(5*B0+5),by positivity,fun A B H hn=>?_⟩
  have h:=actualFourCandidate_degree_of_factors (C:=B0) hn
    (fun m hm=>actualFourEliminantFactor_degree hn (by have h:= (Finset.mem_Icc.1 hm).2;omega))
  refine h.trans ?_
  have hH:0<H:=by have h:=hn.1;have h':=hn.2.1;have h'':=hn.2.2.1;omega
  have hP: (H+1)^6≤64*H^6:=by
    calc
      _≤(2*H)^6:=Nat.pow_le_pow_left (by omega) _
      _=_:=by rw[mul_pow];rfl
  calc
    _≤(5*B0+5)*(64*H^6):=Nat.mul_le_mul_left _ hP
    _=_:=by ac_rfl

/-- All parts of the original Theorem 1.2, including the genuinely
unconditional uniform degree estimate and finite rational root isolation. -/
theorem actual_theorem12:
    ∃C:ℕ,0<C∧∀A B H:ℕ,normalizedTuple A B H→
      (actualFourCandidate A B H).natDegree≤C*H^6∧
      actualFourCandidate A B H≠0∧Squarefree (actualFourCandidate A B H)∧
      (actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) ((sidonConstant (fourTuple A B H))⁻¹^2)=0∧
      ∃m:ℕ,∀k:ℕ,m≤k→
        let N:ℕ:=(H+2)*2^k
        {x:ℝ|(actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) x=0}∩
          Icc ((rationalLPUpper A B H N)⁻¹^2) ((rationalLPLower A B H N)⁻¹^2)=
          {(sidonConstant (fourTuple A B H))⁻¹^2}:=by
  obtain ⟨C,hC,hD⟩:=actualFourCandidate_degree_uniform
  exact ⟨C,hC,fun A B H hn=>⟨hD A B H hn,actual_contact_selection_rule hn⟩⟩

end
end R533.Actual
