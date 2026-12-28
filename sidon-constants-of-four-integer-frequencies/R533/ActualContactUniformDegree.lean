module
public import R533.ActualContactProjectedDegree

@[expose] public section
namespace R533.Actual
open ContactExpr Set Finset
open scoped BigOperators
noncomputable section

/-- Uniform over every contact count allowed by the d-parameter contact
system (m≤d+1) and every split of the d real/phase parameters, so the
constant really depends only on d and the fixed noncontact degree budget. -/
theorem actual_contact_projected_degree_uniform (d B:ℕ):
    ∃C:ℕ,0<C∧∀r u m:ℕ,r+u≤d→m≤d+1→
      ∀(E:ContactExpr ℚ (Fin r) (Option (Fin u)))(H:ℕ),
      clearNeg E≤H→clearPos E≤H→clearBase E≤B→
      {t:ℂ|∃x:Fin r→ℂ,∃v:Fin u→ℂ,∃z w:Fin m→ℂ,
        ActualContactCritical (algebraMap ℚ ℂ) E x v z w t}.ncard≤C*(H+1)^m:=by
  let N:=4*d+4
  let b:=B+d+5
  refine ⟨2^N*(N*b+1)^N,by positivity,fun r u m hru hm E H hn hp hb=>?_⟩
  have h:=actual_contact_projected_degree (K:=ℂ) (I:=Fin m) E H B hn hp hb
  rw[Fintype.card_fin] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  unfold contactDimensionConstant
  have hN:Fintype.card (ClearedContactVar (Fin r) (Fin u) (Fin m))≤N:=by
    simp[ClearedContactVar,N]
    omega
  have hb':B+4+Fintype.card (Fin m)≤b:=by simp[b];omega
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hN)
  refine (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul hN hb') 1) _).trans
    (Nat.pow_le_pow_right (by positivity) hN)

end
end R533.Actual
