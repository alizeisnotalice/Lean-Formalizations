module
public import R532.ActualOS23ProjectionUniform
public import R532.OS29.BranchMultiple

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3500000

/-- The complete multiscale product lower bound at fixed block lengths;
the initial loss and the single terminal ancestor penalty are explicit. -/
theorem os23_fixed_ratio {m k j J M l:ℕ}{s t σ e W R K Λ Cmax A C:ℝ}
    (hk:m≤k)(hs : 0 ≤ s)(hs1 : s ≤ 1)(hR:0<R)(hRK:R≤K)(hK:4≤K)(hJ:(2*J+1:ℝ)≤K)
    (hΛ:1≤Λ)(hGrow:(delta m)^(-(t-σ))≤Λ^l)
    (hAt:os23SignedProjectionAt m s t σ e W)
    (hRegAbs:R≤(delta m)^(-e))(hAabs:K^(4+12*j+21)*Λ≤(delta m)^(-e))
    (hMassAbs:K^(3+11*j+37)*Λ≤(delta m)^(-e))
    (hCk:2*Cmax+1≤K)(hW:2*Cmax≤W)
    (hA:1≤A)(hAK:A≤K)(hC:0≤C)(hCmax:C+4*j+2≤Cmax)(hM:0<M)
    (D:NiceConfig (k+m*j) s A C M)(hReg:regularCover (k+m*j) t R D.P)
    (hMass:(delta (k+m*j))^(-t)/R≤D.P.card)
    (hU:D.U.card≤2^J)(hP:D.P.card≤2^J):
    (((delta m)^(-(t-σ)))/(K^(3+11*j+77+18*l)*Λ^2))^j/
      ((3/delta m)^l*K^3)≤(D.U.card:ℝ)/M:=by
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hΛp:0<Λ:=by linarith
  obtain ⟨S,hSA,hSC,hSB,hSU,hSP,hRatio⟩:=os23_initial_balance (k:=m) hA hC hR hK hJ hM D hU hReg hMass
  have hSAb:S.A≤K^4:=by rw [hSA,show (4:ℕ)=1+3 by norm_num,pow_add,pow_one];gcongr
  have hSBb:S.Loss≤K^3:=by rw [hSB,show (3:ℕ)=1+2 by norm_num,pow_add,pow_one];gcongr
  have hIter:=os23_iterate hk hs hs1 hR hRK hK hJ hΛ hGrow hAt hRegAbs hAabs hMassAbs hCk hW
    j 4 3 S le_rfl le_rfl hSAb hSBb (by rwa [hSC]) (by rwa [hSU]) ((Finset.card_le_card hSP).trans hP)
  have hSratio: S.ratio/(S.N:ℝ)^l≤S.ratio:=div_le_self (by linarith [S.ratio_ge_one])
    (one_le_pow₀ (by exact_mod_cast S.N_pos : 1≤(S.N:ℝ)))
  have hh:=hIter.trans (hSratio.trans hRatio)
  apply (mul_le_mul_iff_of_pos_right (show 0<K^3 by positivity)).mp
  rw [←div_div,div_mul_cancel₀ _ (by positivity : (K^3:ℝ)≠0)]
  simpa [mul_comm] using hh

end
end R532.OS29
