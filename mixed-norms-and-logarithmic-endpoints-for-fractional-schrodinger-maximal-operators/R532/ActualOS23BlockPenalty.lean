module
public import R532.ActualOS23Step

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3200000

/-- A block with rapidly increasing ancestor count pays through the
telescoping count rather than a fictitious projection lower bound. -/
theorem os23_penalty_block {m M N₀ N₁ a b l:ℕ}{s t σ e W R K Λ A Aθ C:ℝ}
    (hs1 : s ≤ 1) (hC : 0 ≤ C) (hK : 4 ≤ K)
    (hΛ:1≤Λ)(hN₀:0<N₀)(hN₁:0<N₁)(hM:0<M)
    (hGrow:(delta m)^(-(t-σ))≤Λ^l)
    (hA:0≤Aθ)(hAK:Aθ≤K^a)(hCk:2*C+1≤K)
    (hAt:os23SignedProjectionAt m s t σ e W)
    (hRegAbs:R≤(delta m)^(-e))
    (hAabs:K^(a+21)*Λ≤(delta m)^(-e))
    (hMassAbs:K^(b+37)*Λ≤(delta m)^(-e))
    (D:NiceConfig m s A C M)(hDreg:regularCover m t R D.P)
    (hDmass:(delta m)^(-t)/K^(b+17)≤D.P.card)
    (I:Finset ℤ)(hI:I.Nonempty)(hIc:I.card=N₁)
    (hIbox:∀z∈I,|os23SlopeReal m z|≤1)
    (hINC:lineNC (delta m) s (2^s*Aθ) (I.image (os23SlopeReal m)))
    (hSub:∀p∈D.P,(D.rows p).image Prod.fst⊆I)
    (hRows:∀p∈D.P,(N₀:ℝ)/K^18≤((D.rows p).image Prod.fst).card)
    (hNlow:(N₀:ℝ)/K^18≤N₁)(hW:2*C≤W):
    (delta m)^(-(t-σ))/(K^(b+56+18*l)*Λ^2)≤
      ((D.U.card:ℝ)/M)*((N₁:ℝ)/N₀)^l:=by
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hΛp:0<Λ:=by linarith
  have hN₀p:0<(N₀:ℝ):=by exact_mod_cast hN₀
  have hN₁p:0<(N₁:ℝ):=by exact_mod_cast hN₁
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hδ:=delta_pos m
  have hExp:0<(delta m)^(-(t-σ)):=Real.rpow_pos_of_pos hδ _
  have hRatio:1≤(D.U.card:ℝ)/M:=by
    obtain ⟨p,hp⟩:=D.P_pos
    apply (le_div_iff₀ hMp).2
    rw [one_mul]
    exact_mod_cast (D.row_card p hp).symm.le.trans (Finset.card_le_card (D.row_sub p hp))
  have h2: (2:ℝ)^s≤2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs1
  have hδt:0<(delta m)^(-t):=Real.rpow_pos_of_pos hδ _
  have hδσ:0<(delta m)^(-σ):=Real.rpow_pos_of_pos hδ _
  by_cases hStable:(N₁:ℝ)≤Λ*N₀
  · have hAabs':4*K^18*Λ*(2^s*Aθ)≤(delta m)^(-e):=by
      calc
        _ ≤ K^2*K^18*Λ*(K*K^a):=by gcongr <;> nlinarith
        _ = K^(a+21)*Λ:=by rw [pow_add];ring
        _ ≤ _:=hAabs
    have hMassAbs':(delta m)^(-t+e)≤(D.P.card:ℝ)/(4*K^18*Λ):=by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = ((delta m)^(-t)* (delta m)^e)*(4*K^18*Λ):=by rw [←Real.rpow_add hδ]
        _ = ((delta m)^(-t)/K^(b+17))*((delta m)^e*(4*K^18*Λ*K^(b+17))):=by field_simp <;> ring
        _ ≤ ((delta m)^(-t)/K^(b+17))*((delta m)^e*(K^(b+37)*Λ)):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hδ.le _)
          calc
            _ ≤ K^2*K^18*Λ*K^(b+17):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith : (4:ℝ)≤K^2) (by positivity : 0≤K^18)) hΛp.le) (by positivity)
            _ = _:=by rw [pow_add,pow_add];ring
        _ ≤ ((delta m)^(-t)/K^(b+17))*((delta m)^e*(delta m)^(-e)):=by gcongr
        _ = (delta m)^(-t)/K^(b+17):=by
          rw [←Real.rpow_add hδ,add_neg_cancel,Real.rpow_zero,mul_one]
        _ ≤ _:=hDmass
    have hBlock:=os23_stable_block hAt hM hC (show 0<(N₀:ℝ) by exact_mod_cast hN₀)
      (show 0<K^18 by positivity) hΛp (show 0≤2^s*Aθ by positivity) D
      (regular_cover_enlarge hRegAbs hDreg) I hI hIbox hINC hSub hRows (by rwa [hIc])
      hAabs' hMassAbs' hW
    have hDlower:(delta m)^(-(t-σ))/(K^(b+56)*Λ^2)≤(D.U.card:ℝ)/M:=by
      calc
        _ = ((delta m)^(-t)/K^(b+17))/(K^39*Λ^2*(delta m)^(-σ)):=by
          rw [show -(t-σ) = -t - (-σ) by ring,Real.rpow_sub hδ,pow_add]
          field_simp <;> ring
        _ ≤ (D.P.card:ℝ)/(16*(K^18)^2*Λ^2*(2*C+1)*(delta m)^(-σ)):=by
          apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (_ : 16*(K^18)^2*Λ^2*(2*C+1)*(delta m)^(-σ)≤K^39*Λ^2*(delta m)^(-σ))) (div_le_div_of_nonneg_right hDmass (by positivity))
          apply mul_le_mul_of_nonneg_right _ hδσ.le
          calc
            _ ≤ K^2*(K^18)^2*Λ^2*K:=mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith : (16:ℝ)≤K^2) (by positivity : 0≤(K^18)^2)) (by positivity : 0≤Λ^2)) hCk (by positivity) (by positivity)
            _ = _:=by ring
        _ ≤ _:=hBlock
    have hNrat:1/K^18≤(N₁:ℝ)/N₀:=by
      apply (div_le_div_iff₀ (by positivity) hN₀p).2
      simpa only [one_mul] using (div_le_iff₀ (by positivity : 0<K^18)).1 hNlow
    have hNpow:(1/K^18)^l≤((N₁:ℝ)/N₀)^l:=pow_le_pow_left₀ (by positivity) hNrat _
    calc
      _ = ((delta m)^(-(t-σ))/(K^(b+56)*Λ^2))*(1/K^18)^l:=by
        rw [pow_add,div_pow,one_pow,←pow_mul];field_simp
      _ ≤ (D.U.card:ℝ)/M*(((N₁:ℝ)/N₀)^l):=by gcongr
  · have hNrat:Λ≤(N₁:ℝ)/N₀:=(le_div_iff₀ hN₀p).2 (le_of_not_ge hStable)
    have hP:1≤K^(b+56+18*l)*Λ^2:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hΛ)
    calc
      _ ≤ (delta m)^(-(t-σ)):=div_le_self hExp.le hP
      _ ≤ Λ^l:=hGrow
      _ ≤ ((N₁:ℝ)/N₀)^l:=pow_le_pow_left₀ hΛp.le hNrat _
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right hRatio (by positivity : 0≤((N₁:ℝ)/N₀)^l)

end
end R532.OS29
