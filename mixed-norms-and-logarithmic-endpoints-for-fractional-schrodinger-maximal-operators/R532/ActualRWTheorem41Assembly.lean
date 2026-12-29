module
public import R532.ActualRWMiddleAllScales
public import R532.ActualRWTheorem41Extremes
public import R532.ActualRWLiteralNiceBridge

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Physical exact-row RW Thm4.1 interface. No approximate label
incidence is substituted for the actual dyadic cube and tube objects. -/
def RWFurstenbergFixed (s t ε:ℝ):Prop:=
  ∃a c:ℝ,0 < a∧0 < c∧∃N₀:ℕ,∀n ≥ N₀,∀P:Finset GridPoint,P.Nonempty→
    ∀R:Finset (GridPoint × TubeLabel),∀M:ℕ,0 < M→
    (∀p∈P,R532.rwCell (delta n) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)→
    (∀x∈R,x.1∈P∧R532.rwIncident (delta n) x.1 x.2)→
    (∀v∈R.image Prod.snd,-1 ≤ delta n*v.1∧delta n*((v.1:ℝ)+1) ≤ 1)→
    (∀p∈P,(R532.rwTubeRow R p).card=M)→
    R532.rwBallDensity P (delta n) t ((delta n)^(-a))→
    (∀p∈P,R532.rwBallDensity (R532.rwTubeRow R p) (delta n) s ((delta n)^(-a)))→
    c*(delta n)^(-min t (min ((s+t)/2) 1)+ε)*(M:ℝ) ≤ (R.image Prod.snd).card

/-- Genuine original physical lemma assembly: already-verified two
extreme regimes plus the exact middle regime above. This theorem
explicitly states its sole remaining input, the OS23 AD-local result. -/
theorem rw_actual_theorem41_of_AD {s t ε:ℝ}(hs:0 < s)(hs1:s ≤ 1)(ht:0 < t)(ht2:t ≤ 2)(hε:0 < ε)
    (hAD:∀u > 0,RWADInput s u):RWFurstenbergFixed s t ε:=by
  by_cases hEx:t ≤ s∨2 ≤ s+t
  · obtain ⟨a,c,ha,hc,H⟩:=R532.rw_actual_theorem41_extremes_lower ε hε 1 (by norm_num)
    refine ⟨a,c,ha,hc,0,?_⟩
    intro n hn P hP R M hM hBox hInc hSlope hDeg hPG hTG
    have h:=H n s t hs hs1 ht ht2 hEx P hP R M hM
      (by simpa only [rwMulti_rwScale_delta] using hBox)
      (by simpa only [rwMulti_rwScale_delta] using hInc)
      (by simpa only [rwMulti_rwScale_delta] using hSlope)
      (fun p hp=> by rw [hDeg p hp,Nat.one_mul];exact ⟨le_rfl,le_rfl⟩)
      (by simpa only [rwMulti_rwScale_delta] using hPG)
      (by simpa only [rwMulti_rwScale_delta] using hTG)
    simpa only [rwMulti_rwScale_delta] using h
  · have hst:s < t:=lt_of_not_ge (fun h=> hEx (Or.inl h))
    have htu:t < 2-s:=by by_contra! h;exact hEx (Or.inr (by linarith))
    obtain ⟨a,ha,H⟩:=rw_actual_nice_middle_of_AD hs hst htu hε hAD
    obtain ⟨c,hc,N₀,H₀⟩:=H 4 (by norm_num)
    obtain ⟨N₁,H₁⟩:=dyadic_poly_eventual (show 0 < a/2 by positivity) 9 (by norm_num) 0
    let b:=a/2
    refine ⟨b,c,by positivity,hc,max N₀ N₁,?_⟩
    intro n hn P hP R M hM hBox hInc hSlope hDeg hPG hTG
    have hA:1 ≤ (delta n)^(-b):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos n) (delta_le_one n) (by dsimp[b];linarith)
    obtain ⟨D,hDP,hDU,hPNC⟩:=rwLiteral_to_Nice hs.le hs1 ht.le ht2 hA hM P hP R hBox hInc hSlope hDeg hPG hTG
    have h9:9 ≤ (delta n)^(-a/2):=by simpa only [pow_zero,mul_one,neg_div] using H₁ n ((le_max_right _ _).trans hn)
    have h9A:9*(delta n)^(-b) ≤ (delta n)^(-a):=by
      calc
        _ ≤ (delta n)^(-a/2)*(delta n)^(-b):=mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg (delta_pos n).le _)
        _=_:=by rw [←Real.rpow_add (delta_pos n)];congr 1;dsimp[b];ring
    have h7A:7*(delta n)^(-b) ≤ (delta n)^(-a):=
      (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ 9) (Real.rpow_nonneg (delta_pos n).le _)).trans h9A
    let E:=D.enlarge h7A
    have hE:pointNC (delta n) t ((delta n)^(-a)) E.P:=pointNC_enlarge (delta_pos n) h9A hPNC
    have H:=H₀ n ((le_max_left _ _).trans hn) M hM E hE
    change c*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M at H
    rw [hDU] at H
    rw [min_eq_left (by linarith : (s+t)/2 ≤ 1),min_eq_right (by linarith : (s+t)/2 ≤ t)]
    rw [show -((s+t)/2)+ε=-(s+t)/2+ε by ring]
    exact (le_div_iff₀ (by exact_mod_cast hM : 0 < (M:ℝ))).1 H

end
end R532.OS29
