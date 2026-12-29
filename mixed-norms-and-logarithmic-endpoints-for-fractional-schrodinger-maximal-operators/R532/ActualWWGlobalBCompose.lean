module
public import R532.ActualWWGlobalRetainMass

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual broad Case B, from the same fine reference and selected
incidence rows. The coarse gamma from the preceding actual shade
scale selection is passed separately (it is NOT inferred from
a total row cardinality ratio). -/
theorem wwGlobal_caseB_from_mass (l n w M k:ℕ){t β s s₀ Γ Γc ρ B C cRec e K J G loss:ℝ}
    (hn:0<n)(ht:0<t)(ht2:t<2)(hβ:0 ≤ β)(hs:0 ≤ s)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ:1 ≤ J)(hM:0<M)(hk:0<k)(hkEq:(k:ℝ)=(delta n)^(-s))
    (hΓ:0<Γ)(hΓc:0<Γc)(hG:0 ≤ G)(hGamm:Γc ≤ G*Γ)
    (hB:0 ≤ B)(hC:0 ≤ C)(hcRec:0 ≤ cRec)(hLoss:loss ≤ e)
    (D:NiceConfig (l+n) 0 1 C M)(P:Finset GridPoint)(hP:P⊆D.P)
    (F Y:GridPoint → Finset TubeLabel)
    (hF:∀p ∈ P,F p⊆D.rows p)(hY:∀p ∈ P,Y p⊆F p)
    (hMass:(M:ℝ)*D.P.card ≤ J*∑p∈P,((Y p).card:ℝ))
    (hKT:∀q:GridPoint,∀r:ℝ,delta (l+n) ≤ r → ((D.P.filter (fun p=>gridDist (delta (l+n)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (l+n))^t)
    (hUniform:∀p ∈ P,∀a ∈ wwGlobalParentSlopes n (F p),((F p).filter (fun T=>(coarseLabel n T).1=a)).card=k)
    (hAbs:∀p ∈ P,∀a r:ℝ,delta l ≤ r → (((wwGlobalParentSlopes n (F p)).filter (fun i:ℤ=>|delta l*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γc*(r/delta l)^β)
    (hRel:∀p ∈ P,∀a r:ℝ,ρ ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+n)) T-a| ≤ r)).card:ℝ) ≤ B*r^s₀*(D.rows p).card)
    (hDense:∀p ∈ P,∀T ∈ (Y p).image (coarseLabel n),(delta (n+w))^(-(3*s+t)/2+loss) ≤ ((tubeFiber n D.U T).card:ℝ))
    (hInd:WWGlobalRecursiveAt l t β s₀ Γc (max ρ (delta l)) (2*B*(2*J)) (C+4) cRec e):
    cRec*((delta w)^loss/((1440*K*(2*J)^2*(G+1))*(2*J)))*(delta (l+n))^e*
        wwGlobalQuantity (delta (l+n)) t Γ M D.P.card ≤ D.U.card:=by
  let L:=2*J
  let A:=1440*K*L^2*(G+1)
  let g:=(delta w)^loss
  let H:=(delta (n+w))^(-(3*s+t)/2+loss)
  have hL:1 ≤ L:=by unfold L;linarith
  have hLp:0<L:=by linarith
  have hg:0<g:=Real.rpow_pos_of_pos (delta_pos _) _
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  obtain ⟨P',hP',hP'0,hPM,hMY⟩:=wwGlobal_retain_full_rows D.P P hP D.P_pos Y hM0 hJ
    (fun p hp=>by exact_mod_cast ((Finset.card_le_card ((hY p hp).trans (hF p hp))).trans_eq (D.row_card p (hP hp)))) hMass
  have hP'D:P'⊆D.P:=hP'.trans hP
  obtain ⟨R⟩:=wwGlobal_caseB_rows (Γc:=Γc) (L:=L) (H:=H) hC hs₀ hs₀1 hB hLp hk D P' hP'D F Y
    (fun p hp=>hF p (hP' hp)) (fun p hp=>hY p (hP' hp)) hMY
    (fun p hp=>hUniform p (hP' hp)) (fun p hp=>hAbs p (hP' hp))
    (fun p hp=>hRel p (hP' hp)) (fun p hp=>hDense p (hP' hp))
  have hScale:delta (l+n)/delta l=delta n:=by rw [delta_add];field_simp [(delta_pos l).ne']
  have hRich:g*(delta (l+n)/delta l)^(loss-(t+3*s)/2) ≤ H:=by
    rw [hScale]
    unfold g H
    rw [delta_add,Real.mul_rpow (delta_pos n).le (delta_pos w).le]
    have hW: (delta w)^loss ≤ (delta w)^(-(3*s+t)/2+loss):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
    rw [show loss-(t+3*s)/2=-(3*s+t)/2+loss by ring]
    exact (mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (delta_pos n).le _)).trans_eq (by ring)
  have hR':WWGlobalCoarseRowInput l n s₀ β Γc (max ρ (delta l)) (2*B*L) (C+4)
      ((M:ℝ)/(L*(delta (l+n)/delta l)^(-s))) H P' D.U:=by rw [hScale,←hkEq];exact R
  obtain ⟨hA,hBudget⟩:=wwGlobal_global_transport_budget hL hK hG
  have hRec:=wwGlobal_caseB_recursive l n hn ht ht2 hK hM0 hLp hΓ hΓc hG hA hg hcRec hBudget hGamm hLoss hRich
    P' D.U hP'0 (fun p hp=>D.P_box p (hP'D hp))
    (fun q r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'D) : (_:ℝ) ≤ _).trans (hKT q r hr)) hR' hInd
  exact wwGlobal_original_mass_transfer (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hLp hcRec hg.le hA
    (delta_pos _) hΓ hPM hRec

end
end R532.OS29
