module
public import R532.ActualWWGlobalGammaReference

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5500000

/-- Only the strictly coarser incidence theorem is an induction
input. This is the same physical grid and the actual geometric
constraints produced by wwGlobal_coarse_build. -/
def WWGlobalRecursiveAt (n:ℕ)(t β s Γ ρ B C c e:ℝ):Prop:=
  ∀M:ℕ,0<M → ∀D:NiceConfig n 0 1 C M,
    (∀q:GridPoint,∀r:ℝ,delta n ≤ r → ((D.P.filter (fun p=>gridDist (delta n) q p ≤ r)).card:ℝ) ≤ 315*(r/delta n)^t) → 
    (∀p ∈ D.P,∀a r:ℝ,delta n ≤ r → ((D.rows p |>.filter (fun T=>|gridX (delta n) T-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta n)^β) → 
    (∀p ∈ D.P,∀a r:ℝ,ρ ≤ r → ((D.rows p |>.filter (fun T=>|gridX (delta n) T-a| ≤ r)).card:ℝ) ≤ B*r^s*(D.rows p).card) → 
    c*(delta n)^e*wwGlobalQuantity (delta n) t Γ M D.P.card ≤ (D.U.card:ℝ)

/-- Actual recursive Case B estimate, consuming the constructed rows
and their precise reference fibre/physical density values. -/
theorem wwGlobal_caseB_recursive (n l:ℕ){t β s u Γ Γc ρ B C c e K M L G A g loss H:ℝ}
    (hl:0<l)(ht:0<t)(ht2:t<2)(hK:1 ≤ K)(hM:0<M)(hL:0<L)
    (hΓ:0<Γ)(hΓc:0<Γc)(hG:0 ≤ G)(hA:0<A)(hg:0<g)(hc:0 ≤ c)
    (hBudget:L^3*(1440*K)^2*G ≤ A^2)(hGamm:Γc ≤ G*Γ)(hLoss:loss ≤ e)
    (hRich:g*(delta (n+l)/delta n)^(loss-(t+3*u)/2) ≤ H)
    (P U:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p ∈ P,inBox (n+l) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+l) ≤ r → ((P.filter (fun p=>gridDist (delta (n+l)) q p ≤ r)).card:ℝ) ≤ K*(r/delta (n+l))^t)
    (R:WWGlobalCoarseRowInput n l s β Γc ρ B C (M/(L*(delta (n+l)/delta n)^(-u))) H P U)
    (hInd:WWGlobalRecursiveAt n t β s Γc ρ B C c e):
    c*(g/A)*(delta (n+l))^e*wwGlobalQuantity (delta (n+l)) t Γ M P.card ≤ (U.card:ℝ):=by
  let d:=delta (n+l)
  let D:=delta n
  let x:=d/D
  have hd:0<d:=delta_pos _
  have hD:0<D:=delta_pos _
  have hx:0<x:=div_pos hd hD
  have hX:0<M/(L*x^(-u)):=div_pos hM (mul_pos hL (Real.rpow_pos_of_pos hx _))
  obtain ⟨Mc,hMc,hMcMass,V,hPMass,hVKT,hVAbs,hVRel,hVDense⟩:=wwGlobal_coarse_build n l ht ht2 hK hX P U hP hBox hKT R
  have HInd:=hInd Mc hMc V hVKT hVAbs hVRel
  have hMR:M ≤ (L*x^(-u))*(Mc:ℝ):=(div_le_iff₀ (mul_pos hL (Real.rpow_pos_of_pos hx _))).mp hMcMass |>.trans_eq (by ring)
  have hNR:(P.card:ℝ) ≤ (1440*K*x^(-t))*(V.P.card:ℝ):=by
    have he:(D/d)^t=x^(-t):=by
      rw [Real.rpow_neg hx.le,Real.div_rpow hD.le hd.le,Real.div_rpow hd.le hD.le]
      field_simp [(Real.rpow_pos_of_pos hd t).ne',(Real.rpow_pos_of_pos hD t).ne']
    change (P.card:ℝ) ≤ _ at hPMass
    rwa [he] at hPMass
  have hQ:=wwGlobal_caseB_quantity hd hD hΓ hΓc hM.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hL.le (show 0 ≤ 1440*K by linarith) hG hA.le hMR hNR hGamm hBudget
  have hGain:=wwGlobal_caseB_gain hd (delta_add_le_left _ _) hA hg.le hLoss (b:=(t+3*u)/2)
  have hH:0<H:=(mul_pos hg (Real.rpow_pos_of_pos hx _)).trans_le hRich
  have hGain':(g/A)*d^e*(A*x^(-(t+3*u)/2)) ≤ D^e*H:=by
    rw [neg_div]
    exact hGain.trans (mul_le_mul_of_nonneg_left hRich (Real.rpow_nonneg hD.le _))
  exact wwGlobal_transport_finisher (wwGlobalQuantity_nonneg (Nat.cast_nonneg _))
    (mul_pos hA (Real.rpow_pos_of_pos hx _)) hH hc hD hd (div_nonneg hg.le hA.le) hQ HInd hVDense hGain'

/-- Actual recursive Case C estimate. The large and small radius gamma
combination and the local dense-parent gain have precise scalar
interfaces, already proved above. -/
theorem wwGlobal_caseC_recursive (n l:ℕ){t β s Γ Γc ρ B C c e K M L G A g loss H density α ν:ℝ}
    (hl:0<l)(ht:0<t)(ht2:t<2)(htβ:t+β ≤ 2)(hK:1 ≤ K)(hM:0<M)(hL:0<L)
    (hΓ:0<Γ)(hΓc:0<Γc)(hG:0 ≤ G)(hA:0<A)(hg:0<g)(hc:0 ≤ c)(hDensity:0<density)
    (hα:0<α)(hα1:α ≤ 1)(he:0 ≤ e)
    (hBudget:L^3*(1440*K)^2*G ≤ A^2)
    (hGamm:Γc ≤ (G/density*(delta (n+l)/delta n)^(1-β))*Γ)
    (hScale:delta (n+l)/delta n ≤ α^ν)(hLoss:loss ≤ ν*e)
    (hRich:g*α^loss*density*(delta (n+l)/delta n)^(-2:ℝ) ≤ H)
    (P U:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p ∈ P,inBox (n+l) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+l) ≤ r → ((P.filter (fun p=>gridDist (delta (n+l)) q p ≤ r)).card:ℝ) ≤ K*(r/delta (n+l))^t)
    (R:WWGlobalCoarseRowInput n l s β Γc ρ B C (M/(L*density*(delta (n+l)/delta n)^(-1:ℝ))) H P U)
    (hInd:WWGlobalRecursiveAt n t β s Γc ρ B C c e):
    c*(g/A)*(delta (n+l))^e*wwGlobalQuantity (delta (n+l)) t Γ M P.card ≤ (U.card:ℝ):=by
  let d:=delta (n+l)
  let D:=delta n
  let x:=d/D
  have hd:0<d:=delta_pos _
  have hD:0<D:=delta_pos _
  have hx:0<x:=div_pos hd hD
  have hLden:0<L*density*x^(-1:ℝ):=mul_pos (mul_pos hL hDensity) (Real.rpow_pos_of_pos hx _)
  have hX:0<M/(L*density*x^(-1:ℝ)):=div_pos hM hLden
  obtain ⟨Mc,hMc,hMcMass,V,hPMass,hVKT,hVAbs,hVRel,hVDense⟩:=wwGlobal_coarse_build n l ht ht2 hK hX P U hP hBox hKT R
  have HInd:=hInd Mc hMc V hVKT hVAbs hVRel
  have hMR:M ≤ (L*density*x^(-1:ℝ))*(Mc:ℝ):=(div_le_iff₀ hLden).mp hMcMass |>.trans_eq (by ring)
  have hNR:(P.card:ℝ) ≤ (1440*K*x^(-t))*(V.P.card:ℝ):=by
    have he':(D/d)^t=x^(-t):=by
      rw [Real.rpow_neg hx.le,Real.div_rpow hD.le hd.le,Real.div_rpow hd.le hD.le]
      field_simp [(Real.rpow_pos_of_pos hd t).ne',(Real.rpow_pos_of_pos hD t).ne']
    change (P.card:ℝ) ≤ _ at hPMass
    rwa [he'] at hPMass
  have hQ:=wwGlobal_caseC_quantity hd (delta_add_le_left _ _) hΓ hΓc hDensity htβ hM.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hL.le (show 0 ≤ 1440*K by linarith) hG hA.le hMR hNR hGamm hBudget
  have hGain:=wwGlobal_caseC_gain hd hD hα hα1 hA hDensity.le hg.le he hScale hLoss
  have hH:0<H:=(mul_pos (mul_pos (mul_pos hg (Real.rpow_pos_of_pos hα _)) hDensity) (Real.rpow_pos_of_pos hx _)).trans_le hRich
  have hGain':(g/A)*d^e*(A*density*x^(-2:ℝ)) ≤ D^e*H:=hGain.trans (mul_le_mul_of_nonneg_left hRich (Real.rpow_nonneg hD.le _))
  exact wwGlobal_transport_finisher (wwGlobalQuantity_nonneg (Nat.cast_nonneg _))
    (mul_pos (mul_pos hA hDensity) (Real.rpow_pos_of_pos hx _)) hH hc hD hd (div_nonneg hg.le hA.le) hQ HInd hVDense hGain'

end
end R532.OS29
