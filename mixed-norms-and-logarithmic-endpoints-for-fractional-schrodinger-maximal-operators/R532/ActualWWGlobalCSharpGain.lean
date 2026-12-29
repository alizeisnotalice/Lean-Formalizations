module
public import R532.ActualWWGlobalRecursive

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Keep the actual local suffix loss as x^ε rather than replacing
it by the much smaller α^ε. This is essential when the selected
suffix exponent νScale is small. -/
theorem wwGlobal_caseC_sharp_gain {d D α A density g e ε loss νScale:ℝ}
    (hd:0<d)(hD:0<D)(hα:0<α)(hα1:α ≤ 1)(hA:0<A)(hDensity:0 ≤ density)(hg:0 ≤ g)
    (hε:0 ≤ ε)(he:ε ≤ e)(hScale:d/D ≤ α^νScale)(hBudget:loss ≤ νScale*(e-ε)):
    (g/A)*d^e*(A*density*(d/D)^(-2:ℝ)) ≤
      D^e*(g*α^loss*(d/D)^ε*density*(d/D)^(-2:ℝ)):=by
  let x:=d/D
  have hx:0<x:=div_pos hd hD
  have hPow:x^(e-ε) ≤ α^loss:=(Real.rpow_le_rpow hx.le hScale (sub_nonneg.mpr he)).trans (by
    rw [←Real.rpow_mul hα.le]
    exact Real.rpow_le_rpow_of_exponent_ge hα hα1 hBudget)
  have hPow':x^e ≤ α^loss*x^ε:=by
    rw [show e=(e-ε)+ε by ring,Real.rpow_add hx]
    exact mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hx.le _)
  have hE:d^e=D^e*x^e:=by
    rw [←Real.mul_rpow hD.le hx.le]
    congr 1
    dsimp [x];field_simp [hD.ne']
  rw [hE]
  calc
    _=(D^e*g*density*x^(-2:ℝ))*x^e:=by field_simp [hA.ne'];ring
    _ ≤ (D^e*g*density*x^(-2:ℝ))*(α^loss*x^ε):=mul_le_mul_of_nonneg_left hPow' (by positivity)
    _=_:=by ring

theorem wwGlobal_caseC_recursive_sharp (n l:ℕ){t β s Γ Γc ρ B C c e ε K M L G A g loss H density α νScale:ℝ}
    (hl:0<l)(ht:0<t)(ht2:t<2)(htβ:t+β ≤ 2)(hK:1 ≤ K)(hM:0<M)(hL:0<L)
    (hΓ:0<Γ)(hΓc:0<Γc)(hG:0 ≤ G)(hA:0<A)(hg:0<g)(hc:0 ≤ c)(hDensity:0<density)
    (hα:0<α)(hα1:α ≤ 1)(hε:0 ≤ ε)(he:ε ≤ e)
    (hBudget:L^3*(1440*K)^2*G ≤ A^2)
    (hGamm:Γc ≤ (G/density*(delta (n+l)/delta n)^(1-β))*Γ)
    (hScale:delta (n+l)/delta n ≤ α^νScale)(hLoss:loss ≤ νScale*(e-ε))
    (hRich:g*α^loss*(delta (n+l)/delta n)^ε*density*(delta (n+l)/delta n)^(-2:ℝ) ≤ H)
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
  have hGain:=wwGlobal_caseC_sharp_gain hd hD hα hα1 hA hDensity.le hg.le hε he hScale hLoss
  have hH:0<H:=(mul_pos (mul_pos (mul_pos (mul_pos hg (Real.rpow_pos_of_pos hα _))
    (Real.rpow_pos_of_pos hx _)) hDensity) (Real.rpow_pos_of_pos hx _)).trans_le hRich
  have hGain':(g/A)*d^e*(A*density*x^(-2:ℝ)) ≤ D^e*H:=hGain.trans (mul_le_mul_of_nonneg_left hRich (Real.rpow_nonneg hD.le _))
  exact wwGlobal_transport_finisher (wwGlobalQuantity_nonneg (Nat.cast_nonneg _))
    (mul_pos (mul_pos hA hDensity) (Real.rpow_pos_of_pos hx _)) hH hc hD hd (div_nonneg hg.le hA.le) hQ HInd hVDense hGain'

end
end R532.OS29
