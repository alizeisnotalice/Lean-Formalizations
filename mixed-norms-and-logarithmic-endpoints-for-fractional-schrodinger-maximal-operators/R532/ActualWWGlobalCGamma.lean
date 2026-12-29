module
public import R532.ActualWWGlobalCaseCRows
public import R532.ActualWWGlobalTransport

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- The small- and large-radius estimates are combined with the actual
fine reference profile and the common local coarse size. This is the
genuine substitute for the unsupported all-radii cardinal ratio step.
Here density=K*(d/D)/d₁. -/
theorem wwGlobal_caseC_gamma_combine {d D R C d₁ d₂ Γ K β s A F J₀:ℝ}
    (hd:0<d)(hdD:d≤D)(hDR:D≤R)(hC:0≤C)(hd₁:0<d₁)(hd₂:0≤d₂)(hΓ:1≤Γ)
    (hβ:0≤β)(hs:0≤ s)(hF:0≤F)(hA:0≤A)(hJ₀:0≤J₀)
    (hK:K=(d/R)^(-s))
    (hΓfine:(d/R)^(β-s)≤Γ)
    (hLocal:A≤F*d₂)(hRatio:d₂≤J₀*d₁):
    let density:=K*(d/D)/d₁
    wwGlobalCBigGamma d D C d₂ Γ K β+wwGlobalCSmallGamma R D C A (min s β)
      ≤((4+5*F)*(2*C+1)*J₀/density*(d/D)^(1-β))*Γ:=by
  intro density
  have hD:0<D:=hd.trans_le hdD
  have hR:0<R:=hD.trans_le hDR
  let α:=d/R;let h:=D/R;let x:=d/D
  have hα:0<α:=div_pos hd hR
  have hh:0<h:=div_pos hD hR
  have hx:0<x:=div_pos hd hD
  have hKp:0<K:=hK.symm ▸ Real.rpow_pos_of_pos hα _
  have hDen:0<density:=div_pos (mul_pos hKp hx) hd₁
  have hJ:0≤2*C+1:=by linarith
  have hSmall:=wwGlobal_caseC_small_gamma hα (div_le_div_of_nonneg_right hdD hR.le) (by exact (div_le_one hR).mpr hDR) hs hβ hΓ hΓfine
  have hScale:h^β*α^(s-β)=(D/d)^β/K:=by
    rw [hK,Real.rpow_sub hα,Real.rpow_neg hα.le]
    have hE:h^β/α^β=(D/d)^β:=by
      rw [←Real.div_rpow hh.le hα.le]
      congr 1
      dsimp [h,α]
      field_simp [hd.ne',hR.ne',hD.ne']
    rw [←hE]
    field_simp [(Real.rpow_pos_of_pos hα β).ne',(Real.rpow_pos_of_pos hα s).ne'] <;> ring
  have hSmall':(D/R)^(min s β)≤((D/d)^β/K)*Γ:=by exact hSmall.trans_eq (by rw [hScale])
  have hBigEq:wwGlobalCBigGamma d D C d₂ Γ K β=4*(2*C+1)*d₂*((D/d)^β/K)*Γ:=by
    unfold wwGlobalCBigGamma
    rw [Real.div_rpow hD.le hd.le]
    ring
  have hSmallBound:wwGlobalCSmallGamma R D C A (min s β)≤5*(2*C+1)*F*d₂*((D/d)^β/K)*Γ:=by
    unfold wwGlobalCSmallGamma
    calc
      _≤5*(2*C+1)*(F*d₂)*(((D/d)^β/K)*Γ):=mul_le_mul (mul_le_mul_of_nonneg_left hLocal (by positivity)) hSmall' (by positivity) (by positivity)
      _=_:=by ring
  have hIdentity:d₁*((D/d)^β/K)=(d/D)^(1-β)/density:=by
    have he:D/d=1/x:=by dsimp [x];field_simp [hd.ne',hD.ne']
    rw [he,Real.div_rpow (by norm_num:(0:ℝ)≤1) hx.le,Real.one_rpow,Real.rpow_sub hx,Real.rpow_one]
    dsimp [density]
    field_simp [hKp.ne',hx.ne',hd₁.ne',(Real.rpow_pos_of_pos hx β).ne']
    <;> ring
    dsimp [x];field_simp [hD.ne']
  calc
    _≤4*(2*C+1)*d₂*((D/d)^β/K)*Γ+5*(2*C+1)*F*d₂*((D/d)^β/K)*Γ:=add_le_add hBigEq.le hSmallBound
    _=(4+5*F)*(2*C+1)*d₂*((D/d)^β/K)*Γ:=by ring
    _≤(4+5*F)*(2*C+1)*(J₀*d₁)*((D/d)^β/K)*Γ:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by positivity)) (by positivity)) (by linarith)
    _=(4+5*F)*(2*C+1)*J₀*(d₁*((D/d)^β/K))*Γ:=by ring
    _=_:=by rw [hIdentity];ring

/-- The actual common coarse row threshold (3.97) yields the precise
count ratio used by the recursive scalar transport. -/
theorem wwGlobal_caseC_row_ratio {d D K d₁ M L Mc:ℝ}
    (hd:0<d)(hD:0<D)(hK:0<K)(hd₁:0<d₁)(hL:0<L)
    (hMass:wwGlobalCRowThreshold M L K d₁≤Mc):
    M≤(L*(K*(d/D)/d₁)*(d/D)^(-1:ℝ))*Mc:=by
  have hx:0<d/D:=div_pos hd hD
  have H: d₁*M≤Mc*(L*K):=(div_le_iff₀ (mul_pos hL hK)).mp hMass
  have H':M≤Mc*(L*K)/d₁:=(le_div_iff₀ hd₁).mpr (by simpa [mul_comm] using H)
  apply H'.trans_eq
  rw [Real.rpow_neg hx.le,Real.rpow_one]
  field_simp [hd.ne',hD.ne',hd₁.ne']
  <;> ring

end
end R532.OS29
