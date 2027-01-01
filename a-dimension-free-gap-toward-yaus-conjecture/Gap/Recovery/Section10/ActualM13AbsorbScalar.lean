module

public import Gap.Angular.CommonMixedAngleFiniteness
public import Gap.Angular.CommonShortSignedBudget

@[expose] public noncomputable section

open Set
open scoped ENNReal

namespace YauGap.Geometry

/-- Scalar absorbing the true short-time mixed angle. The bound used
inside the signed estimate is the finite supremum of the same exterior
angles, not an independently assumed uniform constant. -/
theorem actual_m13_absorb_scalar (I J:ℝ→ℝ≥0∞) {D:ℝ≥0∞}(hD:D<⊤)
    (hFin:∀r∈Ioc (0:ℝ) 1,I r≤D∧J r≤D)
    {A B L E:ℝ}(hA:0≤A)(hB:0≤B)(hL:0≤L)(hE:0≤E)
    (hCompare:∀r∈Ioc (0:ℝ) 1,J r≤2*I r+ENNReal.ofReal A)
    (hSigned:∀M:ℝ,0≤M→(∀r∈Ioc (0:ℝ) 1,J r≤ENNReal.ofReal M)→
      ∀r∈Ioc (0:ℝ) 1,I r≤ENNReal.ofReal (B+L*Real.sqrt (M+E))) :
    let C:=4*B+2*A+4*L^2+E
    ∀r∈Ioc (0:ℝ) 1,J r≤ENNReal.ofReal C ∧
      I r≤ENNReal.ofReal (B+L*Real.sqrt (C+E)) := by
  intro C
  let S:=⨆r:Ioc (0:ℝ) 1,J r.val
  have hS:S≤D:=iSup_le fun r=>(hFin r.val r.property).2
  have hSf:S≠⊤:=ne_of_lt (hS.trans_lt hD)
  let M:=S.toReal
  have hM:0≤M:=ENNReal.toReal_nonneg
  have hTop:∀r∈Ioc (0:ℝ) 1,J r≤ENNReal.ofReal M:=by
    intro r hr
    unfold M
    rw [ENNReal.ofReal_toReal hSf]
    exact le_iSup (fun r:Ioc (0:ℝ) 1=>J r.val) ⟨r,hr⟩
  have hAll:∀r∈Ioc (0:ℝ) 1,J r≤ENNReal.ofReal (2*B+2*L*Real.sqrt (M+E)+A):=by
    intro r hr
    refine (hCompare r hr).trans ((add_le_add (mul_le_mul_right (hSigned M hM hTop r hr) _) le_rfl).trans_eq ?_)
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num),
      ←ENNReal.ofReal_add (by positivity) hA]
    congr 1
    ring
  have hM' : M≤2*B+2*L*Real.sqrt (M+E)+A:=by
    have H:S≤ENNReal.ofReal (2*B+2*L*Real.sqrt (M+E)+A):=iSup_le (fun r=>hAll r.val r.property)
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hSq:Real.sqrt (M+E)^2=M+E:=Real.sq_sqrt (add_nonneg hM hE)
  have hMbound:M≤C:=by
    unfold C
    nlinarith only [hM',hSq,sq_nonneg (Real.sqrt (M+E)-2*L)]
  intro r hr
  exact ⟨(hTop r hr).trans (ENNReal.ofReal_le_ofReal hMbound),
    (hSigned M hM hTop r hr).trans (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add_left hMbound E)) hL) _))⟩

end YauGap.Geometry
