module
public import Gap.Recovery.ActualPhaseP31WeakTransferCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ}

/-- Support estimate for the exact weak first derivatives, with no
smoothness or topological support assumption. -/
theorem weak_transfer_support_point {x : Amb n} {A : End n} (ha : Admissible x A)
    {M W f g : ℝ} {df dg dL : Amb n} (hM : 0≤M) (hW : 0≤W)
    (hg : (g=0 ∧ dg=0) ∨ 1≤M*W) (hf : |f|≤M) (hgb : |g|≤M) :
    ⟪A (f • dg-g • df),dL⟫_ℝ≤
      M*(⟪A dg,dg⟫_ℝ+⟪A df,df⟫_ℝ+2*M*(W*⟪A dL,dL⟫_ℝ)) := by
  have h₁:=ha.2.2.1 dg
  have h₂:=ha.2.2.1 df
  have h₃:=ha.2.2.1 dL
  rcases hg with hg|hw
  · rw [hg.1,hg.2,smul_zero,zero_smul,sub_zero,map_zero,inner_zero_left]
    rw [inner_zero_left,zero_add]
    exact mul_nonneg hM (add_nonneg h₂ (mul_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg hW h₃)))
  rw [map_sub,map_smul,map_smul,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have h (v : Amb n) (a : ℝ) (hA : |a|≤M) :
      |a*⟪A v,dL⟫_ℝ|≤M*(⟪A v,v⟫_ℝ+⟪A dL,dL⟫_ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),abs_mul,mul_comm _ 2,mul_left_comm]
    exact mul_le_mul hA (quadratic_pair ha _ _) (by positivity) hM
  have hl:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw h₃) hM
  linarith only [(abs_le.mp (h dg f hf)).2,(abs_le.mp (h df g hgb)).1,
    hl,mul_nonneg hM h₁,mul_nonneg hM h₂,mul_nonneg hM h₃]

/-- Original M22 current absorption at an arbitrary physical point.
The residual is exactly (input−marker)/δ, including the weak derivative. -/
theorem weak_transfer_current_point {x : Amb n} {A P : End n} (ha : Admissible x A)
    {ρ M W f l g b w δ J : ℝ} {df dL dg db dw dP : Amb n}
    (hρ : 0≤ρ) (hδ : 0<δ) (hM : 0≤M) (hW : 0≤W)
    (hf : |f|≤M) (hl : |l|≤M) (hg : |g|≤M) (hw : |w|≤M)
    (heq : δ*b=g-f) (hdeq : δ • db=dg-df)
    (hSup : (g=0 ∧ dg=0)∨1≤M*W)
    (hJ : 0≤J) (hP : 0≤⟪P df,df⟫_ℝ)
    (hFish : ⟪dP,df⟫_ℝ^2≤⟪P df,df⟫_ℝ*J) :
    let Y := f • dL-l • df
    let de := w • df+f • dw-(b • dL+l • db)
    ⟪ρ • A db,Y⟫_ℝ+⟪ρ • A de,df⟫_ℝ-f*⟪dP,df⟫_ℝ-⟪P df,df⟫_ℝ+
      (1/2)*⟪P df,df⟫_ℝ≤
      2*M*(ρ*⟪A dw,dw⟫_ℝ+ρ*⟪A df,df⟫_ℝ)+(M^2/2)*J+
      δ⁻¹*M*ρ*(⟪A dg,dg⟫_ℝ+⟪A df,df⟫_ℝ+2*M*(W*⟪A dL,dL⟫_ℝ))+
      M*ρ*(⟪A db,db⟫_ℝ+⟪A df,df⟫_ℝ) := by
  let Y:=f • dL-l • df
  let de:=w • df+f • dw-(b • dL+l • db)
  have hA (v : Amb n) : 0≤⟪A v,v⟫_ℝ:=ha.2.2.1 _
  have hCur : ρ*f*⟪A dw,df⟫_ℝ+ρ*w*⟪A df,df⟫_ℝ≤
      2*M*(ρ*⟪A dw,dw⟫_ℝ+ρ*⟪A df,df⟫_ℝ) := by
    have hC := (le_abs_self _).trans (skew_le (hA dw) (hA df) (quadratic_pair ha _ _) hf
      (show |-w|≤M by rwa [abs_neg]))
    have hEq : f*⟪A dw,df⟫_ℝ-(-w)*⟪A df,df⟫_ℝ=f*⟪A dw,df⟫_ℝ+w*⟪A df,df⟫_ℝ:=by ring
    rw [hEq] at hC
    nlinarith only [mul_le_mul_of_nonneg_left hC hρ]
  have hRot:=rotate_young hJ hP hFish hf
  have hSupport:=weak_transfer_support_point ha hM hW hSup hf hg (df:=df) (dL:=dL)
  have hEqV : f • db-b • df=δ⁻¹ • (f • dg-g • df) := by
    have hb : b=δ⁻¹*(g-f) := by rw [←heq,←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
    have hdb : db=δ⁻¹ • (dg-df) := by rw [←hdeq,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
    rw [hb,hdb]
    simp only [smul_sub,smul_smul,mul_sub]
    module
  have hLast : -2*ρ*l*⟪A db,df⟫_ℝ≤M*ρ*(⟪A db,db⟫_ℝ+⟪A df,df⟫_ℝ) := by
    have hv := mul_le_mul hl (quadratic_pair ha db df) (by positivity) hM
    have hAbs : -2*l*⟪A db,df⟫_ℝ≤ |l| * (2 * |⟪A db,df⟫_ℝ|) := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      norm_num
      ring_nf
      exact le_rfl
    have := mul_le_mul_of_nonneg_left (hAbs.trans hv) hρ
    nlinarith only [this]
  have hMain : ⟪ρ • A db,Y⟫_ℝ+⟪ρ • A de,df⟫_ℝ=
      ρ*f*⟪A dw,df⟫_ℝ+ρ*w*⟪A df,df⟫_ℝ+
      ρ*δ⁻¹*⟪A (f • dg-g • df),dL⟫_ℝ-2*ρ*l*⟪A db,df⟫_ℝ := by
    have hp:⟪A (f • db-b • df),dL⟫_ℝ=δ⁻¹*⟪A (f • dg-g • df),dL⟫_ℝ:=by
      rw [hEqV,map_smul,real_inner_smul_left]
    simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left] at hp
    unfold Y de
    simp only [map_sub,map_smul,map_add,inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [ha.2.1 dL df,real_inner_comm (A df) dL]
    nlinarith only [congrArg (fun z:ℝ=>ρ*z) hp]
  change _+_ - _ - _ + _≤_
  rw [hMain]
  have hS:=mul_le_mul_of_nonneg_left hSupport (mul_nonneg hρ (inv_nonneg.mpr hδ.le))
  linarith only [hCur,hRot,hLast,hS]

end YauGap.Recovery
