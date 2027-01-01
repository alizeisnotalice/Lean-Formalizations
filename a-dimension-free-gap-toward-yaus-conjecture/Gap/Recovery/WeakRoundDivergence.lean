module

public import Gap.Recovery.WeakDisplacementTrace
public import Gap.Recovery.TraceDetection

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

private theorem round_inner_pair_lp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : Amb n → H} (hf : MemLp f 2 (round n)) (hg : MemLp g 2 (round n)) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x,⟪f x,g x⟫_ℝ ∂round n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- The sphere divergence acts on the genuine closed first-order
volume graph by pairing the actual weak derivative with the field. -/
theorem round_weak_divergence_pair (hn : 0 < n)
    {ψ : Amb n → ℝ} {dψ V : Amb n → Amb n} (hψ : VolumeHOne ψ dψ) (hV : ContDiff ℝ ∞ V)
    (hTan : ∀ x,‖x‖ = Real.sqrt n → ⟪V x,x⟫_ℝ = 0) :
    (∫ x,ψ x*divS V x ∂round n) = -(∫ x,⟪dψ x,V x⟫_ℝ ∂round n) := by
  obtain ⟨hP,hD,U,hU,hMass,hGrad⟩ := hψ
  let μ := round n
  have hU₂ (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  have hG₂ (j : ℕ) : MemLp (gradS (U j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hV₂ : MemLp V 2 μ := memLp_roundSupport (round_support n) hV.continuous
  have hR₂ : MemLp (divS V) 2 μ := memLp_roundSupport (round_support n) (contDiff_divS hV).continuous
  have hPL := tendsto_toLp_of_norm_sq_difference hU₂ hP
    (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  have hDL := tendsto_toLp_of_norm_sq_difference hG₂ hD hGrad
  have hPT : Tendsto (fun j => ∫ x,U j x*divS V x ∂μ) atTop (𝓝 (∫ x,ψ x*divS V x ∂μ)) := by
    have he := hPL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hR₂.toLp (divS V)))
    have hEq {f : Amb n → ℝ} (hf : MemLp f 2 μ) :
        ⟪hf.toLp f,hR₂.toLp (divS V)⟫_ℝ = ∫ x,f x*divS V x ∂μ := by
      rw [round_inner_pair_lp hf hR₂]
      simp only [Real.inner_apply,μ]
    have hFun : (fun j => ⟪(hU₂ j).toLp (U j),hR₂.toLp (divS V)⟫_ℝ) =
        fun j => ∫ x,U j x*divS V x ∂μ := funext (fun j => hEq (hU₂ j))
    rwa [hFun,hEq hP] at he
  have hDT : Tendsto (fun j => -(∫ x,⟪gradS (U j) x,V x⟫_ℝ ∂μ)) atTop
      (𝓝 (-(∫ x,⟪dψ x,V x⟫_ℝ ∂μ))) := by
    have he := (hDL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hV₂.toLp V))).neg
    have hEq {f : Amb n → Amb n} (hf : MemLp f 2 μ) :
        -⟪hf.toLp f,hV₂.toLp V⟫_ℝ = -(∫ x,⟪f x,V x⟫_ℝ ∂μ) :=
      congrArg Neg.neg (round_inner_pair_lp hf hV₂)
    have hFun : (fun j => -⟪(hG₂ j).toLp (gradS (U j)),hV₂.toLp V⟫_ℝ) =
        fun j => -(∫ x,⟪gradS (U j) x,V x⟫_ℝ ∂μ) := funext (fun j => hEq (hG₂ j))
    rwa [hFun,hEq hD] at he
  have hEq (j : ℕ) : (∫ x,U j x*divS V x ∂μ) = -(∫ x,⟪gradS (U j) x,V x⟫_ℝ ∂μ) := by
    have hProduct (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪U j x • V x,x⟫_ℝ = 0 := by
      rw [real_inner_smul_left,hTan x hx,mul_zero]
    have hZero := integral_divS_eq_zero hn ((hU j).smul hV) hProduct
    have hDiv : (∫ x,divS (fun y => U j y • V y) x ∂μ) =
        ∫ x,U j x*divS V x + ⟪gradS (U j) x,V x⟫_ℝ ∂μ :=
      integral_congr_ae ((round_support n).mono fun x hx => divS_scalar_mul_tangent (hU j) hV (hTan x hx))
    have hInt : Integrable (fun x => ⟪gradS (U j) x,V x⟫_ℝ) μ := by
      apply (L2.integrable_inner ((hG₂ j).toLp (gradS (U j))) (hV₂.toLp V)).congr
      filter_upwards [(hG₂ j).coeFn_toLp,hV₂.coeFn_toLp] with x hx hy
      rw [hx,hy]
    change (∫ x,divS (fun y => U j y • V y) x ∂μ) = 0 at hZero
    have hInt₁ : Integrable (fun x => U j x*divS V x) μ := (hU₂ j).integrable_mul hR₂
    rw [hDiv,integral_add hInt₁ hInt] at hZero
    exact eq_neg_of_add_eq_zero_left hZero
  exact tendsto_nhds_unique hPT (hDT.congr fun j => (hEq j).symm)

end YauGap.Recovery
