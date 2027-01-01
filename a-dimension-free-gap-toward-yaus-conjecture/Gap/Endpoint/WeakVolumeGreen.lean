module

public import Gap.Angular.WeakHOneProduct
public import Gap.Endpoint.WeakRoundChain

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- Green's identity on the first-order volume graph, with a true smooth
test and a strong approximation of both weak coordinates. -/
theorem volumeHOne_round_green (hn : 0 < n) {u : Amb n → ℝ} {du : Amb n → Amb n}
    (hu : VolumeHOne u du) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, u x*lapS g x ∂round n) = -(∫ x, ⟪du x,gradS g x⟫_ℝ ∂round n) := by
  obtain ⟨hu,hd,f,hf,hValue,hDeriv⟩ := hu
  let μ := round n
  have hLp (j : ℕ) : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
  have hD (j : ℕ) : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  let U j := (hLp j).toLp (f j)
  let DU j := (hD j).toLp (gradS (f j))
  let uL := hu.toLp u
  let duL := hd.toLp du
  have hU : Tendsto U atTop (𝓝 uL) :=
    tendsto_toLp_of_norm_sq_difference hLp hu (by simpa only [Real.norm_eq_abs,sq_abs] using hValue)
  have hDU : Tendsto DU atTop (𝓝 duL) := tendsto_toLp_of_norm_sq_difference hD hd hDeriv
  have hLap : MemLp (lapS g) 2 μ := memLp_roundSupport (round_support n) (Geometry.contDiff_lapS hg).continuous
  have hGrad : MemLp (gradS g) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous
  let L := hLap.toLp (lapS g)
  let G := hGrad.toLp (gradS g)
  have he₁ {u' : Amb n → ℝ} {hu' : MemLp u' 2 μ} :
      ⟪hu'.toLp u',L⟫_ℝ = ∫ x, u' x*lapS g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu'.coeFn_toLp,hLap.coeFn_toLp] with x h₁ h₂
    change ⟪hu'.toLp u' x,hLap.toLp (lapS g) x⟫_ℝ = _
    simp only [h₁,h₂,RCLike.inner_apply,RCLike.conj_to_real,mul_comm]
  have he₂ {du' : Amb n → Amb n} {hu' : MemLp du' 2 μ} :
      ⟪hu'.toLp du',G⟫_ℝ = ∫ x, ⟪du' x,gradS g x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu'.coeFn_toLp,hGrad.coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂]
  have hGreen (j : ℕ) : ⟪U j,L⟫_ℝ = -⟪DU j,G⟫_ℝ := by
    rw [he₁,he₂]
    have hh := congrArg Neg.neg (round_green hn hg (hf j))
    simpa only [neg_neg,real_inner_comm (gradS g _) (gradS (f j) _)] using hh.symm
  have hL := hU.inner (𝕜 := ℝ) (tendsto_const_nhds (x := L))
  have hR := (hDU.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G))).neg
  have hEq := tendsto_nhds_unique hL (hR.congr fun j => (hGreen j).symm)
  change ⟪hu.toLp u,L⟫_ℝ = -⟪hd.toLp du,G⟫_ℝ at hEq
  rw [he₁,he₂] at hEq
  exact hEq

end YauGap.Endpoint
