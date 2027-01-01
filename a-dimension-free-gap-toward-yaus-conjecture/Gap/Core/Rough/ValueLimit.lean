module
public import Gap.Core.Rough.Identification

/-! # The physical representative is preserved under approximation -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}

theorem value_limit (hn : 0 < n) (H : Window V T r)
    (hm : Measurable F) (hF : MemLp F 2 (law T n))
    {G : ℕ → Path n} (hG : ∀ k, Regular V B T (G k))
    {J : ℕ → JetLp n} (ho : ∀ k, value (J k) =ᵐ[round n] potential T r (G k))
    (he : Tendsto (fun k => error T (G k) F) atTop (𝓝 0)) (hk : Tendsto J atTop (𝓝 K)) :
    value K =ᵐ[round n] potential T r F := by
  let P := WithLp.fstL 2 ℝ ℝ (Amb n)
  let L := P.compLpL 2 (round n)
  have h : Tendsto (fun k => L (J k)) atTop (𝓝 (L K)) := (L.continuous.tendsto _).comp hk
  have hf := potential_mem hn H hm hF
  have hg (k : ℕ) := potential_mem hn H (hG k).meas (hG k).square
  have hh : Tendsto (fun k => ∫ x, ‖potential T r (G k) x-potential T r F x‖^2 ∂round n)
      atTop (𝓝 0) := by
    simp only [Real.norm_eq_abs,sq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k =>
        potential_distance hn H (hG k).meas (hG k).square hm hF)
  have hL (k : ℕ) : L (J k) = (hg k).toLp (potential T r (G k)) :=
    Lp.ext (((P.coeFn_compLpL (J k)).trans (ho k)).trans (hg k).coeFn_toLp.symm)
  have hEq : L K = hf.toLp (potential T r F) :=
    tendsto_nhds_unique (h.congr hL) (tendsto_toLp_of_norm_sq_difference hg hf hh)
  have hP : ⇑(L K) =ᵐ[round n] value K := P.coeFn_compLpL K
  rw [hEq] at hP
  exact hP.symm.trans hf.coeFn_toLp

end YauGap.Rough
