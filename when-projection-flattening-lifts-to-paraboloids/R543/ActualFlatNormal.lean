module

public import R543.ActualSmoothHalfMotion
public import R543.ActualAllJetCompact

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_flat_normal_power {d:ℕ}(γ:ℝ→EVec d){a b t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b)
    (θ:EVec d)(hθ:‖θ‖=1)(hZero:∀j:ℕ,⟪θ,curveJet γ a b (j+1) t₀⟫=0)(N:ℕ):
    ∃C≥ 1,∀t∈Icc a b,|⟪θ,γ t-γ t₀⟫|≤ C*|t-t₀|^N :=by
  let f (j:ℕ)(t:ℝ):EVec d:= (⟪θ,curveJet γ a b j t⟫-if j=0 then ⟪θ,γ t₀⟫ else 0)•θ
  have hC (j:ℕ):ContinuousOn (f j) (Icc a b):=by
    have hInner:ContinuousOn (fun t=>⟪θ,curveJet γ a b j t⟫) (Icc a b):=
      continuousOn_const.inner (curveJet_continuousOn γ hab (hγ j) le_rfl)
    have hDiff:ContinuousOn (fun t=>⟪θ,curveJet γ a b j t⟫-if j=0 then ⟪θ,γ t₀⟫ else 0) (Icc a b):=
      hInner.sub continuousOn_const
    exact hDiff.smul (show ContinuousOn (fun _=>θ) (Icc a b) from continuousOn_const)
  have hD (j:ℕ)(t:ℝ)(ht:t∈Icc a b):HasDerivWithinAt (f j) (f (j+1) t) (Icc a b) t:=by
    unfold f
    have hDer:=((hasDerivWithinAt_const t (Icc a b) θ).inner ℝ (curveJet_hasDerivWithinAt (k:=j+1) (j:=j) γ hab (hγ (j+1)) (by omega) ht)).sub_const (if j=0 then ⟪θ,γ t₀⟫ else 0)
    simpa using hDer.smul_const θ
  have hZ (j:ℕ)(hj:j< N):f j t₀=0:=by
    cases j with
    | zero=>simp [f,curveJet_zero]
    | succ j=>simp [f,hZero j]
  obtain ⟨t,ht,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) ((hC (N+1)).norm)
  let L:=max 1 ‖f (N+1) t‖
  have hL:1≤ L:=le_max_left _ _
  have hLip:∀x∈Icc a b,∀y∈Icc a b,‖f N x-f N y‖≤ L*|x-y|:=by
    intro x hx y hy
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (hD N) (fun z hz=>(hmax hz).trans (le_max_right _ _)) (convex_Icc a b) hy hx
  obtain ⟨V,hV,hVL,_,_,_⟩:=stationary_factor_iterate ht₀ f N (fun j _=>hC j) (fun j _=>hD j)
    hZ (zero_le_one.trans hL) hLip
  have hVcont:=continuousOn_of_real_lipschitz V (Icc a b) (zero_le_one.trans hL) hVL
  obtain ⟨z,hz,hM⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hVcont.norm
  refine ⟨max 1 ‖V z‖,le_max_left _ _,?_⟩
  intro x hx
  have hEq:‖f 0 x‖=|⟪θ,γ x-γ t₀⟫|:=by simp [f,curveJet_zero,norm_smul,hθ,inner_sub_right,Real.norm_eq_abs]
  rw [←hEq,hV x hx,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM hx).trans (le_max_right _ _)) (pow_nonneg (abs_nonneg _) _)

/-- Infinite normal flatness persists at every power in true projected
length coordinates, for the same fixed one-sided arc. -/
theorem actual_flat_graph_power {d:ℕ}(γ:ℝ→EVec d){a b l r t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b)
    (θ:EVec d)(hθ:‖θ‖=1)(hZero:∀j:ℕ,⟪θ,curveJet γ a b (j+1) t₀⟫=0)
    {m:ℕ}(P:HalfMotionData d γ l r t₀ m)(hSub:Icc l r⊆Icc a b)
    (hEnd:l=t₀ ∨ r=t₀)(N:ℕ):
    ∃C≥ 1,∀s∈Icc (halfLeft P) (halfRight P),
      |⟪θ,halfGraph P s-γ t₀⟫|≤ C*|s-halfProjection P t₀|^N :=by
  obtain ⟨Q,hQ,hBound⟩:=actual_flat_normal_power γ hab hγ ht₀ θ hθ hZero ((m+1)*N)
  let C:=max 1 (Q*halfInverseConstant P^((m+1)*N))
  have ht:t₀∈Icc l r:=by rcases hEnd with h|h;rw [←h];exact left_mem_Icc.mpr P.hab.le;rw [←h];exact right_mem_Icc.mpr P.hab.le
  refine ⟨C,le_max_left _ _,?_⟩
  intro s hs
  have hInv:=halfProjection_abs_inverse P (halfInverse_mem P s) ht
  rw [halfInverse_proj,clampReal_eq hs] at hInv
  have hE:=hBound (halfInverse P s) (hSub (halfInverse_mem P s))
  refine hE.trans ?_
  have hPow:=pow_le_pow_left₀ (abs_nonneg _) hInv ((m+1)*N)
  refine (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hQ)).trans ?_
  rw [mul_pow,←Real.rpow_natCast (|s-halfProjection P t₀|^(1/(m+1:ℝ))),←Real.rpow_mul (abs_nonneg _)]
  have he:(1/(m+1:ℝ))*((↑((m+1)*N):ℝ))=(N:ℝ):=by push_cast;field_simp <;> ring
  rw [he,Real.rpow_natCast,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) _)

end
end R543.Actual
