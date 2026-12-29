module
public import R532.ActualWWPositiveGamma
public import R532.ActualRWUniformOpenAD

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual grid-to-area receiver: a single representative disk
per occupied physical tube-cell, and nine genuinely disjoint colors.
The original full row area is bounded by its own disk sum. -/
theorem ww_actual_grid_gamma_area {δ s t η ε c Γ:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hη:0 ≤ η)(hc:0 < c)(hΓ:1 ≤ Γ)
    (P:Finset GridPoint)(L:GridPoint → Finset TubeLabel)(w:GridPoint → TubeLabel → ℂ)
    {M:ℕ}(hM:0 < M)(hDeg:∀p∈P,(L p).card=M)
    (hRow:(M:ℝ) ≤ δ^(-s-η))(hGamma:(M:ℝ)*δ^(min t (2-t)) ≤ Γ)
    (hBound:c*δ^(t-rwFurstenbergExponent s t+ε)*(M:ℝ)*P.card ≤ (P.biUnion L).card)
    (E:Set ℂ)(hE:(volume:Measure ℂ) E≠⊤)
    (hCell:∀p∈P,∀v∈L p,wwPlaneCell δ v (w p v))
    (hDisk:∀p∈P,∀v∈L p,ball (w p v) δ⊆E):
    (c/9)*δ^(ε+η/2)*((M:ℝ)*δ)^(1/2:ℝ)*δ^((t-1)/2)*Γ^(-1/2:ℝ)*
      (∑p∈P,(volume:Measure ℂ).real (wwGridRowShade δ (L p) (w p))) ≤ (volume:Measure ℂ).real E:=by
  let T:=P.biUnion L
  let W:=fun a:TubeLabel=>if ha:a∈T then w (Finset.mem_biUnion.mp ha).choose a else 0
  have hW:∀a∈T,wwPlaneCell δ a (W a):=by
    intro a ha
    dsimp[W];rw [dif_pos ha];exact hCell _ (Finset.mem_biUnion.mp ha).choose_spec.1 a (Finset.mem_biUnion.mp ha).choose_spec.2
  have hWD:∀a∈T,ball (W a) δ⊆E:=by
    intro a ha
    dsimp[W];rw [dif_pos ha];exact hDisk _ (Finset.mem_biUnion.mp ha).choose_spec.1 a (Finset.mem_biUnion.mp ha).choose_spec.2
  have hArea:=ww_actual_grid_area_lower hδ T W hW E hE hWD
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  have hMult:=ww_actual_gamma_multiplier hδ hδ1 hη hM0 hΓ hRow hGamma
  have hUp:(∑p∈P,(volume:Measure ℂ).real (wwGridRowShade δ (L p) (w p)))  ≤  Real.pi*δ^2*(M:ℝ)*P.card:=by
    calc
      _ ≤ ∑p∈P,Real.pi*δ^2*(M:ℝ):=Finset.sum_le_sum (fun p hp=>by
        rw [←hDeg p hp];exact wwGridRowShade_area_upper hδ (L p) (w p))
      _=_:=by simp [nsmul_eq_mul];ring
  calc
    _ ≤ (c/9)*δ^(ε+η/2)*((M:ℝ)*δ)^(1/2:ℝ)*δ^((t-1)/2)*Γ^(-1/2:ℝ)*
      (Real.pi*δ^2*(M:ℝ)*P.card):=mul_le_mul_of_nonneg_left hUp (by positivity)
    _=(c*δ^ε)*(δ^(η/2)*((M:ℝ)*δ)^(1/2:ℝ)*δ^((t-1)/2)*Γ^(-1/2:ℝ))*
      ((Real.pi*δ^2)/9)*M*P.card:=by rw [Real.rpow_add hδ];ring
    _ ≤ (c*δ^ε)*δ^(t-rwFurstenbergExponent s t)*((Real.pi*δ^2)/9)*M*P.card:=by
      gcongr <;> positivity
    _=((Real.pi*δ^2)/9)*(c*δ^(t-rwFurstenbergExponent s t+ε)*(M:ℝ)*P.card):=by rw [Real.rpow_add hδ];ring
    _ ≤ _:=((mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ (Real.pi*δ^2)/9)).trans_eq (by
      change ((Real.pi*δ^2)/9)*(T.card:ℝ)=Real.pi*δ^2*(T.card:ℝ)/9
      ring)).trans hArea

theorem wwGridRows_incidence (δ:ℝ)(P:Finset GridPoint)(L:GridPoint → Finset TubeLabel)
    (z:GridPoint → ℝ×ℝ)(w:GridPoint → TubeLabel → ℂ)
    (hz:∀p∈P,z p∈rwCell δ p)
    (hCell:∀p∈P,∀a∈L p,wwPlaneCell δ a (w p a))
    (hLine:∀p∈P,∀a∈L p,(z p).2=(w p a).re*(z p).1+(w p a).im):
    ∀p∈P,∀a∈L p,rwIncident δ p a:=by
  intro p hp a ha
  have hW:=hCell p hp a ha
  exact ⟨rwComplexPoint (z p),⟨z p,hz p hp,rfl⟩,((w p a).re,(w p a).im),
    ⟨⟨hW.1,hW.2.1⟩,⟨hW.2.2.1,hW.2.2.2⟩⟩,hLine p hp a ha⟩

end
end R532.OS29
