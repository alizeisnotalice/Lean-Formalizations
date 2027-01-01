module
public import Gap.Recovery.ActualPhaseP31BorelTensorHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

structure ActualWeakFisher (T : Amb n→End n) (D : Amb n→Amb n) (J : Amb n→ℝ) : Prop where
  positive : ∀ᵐ x ∂round n, ∀ v, 0≤⟪T x v,v⟫_ℝ
  nonneg : ∀ᵐ x ∂round n, 0≤J x
  bound : ∀ᵐ x ∂round n, ∀ v, ⟪D x,v⟫_ℝ^2≤⟪T x v,v⟫_ℝ*J x

theorem ActualWeakFisher.rotate (hn : 0<n) {l : ℝ} (hl : 0<l)
    {T : Amb n→End n} {D : Amb n→Amb n} {J : Amb n→ℝ}
    (hT : Measurable T) (hD : Measurable D) (hJ : Measurable J)
    (hiT : Integrable (fun x=>Geometry.tensorCoordinates (T x)) (round n))
    (hiD : Integrable D (round n)) (hiJ : Integrable J (round n))
    (h : ActualWeakFisher T D J) :
    ActualWeakFisher (tensorRotationHeat hn l.toNNReal T) (vectorRotationHeat hn l.toNNReal D)
      (scalarRotationHeat hn l.toNNReal J) := by
  let ν := tensorHeatLaw n hn l.toNNReal
  have h1:=rotation_ae hn l.toNNReal h.positive
  have h2:=rotation_ae hn l.toNNReal h.nonneg
  have h3:=rotation_ae hn l.toNNReal h.bound
  refine ⟨?_,?_,?_⟩
  · filter_upwards [round_support n,h1] with x hx h
    intro v
    rw [actual_tensor_heat_pair hn hl hT hiT hx]
    exact integral_nonneg_of_ae (h.mono fun g hg=>hg _)
  · exact h2.mono fun _ hx=>integral_nonneg_of_ae hx
  · filter_upwards [round_support n,h1,h2,h3] with x hx hp hn' hb
    intro v
    rw [actual_vector_heat_pair hn hl hD hiD hx,actual_tensor_heat_pair hn hl hT hiT hx,scalarRotationHeat]
    let A := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
    have hA : Integrable (fun j : TensorRotationGroup n=>⟪T ((j:End n) x) ((j:End n) v),(j:End n) v⟫_ℝ) ν := by
      apply (A.integrable_comp (actual_tensor_orbit_integrable hn hl hT hiT hx)).congr
      apply ae_of_all
      intro j
      let G := Unitary.linearIsometryEquiv j
      change ⟪v,rotateTensor j T x v⟫_ℝ=_
      rw [rotateTensor_apply]
      change ⟪v,G.symm (T (G x) (G v))⟫_ℝ=⟪T (G x) (G v),G v⟫_ℝ
      rw [←G.inner_map_map,G.apply_symm_apply,real_inner_comm]
    have hC : Integrable (fun j : TensorRotationGroup n=>⟪D ((j:End n) x),(j:End n) v⟫_ℝ) ν := by
      apply ((innerSL ℝ v).integrable_comp (actual_vector_orbit_integrable hn hl hD hiD hx)).congr
      apply ae_of_all
      intro j
      let G := Unitary.linearIsometryEquiv j
      change ⟪v,G.symm (D (G x))⟫_ℝ=⟪D (G x),G v⟫_ℝ
      rw [←G.inner_map_map,G.apply_symm_apply,real_inner_comm]
    apply average_cs hA (integrable_round_heat_orbit hn hl hJ hiJ hx) hC
    filter_upwards [hp,hn',hb] with j hp hn' hb
    exact ⟨hp _,hn',hb _⟩

/-- The physical weak first jet has the same projected Fisher inequality
as the smooth divergence, including the actual zero convention. -/
theorem actual_weak_source_fisher {ρ w : Amb n→ℝ} {A : Amb n→End n}
    {dw : Amb n→Amb n} (pair : SmoothPair ρ A)
    (hw : ∀ᵐ x ∂round n, 0≤w x)
    (hz : ∀ᵐ x ∂round n, w x=0→dw x=0) :
    ActualWeakFisher (stressSource ρ A w) (fun x=>ρ x • A x (dw x))
      (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [round_support n,hw] with x hx hw
    intro v
    change 0≤⟪(ρ x*w x) • A x v,v⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le hw) ((pair.2.2.2 x hx).2.1.2.2.1 v)
  · filter_upwards [round_support n,hw] with x hx hw
    exact mul_nonneg (pair.2.2.2 x hx).1.le (div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) hw)
  · filter_upwards [round_support n,hw,hz] with x hx hw hz
    intro v
    obtain ⟨hρ,ha,_⟩ := pair.2.2.2 x hx
    change ⟪ρ x • A x (dw x),v⟫_ℝ^2≤
      ⟪(ρ x*w x) • A x v,v⟫_ℝ*(ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x))
    rw [real_inner_smul_left,real_inner_smul_left,mul_pow]
    rcases hw.eq_or_lt with h0|hpos
    · rw [hz h0.symm]
      simp [←h0]
    · have hc := positiveSymmetric_CS (A x) ha.2.1 ha.2.2.1 (dw x) v
      apply (mul_le_mul_of_nonneg_left hc (sq_nonneg (ρ x))).trans
      exact le_of_eq (by field_simp)

end YauGap.Recovery
