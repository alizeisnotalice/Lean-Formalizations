module

public import Gap.Recovery.ActualRecoveryM25UniformAssembly
public import Gap.Endpoint.ClippingListEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Geometry Moving Endpoint Selection MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace

variable {n : ℕ}

theorem recovery_seminorm_add_sq (N : Seminorm ℝ (Amb n)) (u v : Amb n) :
    N (u+v)^2≤2*(N u^2+N v^2) := by
  have h := pow_le_pow_left₀ (apply_nonneg N _) (map_add_le_add N u v) 2
  linarith only [h,sq_nonneg (N u-N v)]

theorem RecoveryFactorJet.mul_seminorm_gradient_bound (u v : RecoveryFactorJet n)
    (N : Seminorm ℝ (Amb n)) (x : Amb n) :
    N ((u.mul v).gradient x)^2 ≤ 2*(N (u.gradient x)^2+N (v.gradient x)^2) := by
  change N (v.value x • u.gradient x+u.value x • v.gradient x)^2 ≤ _
  refine (recovery_seminorm_add_sq N _ _).trans ?_
  have hu : N (u.value x • v.gradient x) ≤ N (v.gradient x) := by
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (u.bounds x).1]
    exact mul_le_of_le_one_left (apply_nonneg N _) (u.bounds x).2
  have hv : N (v.value x • u.gradient x) ≤ N (u.gradient x) := by
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (v.bounds x).1]
    exact mul_le_of_le_one_left (apply_nonneg N _) (v.bounds x).2
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (apply_nonneg N _) hv 2) (pow_le_pow_left₀ (apply_nonneg N _) hu 2)) (by norm_num)

theorem recovery_seminorm_smul_gradient_bound (N : Seminorm ℝ (Amb n))
    (a : ℝ) (x : Amb n) {D : ℝ} (ha : |a|≤D) :
    N (a • x)^2≤D^2*N x^2 := by
  rw [map_smul_eq_mul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)

/-- The genuine five-coordinate jet controls every pointwise Hilbert
seminorm, including the intrinsic stress energy; the same dimension-free
window constant is selected before the stress. -/
theorem RecoveryWindow.jet_seminorm_gradient_budget (w : RecoveryWindow) (hw : w.Valid) :
    ∃ C > 0, ∀ {n : ℕ} (N : Seminorm ℝ (Amb n)) (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
      (hC : ∀ i,VolumeHOne (fun x => c x i) (fun x => dc x i)) (x : Amb n),
      (N ((w.jet hw c dc hC).gradient x))^2 ≤
        C*((N (dc x 0))^2+(N (dc x 1))^2+(N (dc x 2))^2+(N (dc x 3))^2+(N (dc x 4))^2) := by
  obtain ⟨D₀,hD₀,hA⟩ := recovery_plateau_deriv_bound hw.1 hw.2.1
  obtain ⟨D₁,hD₁,hB⟩ := risingCutoff_deriv_bound hw.2.2.1
  obtain ⟨D₂,hD₂,hM⟩ := risingCutoff_deriv_bound hw.2.2.2.1
  obtain ⟨D₃,hD₃,hT⟩ := recovery_plateau_deriv_bound hw.2.2.2.2.1 hw.2.2.2.2.2
  let D := 1+D₀^2+D₁^2+D₂^2+D₃^2
  refine ⟨64*D,by unfold D; positivity,?_⟩
  intro n N c dc hC x
  let u := RecoveryFactorJet.plateau (hC 0) hw.1 hw.2.1
  let v := RecoveryFactorJet.rising (hC 1) hw.2.2.1
  let z := RecoveryFactorJet.rising (hC 2) hw.2.2.1
  let m := RecoveryFactorJet.descending (hC 3) hw.2.2.2.1
  let t := RecoveryFactorJet.plateau (hC 4) hw.2.2.2.2.1 hw.2.2.2.2.2
  have hu : (N (u.gradient x))^2 ≤ D₀^2*(N (dc x 0))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hA _)
  have hv : (N (v.gradient x))^2 ≤ D₁^2*(N (dc x 1))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hB _)
  have hz : (N (z.gradient x))^2 ≤ D₁^2*(N (dc x 2))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hB _)
  have hm : (N (m.gradient x))^2 ≤ D₂^2*(N (dc x 3))^2 := by
    apply recovery_seminorm_smul_gradient_bound N
    rw [(((risingCutoff_smooth w.m₀ w.m₁).differentiable (by simp) (c x 3)).hasDerivAt.const_sub (1:ℝ)).deriv,abs_neg]
    exact hM _
  have ht : (N (t.gradient x))^2 ≤ D₃^2*(N (dc x 4))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hT _)
  let W := u.mul (v.mul v)
  let Y := W.mul (z.mul z)
  let Q := Y.mul (m.mul m)
  have hvv := v.mul_seminorm_gradient_bound v N x
  have hzz := z.mul_seminorm_gradient_bound z N x
  have hmm := m.mul_seminorm_gradient_bound m N x
  have hW := u.mul_seminorm_gradient_bound (v.mul v) N x
  have hY := W.mul_seminorm_gradient_bound (z.mul z) N x
  have hQ := Y.mul_seminorm_gradient_bound (m.mul m) N x
  have hFinal := Q.mul_seminorm_gradient_bound t N x
  change (N ((Q.mul t).gradient x))^2 ≤ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hd₀ : D₀^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₁,sq_nonneg D₂,sq_nonneg D₃]
  have hd₁ : D₁^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₂,sq_nonneg D₃]
  have hd₂ : D₂^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₃]
  have hd₃ : D₃^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₂]
  nlinarith only [hvv,hzz,hmm,hW,hY,hQ,hFinal,hu,hv,hz,hm,ht,
    mul_le_mul_of_nonneg_right hd₀ (sq_nonneg (N (dc x 0))),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg (N (dc x 1))),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg (N (dc x 2))),
    mul_le_mul_of_nonneg_right hd₂ (sq_nonneg (N (dc x 3))),
    mul_le_mul_of_nonneg_right hd₃ (sq_nonneg (N (dc x 4))),
    mul_nonneg hD (sq_nonneg (N (dc x 0))),mul_nonneg hD (sq_nonneg (N (dc x 1))),
    mul_nonneg hD (sq_nonneg (N (dc x 2))),mul_nonneg hD (sq_nonneg (N (dc x 3))),mul_nonneg hD (sq_nonneg (N (dc x 4)))]

theorem RecoveryWindow.jet_stress_gradient_budget (w : RecoveryWindow) (hw : w.Valid) :
    ∃ C>0,∀ {n : ℕ} (c : Amb n→Fin 5→ℝ) (dc : Amb n→Fin 5→Amb n)
      (hC : ∀ i,VolumeHOne (fun x=>c x i) (fun x=>dc x i))
      (x : Amb n) (A : End n) (hA : Admissible x A),
      ⟪A ((w.jet hw c dc hC).gradient x),(w.jet hw c dc hC).gradient x⟫_ℝ≤
      C*(⟪A (dc x 0),dc x 0⟫_ℝ+⟪A (dc x 1),dc x 1⟫_ℝ+
        ⟪A (dc x 2),dc x 2⟫_ℝ+⟪A (dc x 3),dc x 3⟫_ℝ+⟪A (dc x 4),dc x 4⟫_ℝ) := by
  obtain ⟨C,hC,h⟩ := w.jet_seminorm_gradient_budget hw
  refine ⟨C,hC,?_⟩
  intro n c dc hC x A hA
  let B : Amb n→ₗ[ℝ] Amb n→ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (pullInner A (ContinuousLinearMap.id ℝ (Amb n))).toLinearMap
  have hB (u v : Amb n) : B u v=⟪A u,v⟫_ℝ := rfl
  let N := quadraticSeminorm B (fun u v => by rw [hB,hB,hA.2.1 u v,real_inner_comm]) hA.2.2.1
  have hN (u : Amb n) : N u^2=⟪A u,u⟫_ℝ := by
    change Real.sqrt (B u u)^2=_
    rw [hB,Real.sq_sqrt (hA.2.2.1 u)]
  simpa only [hN] using h N c dc hC x

end YauGap.Recovery
