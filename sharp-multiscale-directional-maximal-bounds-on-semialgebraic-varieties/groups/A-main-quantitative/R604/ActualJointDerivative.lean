module
public import R604.ActualSmoothCutoffPositive
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section

theorem line_packet_linear_derivative {d:ℕ} (φ:LinePacket)
    (L:Ambient d→L[ℝ] ℝ) (j:ℕ) (x:Ambient d):
    ‖iteratedFDeriv ℝ j (fun y=>φ (L y)) x‖≤
      SchwartzMap.seminorm ℝ 0 j φ*‖L‖^j:=by
  rw [show (fun y:Ambient d=>φ (L y))=Function.comp (φ:ℝ→ℂ) (L:Ambient d→ℝ) by rfl,
    L.iteratedFDeriv_comp_right (φ.smooth ⊤) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ j _) (by positivity)

theorem finite_product_derivative_uniform {d:ℕ} {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (N:ℕ) {A:ℝ} (hA:0≤A) (f:ι→Ambient d→ℂ)
    (hSmooth:∀i∈I,ContDiff ℝ ∞ (f i))
    (hBound:∀i∈I,∀j≤N,∀x,‖iteratedFDeriv ℝ j (f i) x‖≤A):
    ∀j≤N,∀x,‖iteratedFDeriv ℝ j (fun y=>∏i∈I,f i y) x‖≤
      ∑p∈I.sym j, ((p:Multiset ι).countPerms:ℝ)*A^I.card:=by
  intro j hj x
  have h:=norm_iteratedFDeriv_prod_le hSmooth (x:=x) (n:=j) (by simp)
  change ‖iteratedFDeriv ℝ j (fun y=>∏i∈I,f i y) x‖≤_ at h
  apply h.trans
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) 
  intro i hi
  apply hBound i hi
  exact (Multiset.count_le_card i p).trans (by simpa using hj)

/-- Uniform all-point derivative bounds for a fixed finite product of
Schwartz factors composed with bounded real linear functionals. -/
theorem finite_linear_packet_derivative_uniform (d:ℕ) {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (φ:ι→LinePacket) (N:ℕ) (Q:ℝ) (hQ:0≤Q):
    ∃A:ℝ,0≤A∧∀L:ι→Ambient d→L[ℝ] ℝ,
      (∀i∈I,‖L i‖≤Q)→∀j≤N,∀x,
      ‖iteratedFDeriv ℝ j (fun y=>∏i∈I,φ i (L i y)) x‖≤A:=by
  let C:ℝ:=1+∑i∈I,∑j∈Finset.range (N+1),SchwartzMap.seminorm ℝ 0 j (φ i)*Q^j
  have hC:0≤C:=by dsimp [C];positivity
  let A:ℝ:=∑j∈Finset.range (N+1),∑p∈I.sym j,((p:Multiset ι).countPerms:ℝ)*C^I.card
  refine ⟨A,by dsimp [A];positivity,fun L hL j hj x=>?_⟩
  apply (finite_product_derivative_uniform I N hC (fun i y=>φ i (L i y))
    (fun i hi=>((φ i).smooth ⊤).comp (L i).contDiff) ?_ j hj x).trans
  · change _≤A
    exact Finset.single_le_sum (f:=fun j=>∑p∈I.sym j,((p:Multiset ι).countPerms:ℝ)*C^I.card)
      (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))
  · intro i hi j hj x
    apply (line_packet_linear_derivative (φ i) (L i) j x).trans
    have H:SchwartzMap.seminorm ℝ 0 j (φ i)*‖L i‖^j≤SchwartzMap.seminorm ℝ 0 j (φ i)*Q^j:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL i hi) _) (apply_nonneg _ _)
    apply H.trans
    have H1:SchwartzMap.seminorm ℝ 0 j (φ i)*Q^j≤∑k∈Finset.range (N+1),SchwartzMap.seminorm ℝ 0 k (φ i)*Q^k:=
      Finset.single_le_sum (f:=fun k:ℕ=>SchwartzMap.seminorm ℝ 0 k (φ i)*Q^k) (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))
    have H2:(∑k∈Finset.range (N+1),SchwartzMap.seminorm ℝ 0 k (φ i)*Q^k)≤
       ∑l∈I,∑k∈Finset.range (N+1),SchwartzMap.seminorm ℝ 0 k (φ l)*Q^k:=
      Finset.single_le_sum (f:=fun l=>∑k∈Finset.range (N+1),SchwartzMap.seminorm ℝ 0 k (φ l)*Q^k) (fun _ _=>by positivity) hi
    dsimp [C]
    linarith [H1.trans H2]

end
end R604
