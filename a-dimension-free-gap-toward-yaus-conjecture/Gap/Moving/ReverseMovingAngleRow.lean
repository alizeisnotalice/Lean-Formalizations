module

public import Gap.Core.Comparison.Replacement

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Comparison

open YauGap.Transfer YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Moving

variable {η : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same rotation displacement bounds the reverse angle replacement.
This controls the small relative loss in the signed time-energy identity. -/
theorem line_gap_transport_reverse (hη : 0 < η) (R : E ≃ₗᵢ[ℝ] E) {x a b : E}
    (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hxa : ⟪x,a⟫_ℝ = 0) (hyb : ⟪R x,b⟫_ℝ = 0) :
    lineGap (R a) b ≤ (1+η)*lineGap (bivector x a) (bivector (R x) b) +
      4*(1+η⁻¹)*(‖R x-x‖^2+‖R a-a‖^2) := by
  have hy := (R.norm_map x).trans hx
  have h1 := norm_bivector_of_unit_orthogonal hx ha hxa
  have h2 := norm_bivector_of_unit_orthogonal hy ((R.norm_map a).trans ha)
    ((R.inner_map_map x a).trans hxa)
  have h3 := norm_bivector_of_unit_orthogonal hy hb hyb
  have hh := gap_split hη h2 h1 h3
  rw [bivector_lineGap_at hy hyb,lineGap_comm (bivector (R x) (R a)) (bivector x a)] at hh
  have hm := norm_bivector_sub_le (x := x) (w := R a) ha hy
  have hs := (norm_lineTensor_sub_le h1 h2).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hv := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [norm_lineTensor_sub_sq h1 h2,norm_sub_rev x (R x),norm_sub_rev a (R a)] at hv
  have he : lineGap (bivector x a) (bivector (R x) (R a)) ≤
      4*(‖R x-x‖^2+‖R a-a‖^2) := by
    linarith only [hv,sq_nonneg (‖R x-x‖-‖R a-a‖)]
  linarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+η⁻¹)]

variable {n : ℕ} {ρ f : Amb n → ℝ} {A : Amb n → End n}
  {x a : Amb n} {l Q d M : ℝ}

theorem line_change_eta_reverse (hη : 0 < η) (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (ha : ‖a‖ = 1) (hxa : ⟪x,a⟫_ℝ = 0) (g : TensorRotationGroup n) :
    ⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ ≤
      (1+η)*projectedLineGap n A (sphereBivector n x a) ((g : End n) x) +
        4*(1+η⁻¹)*(moveSq (unitPoint x) g+moveSq a g) := by
  let R := Unitary.linearIsometryEquiv g
  let y := R x
  have hy : ‖y‖ = Real.sqrt n := (R.norm_map x).trans hx
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨y,hy⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  have he : R (unitPoint x) = unitPoint y := map_smul R _ _
  change ⟪A y (R a),R a⟫_ℝ ≤
    (1+η)*projectedLineGap n A (sphereBivector n x a) y + _
  rw [projectedLineGap,bivectorTensor_of_normalLaw _ _ _ _ _ hB,
    ← weighted_lineGap_eq _ _ _ hp,← tangent_line_avg hn hy ((R.norm_map a).trans ha)
      (rotation_perp g hxa) _ _ hp hν hB]
  have hM (c : ℝ) : c = ∑ i, p z i*c := by rw [← Finset.sum_mul,hp,one_mul]
  rw [hM (4*(1+η⁻¹)*_),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (1+η),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h0 i)
  have hp' : ⟪R (unitPoint x),ν z i⟫_ℝ = 0 := he.symm ▸ unitPoint_perp (hν i).2
  have hh := line_gap_transport_reverse hη R (unitPoint_norm hn hx) ha (hν i).1
    (unitPoint_perp hxa) hp'
  nth_rw 1 [he] at hh
  exact hh

theorem losses_compare_reverse (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (hη : 0 < η) {I : Type*} [Fintype I] (p : I → ℝ) (ν : I → Amb n) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) (g : TensorRotationGroup n) :
    tangentLoss A x g ≤ (1+η)*exteriorLoss A x g +
      4*(1+η⁻¹)*(moveSq (unitPoint x) g + ∑ i, p i*moveSq (ν i) g) := by
  rw [exteriorLoss,exterior_avg _ _ hp hB,tangent_avg h hx _ _ hp hν hB g]
  have he (i) := mul_le_mul_of_nonneg_left
    (line_change_eta_reverse hη hn h hx (hν i).1 (hν i).2 g) (h0 i)
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans
  have hh (i) (a b d : ℝ) :
      p i * ((1+η)*a + 4*(1+η⁻¹)*(b+d)) =
        (1+η)*(p i*a) + 4*(1+η⁻¹)*(p i*b+p i*d) := by ring
  simp_rw [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]

theorem row_replace_reverse (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (hl : 0 < l)
    (hf : Measurable f) (hb : Bounded M f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hHeat : ∀ y, ‖y‖ = Real.sqrt n → heatApply (kernel n) (l/2) f y ≤ Q)
    (hx : ‖x‖ = Real.sqrt n) (hloc : heatApply (kernel n) l f x ≤ d^2*Q) :
    row hn l f (tangentLoss A) x ≤ (1+η)*row hn l f (exteriorLoss A) x +
      768*(1+η⁻¹)*l*Q*d := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  let μ := tensorHeatLaw n hn l.toNNReal
  let m (g : TensorRotationGroup n) := f ((g : End n) x)
  let r (a : Amb n) (g : TensorRotationGroup n) := m g * moveSq a g
  have hI (q : TensorRotationGroup n → ℝ) (hq : Continuous q) :
      Integrable (fun g => m g*q g) μ := row_int hn l hf hb hx hq

  have hR (a : Amb n) (ha : ‖a‖ = 1) :
      (∫ g, r a g ∂μ) ≤ 96*l*Q*d := borel_second hn hl hf hb hf₀ hQ hd hHeat hx ha hloc
  have hs := point_sum (q := fun i => moveSq (ν z i)) hη h0 hp
    (hI _ (continuous_slice (continuous_exteriorLoss h) x))
    (hI _ (continuous_slice (continuous_loss h) x))
    (hI _ (cont_move (unitPoint x))) (fun i => hI _ (cont_move (ν z i)))
    (fun g => hf₀ _ (by rw [Unitary.norm_map,hx]))
    (hR _ (unitPoint_norm hn hx)) (fun i => hR _ (hν i).1)
    (losses_compare_reverse hn h hx hη (p z) (ν z) h0 hp hν hB)
  exact hs.trans (add_le_add le_rfl (by ring_nf; exact le_rfl))

end YauGap.Comparison
