module
public import Gap.Core.Comparison.Loss

/-! # Endpoint-weighted heat rows and the moment cost of replacing angles -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l Q d η : ℝ} {x : Amb n}
abbrev Test (n : ℕ) := Amb n → TensorRotationGroup n → ℝ

def row (hn : 0 < n) (l : ℝ) (f : Amb n → ℝ) (D : Test n) (x : Amb n) :=
  ∫ g : TensorRotationGroup n, f ((g : End n) x) * D x g ∂tensorHeatLaw n hn l.toNNReal

theorem row_int (hn : 0 < n) (l : ℝ) (hf : Measurable f) (hb : Bounded M f)
    (hx : ‖x‖ = Real.sqrt n) {q : TensorRotationGroup n → ℝ} (hq : Continuous q) :
    Integrable (fun g : TensorRotationGroup n => f ((g : End n) x) * q g)
      (tensorHeatLaw n hn l.toNNReal) :=
  bounded_factor (hf.comp (cont_action x).measurable)
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun g => hb _ (by rw [Unitary.norm_map,hx]))


theorem continuous_slice {D : Test n} (hD : Continuous (Function.uncurry D)) (x : Amb n) :
    Continuous (D x) := hD.comp ((continuous_const (y := x)).prodMk continuous_id)

theorem point_sum {X I : Type*} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    {T E m v : X → ℝ} {q : I → X → ℝ} {p : I → ℝ} {B : ℝ}
    (hη : 0 < η) (h0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hT : Integrable (fun g => m g*T g) μ) (hE : Integrable (fun g => m g*E g) μ)
    (hv : Integrable (fun g => m g*v g) μ) (hq : ∀ i, Integrable (fun g => m g*q i g) μ)
    (hm : ∀ g, 0 ≤ m g)
    (hvb : (∫ g, m g*v g ∂μ) ≤ B) (hqb : ∀ i, (∫ g, m g*q i g ∂μ) ≤ B)
    (he : ∀ g, E g ≤ (1+η)*T g+4*(1+η⁻¹)*(v g+∑ i, p i*q i g)) :
    (∫ g, m g*E g ∂μ) ≤ (1+η)*(∫ g, m g*T g ∂μ)+4*(1+η⁻¹)*(B+B) := by
  have hM i := (hq i).const_mul (p i)
  have hS : (∑ i, p i*(∫ g, m g*q i g ∂μ)) ≤ B := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_left (hqb i) (h0 i)).trans ?_
    rw [← Finset.sum_mul,hp,one_mul]
  have hi : Integrable (fun g => ∑ i, p i * (m g*q i g)) μ :=
    integrable_finsetSum _ fun i _ => hM i
  have hvi : Integrable (fun g => m g*v g+∑ i, p i * (m g*q i g)) μ := hv.add hi
  have hs : (∫ g, m g * E g ∂μ) ≤
      ∫ g, (1+η)*(m g*T g) + 4*(1+η⁻¹)*(m g*v g+∑ i, p i * (m g*q i g)) ∂μ := by
    apply integral_mono hE ((hT.const_mul _).add (hvi.const_mul _))
    intro g
    apply (mul_le_mul_of_nonneg_left (he g) (hm g)).trans
    rw [mul_add,mul_left_comm _ (1+η),mul_left_comm _ (4*(1+η⁻¹)),mul_add (m g),Finset.mul_sum]
    simp only [Pi.add_apply,mul_left_comm (m g) (p _),le_refl]
  apply hs.trans
  rw [integral_add (hT.const_mul _) (hvi.const_mul _),integral_const_mul,
    integral_const_mul,integral_add hv hi,integral_finsetSum _ (fun i _ => hM i)]
  simp_rw [integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hvb hS) (by positivity))

theorem row_replace (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (hl : 0 < l)
    (hf : Measurable f) (hb : Bounded M f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hHeat : ∀ y, ‖y‖ = Real.sqrt n → heatApply (kernel n) (l/2) f y ≤ Q)
    (hx : ‖x‖ = Real.sqrt n) (hloc : heatApply (kernel n) l f x ≤ d^2*Q) :
    row hn l f (exteriorLoss A) x ≤ (1+η)*row hn l f (tangentLoss A) x +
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
    (hI _ (continuous_slice (continuous_loss h) x))
    (hI _ (continuous_slice (continuous_exteriorLoss h) x))
    (hI _ (cont_move (unitPoint x))) (fun i => hI _ (cont_move (ν z i)))
    (fun g => hf₀ _ (by rw [Unitary.norm_map,hx]))
    (hR _ (unitPoint_norm hn hx)) (fun i => hR _ (hν i).1)
    (losses_compare hn h hx hη (p z) (ν z) h0 hp hν hB)
  exact hs.trans (add_le_add le_rfl (by ring_nf; exact le_rfl))

end YauGap.Comparison
