module
public import Gap.Core.Comparison.Pointwise

/-! # Two angular losses take values in the unit interval -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open InnerProductSpace
variable {x : Amb n} {η : ℝ}

def exteriorLoss (A : Amb n → End n) (x : Amb n) (g : TensorRotationGroup n) :=
  roundNormalTraceAngle n A x ((g : End n) x)

theorem cont_endpoints (D : Amb n → Amb n → ℝ)
    (hD : Continuous (Function.uncurry D)) :
    Continuous (fun p : Amb n × TensorRotationGroup n => D p.1 ((p.2 : End n) p.1)) := by
  have ha : Continuous (fun p : Amb n × TensorRotationGroup n => (p.2 : End n)) :=
    continuous_subtypeVal.comp continuous_snd
  exact hD.comp (continuous_fst.prodMk (ha.clm_apply continuous_fst))

theorem continuous_exteriorLoss (h : SmoothPair ρ A) :
    Continuous (Function.uncurry (exteriorLoss A)) :=
  cont_endpoints (roundNormalTraceAngle n A) (roundNormalTraceAngle_continuous h.2.1.continuous)

theorem weighted_Icc {I : Type*} [Fintype I] {p D : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) (hD : ∀ i, D i ∈ Icc (0:ℝ) 1) :
    (∑ i, p i * D i) ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hD i).1,
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_of_le_one_right (hp i) (hD i).2).trans hm.le⟩

theorem losses_range (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (g : TensorRotationGroup n) :
    tangentLoss A x g ∈ Icc (0:ℝ) 1 ∧ exteriorLoss A x g ∈ Icc (0:ℝ) 1 := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  have hy : ‖(g : End n) x‖ = Real.sqrt n := by rw [Unitary.norm_map,hx]
  rw [tangent_avg h hx _ _ hp hν hB g,exteriorLoss,exterior_avg _ _ hp hB]
  constructor
  · apply weighted_Icc h0 hp
    intro i
    have ha := (h.2.2.2 _ hy).2.1
    exact ⟨ha.2.2.1 _,(ha.2.2.2.1 _).trans (by rw [Unitary.norm_map,(hν i).1,one_pow])⟩
  · apply weighted_Icc h0 hp
    intro i
    have he := projectedLineGap_and_normal_CS hn h hy
      (norm_sphereBivector hn hx (hν i).1 (hν i).2) 0
    exact ⟨he.1,he.2.1⟩

theorem losses_compare (hn : 0 < n) (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (hη : 0 < η) {I : Type*} [Fintype I] (p : I → ℝ) (ν : I → Amb n) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) (g : TensorRotationGroup n) :
    exteriorLoss A x g ≤ (1+η)*tangentLoss A x g +
      4*(1+η⁻¹)*(moveSq (unitPoint x) g + ∑ i, p i*moveSq (ν i) g) := by
  rw [exteriorLoss,exterior_avg _ _ hp hB,tangent_avg h hx _ _ hp hν hB g]
  have he (i) := mul_le_mul_of_nonneg_left
    (line_change_eta hη hn h hx (hν i).1 (hν i).2 g) (h0 i)
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans
  have hh (i) (a b d : ℝ) :
      p i * ((1+η)*a + 4*(1+η⁻¹)*(b+d)) =
        (1+η)*(p i*a) + 4*(1+η⁻¹)*(p i*b+p i*d) := by ring
  simp_rw [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]

end YauGap.Comparison
