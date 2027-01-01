module

public import Gap.Recovery.BorelRecoveryPrimitive
public import Gap.Endpoint.MarkerRepresentative
public import Gap.Recovery.ClosedRecoveryCharge

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {R : Type*} [MeasurableSpace R]

private theorem roundLp_joint_representative {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {D : R → Lp H 2 (round n)} (hD : StronglyMeasurable D) :
    ∃ g : R → Amb n → H, Measurable (Function.uncurry g) ∧ ∀ q,g q =ᵐ[round n] D q := by
  let : SecondCountableTopology (Lp H 2 (round n)) := roundLp_two_secondCountable n H
  let : MeasurableSpace (Lp H 2 (round n)) := borel _
  let : BorelSpace (Lp H 2 (round n)) := ⟨rfl⟩
  obtain ⟨g,hg,he⟩ := lp_two_jointRepresentative hD.measurable
  exact ⟨g,hg.measurable,he⟩

set_option maxHeartbeats 1000000 in
/-- The physical weak recovery potential has jointly Borel gradient
and Hessian representatives. The identities hold almost everywhere in
space for each parameter, with its selected heat time. -/
theorem closedRecoveryPrimitive_borel_jets (hn : 0 < n)
    {F : R → Amb n → ℝ} (hF : Measurable (Function.uncurry F))
    (h₂ : ∀ q,MemLp (F q) 2 (round n)) {t : R → ℝ} (ht : Measurable t) (ht₀ : ∀ q,0 ≤ t q) :
    ∃ G : R → Amb n → Amb n, ∃ H : R → Amb n → End n,
      Measurable (Function.uncurry G) ∧ Measurable (Function.uncurry H) ∧
      (∀ q,G q =ᵐ[round n] roundH2Gradient (closedRecoveryPrimitive hn (ht₀ q) (h₂ q))) ∧
      ∀ q,H q =ᵐ[round n] roundH2Hess (closedRecoveryPrimitive hn (ht₀ q) (h₂ q)) := by
  let μ := round n
  let : SecondCountableTopology (RoundL2 n) := roundLp_two_secondCountable n ℝ
  let F₀ : R → RoundL2 n := fun q => (h₂ q).toLp (F q)
  have hF₀ : StronglyMeasurable F₀ :=
    stronglyMeasurable_L2_slices μ (Function.uncurry F) hF F₀ (fun q => (h₂ q).coeFn_toLp)
  let W : R → RoundDomain n := fun q => roundPrimitiveGraphMap hn (le_max_left 0 (t q)) (F₀ q)
  let K : R → ℝ × RoundL2 n := fun q => (t q,F₀ q)
  have ht' : StronglyMeasurable t := ht.stronglyMeasurable
  have hPair : StronglyMeasurable K := ht'.prodMk hF₀
  let L : ℝ × RoundL2 n → RoundDomain n :=
    fun p => roundPrimitiveGraphMap hn (le_max_left 0 p.1) p.2
  have hLC : Continuous L := roundPrimitiveGraphMap_joint_continuous hn
  have hW : StronglyMeasurable W := by
    change StronglyMeasurable (L ∘ K)
    exact hLC.comp_stronglyMeasurable hPair
  let J₁ : RoundDomain n →L[ℝ] Lp (Amb n) 2 μ := roundH2Gradient (n := n)
  let J₂ : RoundDomain n →L[ℝ] Lp (End n) 2 μ := roundH2Hess (τ := μ) (hτ := round_support n)
  have hG : StronglyMeasurable (J₁ ∘ W) := J₁.continuous.comp_stronglyMeasurable hW
  have hH : StronglyMeasurable (J₂ ∘ W) := J₂.continuous.comp_stronglyMeasurable hW
  obtain ⟨G,hGm,hGe⟩ := roundLp_joint_representative hG
  obtain ⟨H,hHm,hHe⟩ := roundLp_joint_representative hH
  have hW' (q : R) : W q = closedRecoveryPrimitive hn (ht₀ q) (h₂ q) := by
    let U := fun u : NNReal => roundPrimitiveGraphMap hn u.val_nonneg (F₀ q)
    change U ⟨max 0 (t q), le_max_left _ _⟩ = U ⟨t q,ht₀ q⟩
    exact congrArg U (NNReal.eq (max_eq_right (ht₀ q)))
  exact ⟨G,H,hGm,hHm,
    (fun q => by rw [← hW' q]; exact hGe q),fun q => by rw [← hW' q]; exact hHe q⟩

end YauGap.Recovery
