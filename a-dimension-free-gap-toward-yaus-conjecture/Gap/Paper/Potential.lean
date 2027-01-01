module
public import Gap.Paper.Selection
public import Gap.Selection.PotentialVanishing
public import Gap.Selection.IntrinsicSpectralProjection

/-! # The full intrinsic band and the three potential limits -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace YauGap.Paper
open YauGap.Selection YauGap.Moving YauGap.Geometry

/-- The full [0,3/5] band of the self-adjoint intrinsic realization.
Each frequency is given by the inverse of the shifted-resolvent eigenvalue minus one. -/
def InIntrinsicBand {n : ℕ} (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (z : Lp ℝ 2 (weighted ρ)) : Prop :=
  ∃ p : RoundDensityBounds ρ,
    let T := intrinsicCompact (by omega : 0 < n) p h
    ∀ i : T.SpectralIndex, (3/5:ℝ) < i.1⁻¹-1 → T.spectralBasis.repr z i = 0

theorem lemma_3_3 : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ (ρ : Amb n → ℝ) (A : Amb n → End n) (h : SmoothPair ρ A)
      (z : Lp ℝ 2 (weighted ρ)), InIntrinsicBand hn h z → ‖z‖ ≤ 1 →
      ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n), VolumeHOne v dv →
      (∫ x, (v x)^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
      ∀ J : ℕ, 3 ≤ J → ∃ j : ℕ, J ≤ j ∧ j ≤ 2*J ∧
        let L : ℝ := 2^j
        L^2 * (∫ x in {x | L < |v x|}, (z x)^2 ∂weighted ρ) ≤ C*(J : ℝ)^(-1/8 : ℝ) := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := lemma33_intrinsic_projection K hK
  refine ⟨C,hC,?_⟩
  intro n hn ρ A h z hz h0 v dv hv hV J hJ
  obtain ⟨p,hp⟩ := hz
  let _ := h.2.2.1.1
  have hn' : 0 < n := by omega
  obtain ⟨j,hj,he⟩ := hc n hn ρ A h hn' p z h0 v dv hv hV J hJ
  rw [(lowIntrinsicProjection_eq_iff (intrinsicCompact hn' p h) z).mpr hp] at he
  exact ⟨j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,he⟩

theorem proposition_4_2 (C : ℝ) (N : ℕ → ℕ) (input : EndpointSequence N)
    (r : EndpointResponses input C) :
    Tendsto r.s atTop (𝓝 0) ∧
    Tendsto (fun i => massSq (round (N i)) (fun x => Real.sqrt (r.s i)*r.a i x)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (r.a i x)^2 * min 1 (r.s i*(r.a i x)^2) ∂weighted (input.ρ i))
      atTop (𝓝 0) :=
  proposition42 C N input r

theorem proposition_4_2_common (I : ℕ → Input) {C : ℝ} (r : CommonTestResponses I C) :
    Tendsto r.s atTop (𝓝 0) ∧
    Tendsto (fun i => massSq (round (I i).dim) (fun x => Real.sqrt (r.s i)*r.a i x)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (r.a i x)^2 * min 1 (r.s i*(r.a i x)^2) ∂weighted (I i).ρ)
      atTop (𝓝 0) :=
  commonPotential_vanishes I r

end YauGap.Paper
