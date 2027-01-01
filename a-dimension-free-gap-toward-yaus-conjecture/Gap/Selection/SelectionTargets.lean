module

public import Gap.Core.Round
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Actual sphere statements for the amplitude and half-endpoint estimates -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

variable {n : ℕ}

/-- The first-order Sobolev graph is the closure of the smooth round
gradient graph in the product of the two volume `L²` spaces. -/
def VolumeHOne (v : Amb n → ℝ) (dv : Amb n → Amb n) : Prop :=
  MemLp v 2 (round n) ∧ MemLp dv 2 (round n) ∧
  ∃ f : ℕ → Amb n → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
    Tendsto (fun j => ∫ x, (f j x-v x)^2 ∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, ‖gradS (f j) x-dv x‖^2 ∂round n) atTop (𝓝 0)

/-- The finite low band of the literal elliptic stress operator. Its
equivalence with the spectral-subspace statement uses discreteness of
the actual self-adjoint elliptic realization. -/
def SmoothLowBand (A : Amb n → End n) (τ : Measure (Amb n)) (z : Amb n → ℝ) : Prop :=
  MemLp z 2 τ ∧
  ∃ (d : ℕ) (u : Fin d → Amb n → ℝ) (eigenvalue : Fin d → ℝ),
    (∀ j, 0 ≤ eigenvalue j ∧ eigenvalue j ≤ 3/5 ∧ ContDiff ℝ ∞ (u j) ∧
      ∀ x, ‖x‖ = Real.sqrt n → Lop A (u j) x = eigenvalue j * u j x) ∧
    ∀ᵐ x ∂τ, z x = ∑ j, u j x

/-- The amplitude-tail target in Lemma 3.3, quantified uniformly over the
dimension and the smooth strictly positive stationary pair. -/
def lemma33Target : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n), SmoothPair ρ A →
      ∀ z : Amb n → ℝ, SmoothLowBand A (weighted ρ) z → massSq (weighted ρ) z ≤ 1 →
      ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n), VolumeHOne v dv →
      (∫ x, (v x)^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
      ∀ J : ℕ, 3 ≤ J → ∃ j : ℕ, J ≤ j ∧ j ≤ 2*J ∧
        let L : ℝ := 2^j
        L^2 * (∫ x in {x | L < |v x|}, (z x)^2 ∂weighted ρ) ≤ C*(J : ℝ)^(-1/8 : ℝ)

/-- The half-endpoint quadratic defect with one global mean. -/
def defectFormValue (τ : Measure (Amb n)) (A : Amb n → End n) (a : Amb n → ℝ) : ℝ :=
  energy τ A a - (1/2)*variance τ a

/-- Actual smooth inputs approaching the half endpoint. The first eigenvalue
is specified by a normalized eigenfunction and its Rayleigh lower bound. -/
structure EndpointSequence (N : ℕ → ℕ) where
  dimension : ∀ i, 2 ≤ N i
  ρ : ∀ i, Amb (N i) → ℝ
  A : ∀ i, Amb (N i) → End (N i)
  smoothPair : ∀ i, SmoothPair (ρ i) (A i)
  eigenvalue : ℕ → ℝ
  u : ∀ i, Amb (N i) → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  eigenvaluepos : ∀ i, 0 < eigenvalue i
  normalized : ∀ i, (∫ x, u i x ∂weighted (ρ i)) = 0 ∧ massSq (weighted (ρ i)) (u i) = 1
  eigenfunction : ∀ i x, ‖x‖ = Real.sqrt (N i) → Lop (A i) (u i) x = eigenvalue i * u i x
  first : ∀ i v, ContDiff ℝ ∞ v →
    eigenvalue i * variance (weighted (ρ i)) v ≤ energy (weighted (ρ i)) (A i) v
  converges : Tendsto eigenvalue atTop (𝓝 (1/2))

/-- The selected scale and four responses in the literal statement of
Lemma 4.1. All identities concern the same test on the actual sphere. -/
structure EndpointResponses {N : ℕ → ℕ} (input : EndpointSequence N) (C : ℝ) where
  s : ℕ → ℝ
  y : ∀ i, Amb (N i) → ℝ
  a : ∀ i, Amb (N i) → ℝ
  b : ∀ i, Amb (N i) → ℝ
  c₂ : ∀ i, Amb (N i) → ℝ
  scale_pos : ∀ i, 0 < s i
  smooth : ∀ i,
    ContDiff ℝ ∞ (y i) ∧ ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ ContDiff ℝ ∞ (c₂ i)
  centered : ∀ i,
    (∫ x, y i x ∂weighted (input.ρ i)) = 0 ∧ (∫ x, a i x ∂weighted (input.ρ i)) = 0 ∧
    (∫ x, b i x ∂weighted (input.ρ i)) = 0 ∧ (∫ x, c₂ i x ∂weighted (input.ρ i)) = 0
  chain : ∀ i x, ‖x‖ = Real.sqrt (N i) →
    Xop (s i) (input.ρ i) (y i) x = a i x ∧ Xop (s i) (input.ρ i) (a i) x = b i x ∧
    Xop (s i) (input.ρ i) (b i) x = c₂ i x
  unit_mass : ∀ i, massSq (weighted (input.ρ i)) (a i) = 1
  difference : Tendsto (fun i => massSq (weighted (input.ρ i)) (a i-b i) +
    energy (weighted (input.ρ i)) (input.A i) (a i-b i)) atTop (𝓝 0)
  defects : Tendsto (fun i =>
    defectFormValue (weighted (input.ρ i)) (input.A i) (y i) +
    defectFormValue (weighted (input.ρ i)) (input.A i) (a i) +
    defectFormValue (weighted (input.ρ i)) (input.A i) (b i) +
    defectFormValue (weighted (input.ρ i)) (input.A i) (c₂ i)) atTop (𝓝 0)
  mass_bound : ∀ i,
    massSq (weighted (input.ρ i)) (y i) + massSq (weighted (input.ρ i)) (a i) +
    massSq (weighted (input.ρ i)) (b i) + massSq (weighted (input.ρ i)) (c₂ i) ≤ C

def lemma41Target : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ → ℕ, ∀ input : EndpointSequence N, Nonempty (EndpointResponses input C)

/-- The three limiting statements of Proposition 4.2. -/
def proposition42Target : Prop :=
  ∀ (C : ℝ) (N : ℕ → ℕ) (input : EndpointSequence N) (r : EndpointResponses input C),
    Tendsto r.s atTop (𝓝 0) ∧
    Tendsto (fun i => massSq (round (N i)) (fun x => Real.sqrt (r.s i)*r.a i x)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (r.a i x)^2 * min 1 (r.s i*(r.a i x)^2) ∂weighted (input.ρ i))
      atTop (𝓝 0)

end YauGap.Selection
