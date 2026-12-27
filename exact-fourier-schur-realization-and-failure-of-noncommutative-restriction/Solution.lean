module

public import Solution.KernelTwo

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
namespace PalomarR407
attribute [local instance] slMeasurable
variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 460000 in
/-- Theorem 1.1. Extension preserves ordinary and completely bounded norms.
The restriction image is exactly the Herz–Schur space with an attained quotient norm. -/
theorem exact_realization (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (p : ℝ) (hp : 1 < p) (m : Γ → ℂ) :
    (schur p m 1 < ⊤ →
      Symbol (extend m) ∧ fourier (ambient Γ) p (extend m) 1 = schur p m 1 ∧
      fourierCB (ambient Γ) p (extend m) = schurCB p m) ∧
    ((∃ M : G Γ → ℂ, Symbol M ∧ restrictSymbol M = m ∧ fourierCB (ambient Γ) p M < ⊤) ↔
      schurCB p m < ⊤) ∧
    (schurCB p m < ⊤ →
      Symbol (extend m) ∧ restrictSymbol (extend m) = m ∧
      fourierCB (ambient Γ) p (extend m) = schurCB p m ∧
      (⨅ M : G Γ → ℂ, ⨅ _ : Symbol M ∧ restrictSymbol M = m,
        fourierCB (ambient Γ) p M) = schurCB p m) := by
  letI : DiscreteTopology Γ := hdisc
  letI : BorelSpace (SL d) := ⟨rfl⟩
  letI : Countable Γ := subgroupCountable_of_discrete Γ
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨Q,_⟩ := BudgetBridge.orbit_quotient hd Γ p hp
  have lower (M : G Γ → ℂ) (hM : Symbol M) (he : restrictSymbol M = m) :
      schurCB p m ≤ fourierCB (ambient Γ) p M := by
    rw [← he]
    exact ExactRealization.restriction_cb Q p M hM
  have realize (h : schurCB p m < ⊤) :
      Symbol (extend m) ∧ restrictSymbol (extend m) = m ∧
        fourierCB (ambient Γ) p (extend m) = schurCB p m := by
    have h₁ : schur p m 1 ≤ schurCB p m :=
      le_iSup (fun k : ℕ => schur p m (k+1)) 0
    obtain ⟨hs,he⟩ := extension_symbol Γ hdisc p hp m (h₁.trans_lt h)
    exact ⟨hs,he,ExactRealization.constant_cb Q p m hs⟩
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro h
    have hs := (extension_symbol Γ hdisc p hp m h).1
    exact ⟨hs,ExactRealization.constant_level Q p 1 m hs,ExactRealization.constant_cb Q p m hs⟩
  · rintro ⟨M,hM,he,hfin⟩
    exact (lower M hM he).trans_lt hfin
  · intro h
    obtain ⟨hs,he,hn⟩ := realize h
    exact ⟨extend m,hs,he,hn.trans_lt h⟩
  · intro h
    obtain ⟨hs,he,hn⟩ := realize h
    refine ⟨hs,he,hn,le_antisymm ?_ ?_⟩
    · exact iInf_le_of_le (extend m) (iInf_le_of_le ⟨hs,he⟩ hn.le)
    · exact le_iInf fun M => le_iInf fun hM => lower M hM.1 hM.2

/-- Finite nonnegative constants for completely bounded restriction to Γ. -/
def restrictionBounds (Γ : Subgroup (SL d)) (p : ℝ) : Set ℝ≥0∞ :=
  {C | C < ⊤ ∧ ∀ M : G Γ → ℂ, Symbol M → fourierCB (ambient Γ) p M < ⊤ →
    fourierCB (discrete Γ) p (restrictSymbol M) ≤ C * fourierCB (ambient Γ) p M}

/-- Finite nonnegative constants in the reverse Fourier–Schur estimate on Γ. -/
def reverseBounds (Γ : Subgroup (SL d)) (p : ℝ) : Set ℝ≥0∞ :=
  {C | C < ⊤ ∧ ∀ m : Γ → ℂ, schurCB p m < ⊤ →
    fourierCB (discrete Γ) p m ≤ C * schurCB p m}

/-- Remark 4.1. The two estimates have the same admissible and optimal constants
for the pairs of Theorem 1.1. -/
theorem remark_4_1 (hd : 2 ≤ d) (Γ : Subgroup (SL d))
    (hclosed : IsClosed (Γ : Set (SL d))) (hdisc : DiscreteTopology Γ)
    (p : ℝ) (hp : 1 < p) :
    restrictionBounds Γ p = reverseBounds Γ p ∧
      sInf (restrictionBounds Γ p) = sInf (reverseBounds Γ p) := by
  have hsets : restrictionBounds Γ p = reverseBounds Γ p := by
    apply Set.ext
    intro C
    constructor
    · rintro ⟨hC, h⟩
      refine ⟨hC, ?_⟩
      intro m hm
      obtain ⟨hs, he, hn, _⟩ := (exact_realization hd Γ hclosed hdisc p hp m).2.2 hm
      have hb := h (extend m) hs (hn.trans_lt hm)
      rw [he, hn] at hb
      exact hb
    · rintro ⟨hC, h⟩
      refine ⟨hC, ?_⟩
      intro M hM hfin
      have hr := exact_realization hd Γ hclosed hdisc p hp (restrictSymbol M)
      have hm := hr.2.1.mp ⟨M, hM, rfl, hfin⟩
      have hle : schurCB p (restrictSymbol M) ≤ fourierCB (ambient Γ) p M := by
        rw [← (hr.2.2 hm).2.2.2]
        exact iInf_le_of_le M (iInf_le_of_le ⟨hM, rfl⟩ le_rfl)
      exact (h (restrictSymbol M) hm).trans (mul_le_mul_of_nonneg_left hle bot_le)
  exact ⟨hsets, congrArg sInf hsets⟩

end PalomarR407
