module
public import R564R566.ParameterSpan
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory
namespace PTZ.R564R566
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def UniformTailCauchy (C : ℕ → Finset ℤ) (A : ℕ → ℤ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N N' : ℕ, K ≤ N → K ≤ N' →
    ∀ t ∈ C N, ∀ t' ∈ C N', ‖A N t - A N' t'‖ < ε

/-- Uniform terminal convergence is a genuinely closed linear input condition,
not an exceptional-set hypothesis assumed for all inputs. -/
def uniformCauchySpace (C : ℕ → Finset ℤ) (A : ℕ → ℤ → E →L[ℂ] E) : Submodule ℂ E where
  carrier := {x | UniformTailCauchy C (fun N t => A N t x)}
  zero_mem' := by
    intro ε hε
    refine ⟨0,?_⟩
    intro N N' hN hN' t ht t' ht'
    simpa
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨Kx,hKx⟩ := hx (ε/2) (by positivity)
    obtain ⟨Ky,hKy⟩ := hy (ε/2) (by positivity)
    refine ⟨max Kx Ky,?_⟩
    intro N N' hN hN' t ht t' ht'
    have hX := hKx N N' ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hN') t ht t' ht'
    have hY := hKy N N' ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hN') t ht t' ht'
    simp only [map_add]
    rw [show A N t x + A N t y - (A N' t' x + A N' t' y) =
      (A N t x - A N' t' x) + (A N t y - A N' t' y) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  smul_mem' := by
    intro c x hx ε hε
    obtain ⟨K,hK⟩ := hx (ε/(‖c‖+1)) (by positivity)
    refine ⟨K,?_⟩
    intro N N' hN hN' t ht t' ht'
    simp only [map_smul,←smul_sub,norm_smul]
    have hn := hK N N' hN hN' t ht t' ht'
    have hle : ‖c‖*‖A N t x-A N' t' x‖ ≤ (‖c‖+1)*‖A N t x-A N' t' x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt := mul_lt_mul_of_pos_left hn (by positivity : 0<‖c‖+1)
    rw [mul_div_cancel₀ _ (by positivity : ‖c‖+1 ≠ 0)] at hlt
    exact hle.trans_lt hlt

theorem uniformCauchySpace_closed (C : ℕ → Finset ℤ) (A : ℕ → ℤ → E →L[ℂ] E)
    (hA : ∀ N t, ‖A N t‖ ≤ 1) : IsClosed (uniformCauchySpace C A : Set E) := by
  apply isClosed_of_closure_subset
  intro x hx
  change UniformTailCauchy C (fun N t => A N t x)
  intro ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  change UniformTailCauchy C (fun N t => A N t y) at hy
  obtain ⟨K,hK⟩ := hy (ε/2) (by positivity)
  refine ⟨K,?_⟩
  intro N N' hN hN' t ht t' ht'
  have h1 : ‖A N t (x-y)‖ ≤ ‖x-y‖ := calc
    _ ≤ ‖A N t‖ * ‖x-y‖ := (A N t).le_opNorm _
    _ ≤ ‖x-y‖ := by simpa using mul_le_mul_of_nonneg_right (hA N t) (norm_nonneg (x-y))
  have h2 : ‖A N' t' (y-x)‖ ≤ ‖y-x‖ := calc
    _ ≤ ‖A N' t'‖ * ‖y-x‖ := (A N' t').le_opNorm _
    _ ≤ ‖y-x‖ := by simpa using mul_le_mul_of_nonneg_right (hA N' t') (norm_nonneg (y-x))
  have h3 := hK N N' hN hN' t ht t' ht'
  rw [show A N t x - A N' t' x =
    A N t (x-y)+(A N t y-A N' t' y)+A N' t' (y-x) by simp only [map_sub]; abel]
  have h4 := norm_add_le (A N t (x-y)+(A N t y-A N' t' y)) (A N' t' (y-x))
  have h5 := norm_add_le (A N t (x-y)) (A N t y-A N' t' y)
  rw [dist_eq_norm] at hd
  rw [norm_sub_rev y x] at h2
  dsimp only at h3
  linarith

/-- Taking a single terminal in each nonempty C_N gives convergence in a complete
space, and the limit works for every other terminal choice by the uniform criterion. -/
theorem uniformTailCauchy_limit [CompleteSpace E] (C : ℕ → Finset ℤ)
    (hC : ∀ N, (C N).Nonempty) (A : ℕ → ℤ → E)
    (h : UniformTailCauchy C A) : ∃ a : E, ∀ ε > 0, ∃ K : ℕ,
      ∀ N ≥ K, ∀ t∈C N, ‖A N t - a‖ < ε := by
  classical
  choose t ht using hC
  have hSeq : CauchySeq (fun N=>A N (t N)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K,hK⟩ := h ε hε
    exact ⟨K,fun N hN N' hN' => by simpa [dist_eq_norm] using hK N N' hN hN' _ (ht N) _ (ht N')⟩
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hSeq
  refine ⟨a,?_⟩
  intro ε hε
  obtain ⟨K,hK⟩ := h (ε/2) (by positivity)
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp ha (ε/2) (by positivity)
  refine ⟨max K L,?_⟩
  intro N hN z hz
  have hnK := (le_max_left K L).trans hN
  have hnL := (le_max_right K L).trans hN
  have h1 := hK N N hnK hnK z hz (t N) (ht N)
  have h2 := hL N hnL
  rw [dist_eq_norm] at h2
  rw [show A N z - a = (A N z-A N (t N))+(A N (t N)-a) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

end PTZ.R564R566
