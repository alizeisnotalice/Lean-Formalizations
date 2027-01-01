module

public import Gap.Selection.ResponseSelection

@[expose] public section

open Filter
open scoped Topology

namespace YauGap.Selection

variable {H : ℕ → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
variable {G : ℕ → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

private theorem two_response_defect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ x, 0 ≤ B x x) (a b : V) :
    B (a-b) (a-b) ≤ 2*(B a a + B b b) := by
  have hEq : B (a-b) (a-b) + B (a+b) (a+b) = 2*(B a a + B b b) := by
    have hAdd (f g : V →L[ℝ] ℝ) (x : V) : (f+g) x = f x + g x := rfl
    have hSub (f g : V →L[ℝ] ℝ) (x : V) : (f-g) x = f x - g x := rfl
    simp only [map_add, map_sub, hAdd, hSub]
    ring
  linarith only [hEq, hB (a+b)]

/-- Simultaneous scale and response selection from the compact-inverse
and continuous form-domain resolvent hypotheses. The underlying Hilbert
space and the form domain may depend on the input index. -/
theorem select_response_sequence_mem
    (T : ∀ i, Compact.PositiveCompact (H i)) (e : ∀ i, G i →ₗ[ℝ] H i)
    (X : ∀ i, ℝ → G i →ₗ[ℝ] H i) (P R : ∀ i, ℝ → G i →L[ℝ] G i)
    (hPC : ∀ i, Continuous (P i)) (hRC : ∀ i, Continuous (R i))
    (hP : ∀ i t x, e i (P i t x) = (T i).P (Real.exp t)⁻¹ (e i x))
    (hR : ∀ i t x, e i (R i t x) = (T i).R (Real.exp t)⁻¹ (e i x))
    (hSplit : ∀ i t x, P i t x + R i t x = x)
    (hXP : ∀ i t x, X i t (P i t x) = e i (R i t x))
    (B : ∀ i, G i →L[ℝ] G i →L[ℝ] ℝ)
    (hSym : ∀ i x y, B i x y = B i y x) (hPos : ∀ i x, 0 ≤ B i x x)
    (hCross : ∀ i t x, 0 ≤ B i (P i t x) (R i t x))
    (energy : ∀ i, G i → ℝ)
    (hEnergy : ∀ i x, energy i x = B i x x + (1/2)*‖e i x‖^2)
    (u : ∀ i, G i) (hu : ∀ i, ‖e i (u i)‖ = 1)
    (huLimit : Tendsto (fun i => B i (u i) (u i)) atTop (𝓝 0))
    (hPath : ∀ i t, HasDerivAt (fun s => P i s (u i)) (R i t (P i t (u i))) t)
    (M : ∀ i, Submodule ℝ (G i)) (hPM : ∀ i t x, x ∈ M i → P i t x ∈ M i)
    (hRM : ∀ i t x, x ∈ M i → R i t x ∈ M i) (hMem : ∀ i, u i ∈ M i) :
    ∃ (t : ℕ → ℝ) (y a b c₂ : ∀ i, G i),
      (∀ i, X i (t i) (y i) = e i (a i) ∧ X i (t i) (a i) = e i (b i) ∧
        X i (t i) (b i) = e i (c₂ i) ∧ ‖e i (a i)‖ = 1) ∧
      (∀ i, ‖e i (y i)‖^2 + ‖e i (a i)‖^2 + ‖e i (b i)‖^2 + ‖e i (c₂ i)‖^2 ≤ 648) ∧
      Tendsto (fun i => B i (y i) (y i) + B i (a i) (a i) + B i (b i) (b i) +
        B i (c₂ i) (c₂ i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖e i (a i) - e i (b i)‖^2 + energy i (a i - b i)) atTop (𝓝 0) ∧
      (∀ i, y i ∈ M i ∧ a i ∈ M i ∧ b i ∈ M i ∧ c₂ i ∈ M i) := by
  let err (i : ℕ) := B i (u i) (u i)
  let weight (j : ℕ) := 2 * (16 : ℝ)^j / normalChainBetaMass j
  obtain ⟨k, hk₀, hkInf, hkErr⟩ := normal_chain_slow_exponent err huLimit (fun k => weight (k+2))
  let p (i : ℕ) := k i + 2
  have hp (i : ℕ) : 4 ≤ p i := by dsimp [p]; have := hk₀ i; omega
  have hpInf : Tendsto p atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_atTop.mp hkInf n] with i hi
    dsimp [p]
    omega
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hδLimit : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let bound (i : ℕ) := 4 * (weight (p i) * err i + normalChainBetaMismatch (p i) + δ i)
  have hBound : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound, Function.comp_def, add_zero, mul_zero] using
      ((hkErr.add (response_beta_mismatch_tendsto.comp hpInf)).add hδLimit).const_mul (4 : ℝ)
  have hSelect (i : ℕ) := select_four_responses_mem (T i) (e i) (X i) (P i) (R i)
    (hPC i) (hRC i) (hP i) (hR i) (hSplit i) (hXP i) (B i) (hSym i) (hPos i)
    (hCross i) (u i) (hu i) (hPath i) (M i) (hPM i) (hRM i) (hMem i) (p i) (hp i) (δ i) (hδ i)
  choose t y a b c₂ hy ha hb hNorm hMass hSmall hMembership using hSelect
  let defects (i : ℕ) := B i (y i) (y i) + B i (a i) (a i) + B i (b i) (b i) + B i (c₂ i) (c₂ i)
  let difference (i : ℕ) := ‖e i (a i) - e i (b i)‖^2
  have hd (i : ℕ) : 0 ≤ defects i :=
    add_nonneg (add_nonneg (add_nonneg (hPos _ _) (hPos _ _)) (hPos _ _)) (hPos _ _)
  have htotal (i : ℕ) : defects i + difference i ≤ bound i := hSmall i
  refine ⟨t, y, a, b, c₂, fun i => ⟨hy i, ha i, hb i, hNorm i⟩, hMass, ?_, ?_, hMembership⟩
  · exact squeeze_zero hd
      (fun i => (le_add_of_nonneg_right (sq_nonneg (_ : ℝ))).trans (htotal i)) hBound
  · have hlimit : Tendsto (fun i => 2 * bound i) atTop (𝓝 0) := by
      simpa only [mul_zero] using hBound.const_mul (2 : ℝ)
    apply squeeze_zero _ _ hlimit
    · intro i
      rw [hEnergy]
      have h := hPos i (a i-b i)
      positivity
    · intro i
      rw [hEnergy, show e i (a i - b i) = e i (a i) - e i (b i) from map_sub (e i) _ _]
      have h := two_response_defect (B i) (hPos i) (a i) (b i)
      dsimp only [defects, difference] at htotal
      linarith only [h, htotal i, hPos i (y i), hPos i (c₂ i),
        sq_nonneg ‖e i (a i) - e i (b i)‖]

theorem select_response_sequence
    (T : ∀ i, Compact.PositiveCompact (H i)) (e : ∀ i, G i →ₗ[ℝ] H i)
    (X : ∀ i, ℝ → G i →ₗ[ℝ] H i) (P R : ∀ i, ℝ → G i →L[ℝ] G i)
    (hPC : ∀ i, Continuous (P i)) (hRC : ∀ i, Continuous (R i))
    (hP : ∀ i t x, e i (P i t x) = (T i).P (Real.exp t)⁻¹ (e i x))
    (hR : ∀ i t x, e i (R i t x) = (T i).R (Real.exp t)⁻¹ (e i x))
    (hSplit : ∀ i t x, P i t x + R i t x = x)
    (hXP : ∀ i t x, X i t (P i t x) = e i (R i t x))
    (B : ∀ i, G i →L[ℝ] G i →L[ℝ] ℝ)
    (hSym : ∀ i x y, B i x y = B i y x) (hPos : ∀ i x, 0 ≤ B i x x)
    (hCross : ∀ i t x, 0 ≤ B i (P i t x) (R i t x))
    (energy : ∀ i, G i → ℝ)
    (hEnergy : ∀ i x, energy i x = B i x x + (1/2)*‖e i x‖^2)
    (u : ∀ i, G i) (hu : ∀ i, ‖e i (u i)‖ = 1)
    (huLimit : Tendsto (fun i => B i (u i) (u i)) atTop (𝓝 0))
    (hPath : ∀ i t, HasDerivAt (fun s => P i s (u i)) (R i t (P i t (u i))) t) :
    ∃ (t : ℕ → ℝ) (y a b c₂ : ∀ i, G i),
      (∀ i, X i (t i) (y i) = e i (a i) ∧ X i (t i) (a i) = e i (b i) ∧
        X i (t i) (b i) = e i (c₂ i) ∧ ‖e i (a i)‖ = 1) ∧
      (∀ i, ‖e i (y i)‖^2 + ‖e i (a i)‖^2 + ‖e i (b i)‖^2 + ‖e i (c₂ i)‖^2 ≤ 648) ∧
      Tendsto (fun i => B i (y i) (y i) + B i (a i) (a i) + B i (b i) (b i) +
        B i (c₂ i) (c₂ i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖e i (a i) - e i (b i)‖^2 + energy i (a i - b i)) atTop (𝓝 0) := by
  obtain ⟨t,y,a,b,c₂,hChain,hMass,hDef,hDiff,_⟩ :=
    select_response_sequence_mem T e X P R hPC hRC hP hR hSplit hXP B hSym hPos hCross
      energy hEnergy u hu huLimit hPath (fun _ => ⊤) (fun _ _ _ _ => Submodule.mem_top)
      (fun _ _ _ _ => Submodule.mem_top) (fun _ => Submodule.mem_top)
  exact ⟨t,y,a,b,c₂,hChain,hMass,hDef,hDiff⟩

end YauGap.Selection
