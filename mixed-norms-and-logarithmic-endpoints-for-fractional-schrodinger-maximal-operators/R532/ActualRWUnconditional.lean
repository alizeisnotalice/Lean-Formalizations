module
public import R532.ActualOS23Unconditional
public import R532.ActualRWNiceUniform
public import R532.ActualWWPositiveGridReceiver

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- Actual OS23 local AD result with exactly RW's middle input. -/
theorem actual_RW_AD {s ε:ℝ}(hs:0 < s)(hs1:s < 1)(hε:0 < ε):RWADInput s ε :=
  actual_OS23_AD hs hs1 hε

/-- Original RW 4.1, all true physical dyadic cells and rows, fixed
dimension, no imported external mathematical assumption. -/
theorem actual_RW_theorem41 {s t ε:ℝ}(hs:0 < s)(hs1:s ≤ 1)(ht:0 < t)(ht2:t ≤ 2)(hε:0 < ε):
    RWFurstenbergFixed s t ε :=
  rw_actual_theorem41_of_open_AD hs hs1 ht ht2 hε (fun hs' u hu=>actual_RW_AD hs hs' hu)

theorem actual_RW_uniform {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    RWFurstenbergUniform s₀ ε :=
  rw_actual_uniform_of_open_AD hs₀ hs₁ hε (fun s hs hs1 u hu=>actual_RW_AD (hs₀.trans_le hs) hs1 hu)

theorem actual_RW_nice_uniform {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)(C₀:ℕ)(hC₀:1 ≤ C₀) :
    ∃a c:ℝ,0 < a ∧ 0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t A C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ A → A ≤ (delta n)^(-a) → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
      pointNC (delta n) t ((delta n)^(-a)) D.P  → 
      c*(delta n)^(-rwFurstenbergExponent s t+ε) ≤ (D.U.card:ℝ)/M :=
  rw_actual_nice_uniform_of_RW hs₀ hs₁ hε (actual_RW_uniform hs₀ hs₁ hε) C₀ hC₀

/-- Actual positive-s KT estimate, no RW/AD assumption. -/
theorem actual_WW_positive_KT {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε) :
    ∃η c:ℝ,0 < η ∧ 0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t K C:ℝ,s₀  ≤  s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ K → K ≤ (delta n)^(-η) → 1 ≤ C → C ≤ (delta n)^(-η) → 
      ∀P:Finset GridPoint,P.Nonempty → P⊆wwGridBlock (2^n) 0 → 
      (∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)) → 
      ∀R:Finset (GridPoint×TubeLabel),∀M:ℕ,0 < M → 
      (∀x∈R,x.1∈P ∧ rwIncident (delta n) x.1 x.2) → 
      (∀u∈R.image Prod.snd,-1 ≤ delta n*u.1 ∧ delta n*((u.1:ℝ)+1) ≤ 1) → 
      (∀p∈P,(rwTubeRow R p).card=M) → 
      (∀p∈P,rwBallDensity (rwTubeRow R p) (delta n) s C) → 
      c*(delta n)^(t-rwFurstenbergExponent s t+ε)*(M:ℝ)*P.card ≤ (R.image Prod.snd).card :=
  ww_actual_positive_KT_of_RW hs₀ hs₁ hε (actual_RW_uniform hs₀ hs₁ (by linarith : 0 < ε/4))

/-- Actual positive-s physical disk-grid WW 3.7, no RW/AD assumption. -/
theorem actual_WW_positive_grid {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε) :
    ∃η c:ℝ,0 < η  ∧  0 < c  ∧  ∃N₀:ℕ,∀n  ≥  N₀,∀s t K C Γ:ℝ,s₀  ≤  s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ K → K ≤ (delta n)^(-η) → 1 ≤ C → C ≤ (delta n)^(-η) → 1 ≤ Γ → 
      ∀P:Finset GridPoint,P.Nonempty → P⊆wwGridBlock (2^n) 0 → 
      (∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)) → 
      ∀(L:GridPoint → Finset TubeLabel)(z:GridPoint → ℝ×ℝ)(w:GridPoint → TubeLabel → ℂ),∀M:ℕ,0 < M → 
      (∀p∈P,z p∈rwCell (delta n) p) → 
      (∀p∈P,∀v∈L p,wwPlaneCell (delta n) v (w p v)) → 
      (∀p∈P,∀v∈L p,(z p).2=(w p v).re*(z p).1+(w p v).im) → 
      (∀p∈P,∀v∈L p,-1 ≤ delta n*v.1 ∧ delta n*((v.1:ℝ)+1) ≤ 1) → 
      (∀p∈P,(L p).card=M) → 
      (∀p∈P,rwBallDensity (L p) (delta n) s C) → 
      (M:ℝ) ≤ (delta n)^(-s-η) → 
      (M:ℝ)*(delta n)^(min t (2-t)) ≤ Γ → 
      ∀E:Set ℂ,(volume:Measure ℂ) E≠⊤ → 
      (∀p∈P,∀v∈L p,ball (w p v) (delta n)⊆E) → 
      c*(delta n)^ε*((M:ℝ)*delta n)^(1/2:ℝ)*(delta n)^((t-1)/2)*Γ^(-1/2:ℝ)*
        (∑p∈P,(volume:Measure ℂ).real (wwGridRowShade (delta n) (L p) (w p))) ≤ (volume:Measure ℂ).real E :=
  ww_actual_positive_grid_of_AD hs₀ hs₁ hε (fun s hs hs1 u hu=>actual_RW_AD (hs₀.trans_le hs) hs1 hu)

end
end R532.OS29
