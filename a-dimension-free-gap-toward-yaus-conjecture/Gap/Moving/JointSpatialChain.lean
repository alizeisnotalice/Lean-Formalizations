module

public import Gap.Moving.RoundChain

@[expose] public noncomputable section

open Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ}

/-- Joint continuity of spatial jets is preserved by a smooth scalar
composition whose scalar derivatives vary continuously with time. -/
theorem joint_spatial_chain {U : Set ℝ} {H : ℝ → Amb n → ℝ} {φ : ℝ → ℝ → ℝ}
    (hH : ∀ l ∈ U, ContDiff ℝ ∞ (H l)) (hφ : ∀ l ∈ U, ContDiff ℝ ∞ (φ l))
    (h₀ : ContinuousOn (fun p : Amb n × ℝ => H p.2 p.1) (univ ×ˢ U))
    (h₁ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (H p.2) p.1) (univ ×ˢ U))
    (h₂ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (gradS (H p.2)) p.1) (univ ×ˢ U))
    (hc₀ : ContinuousOn (fun p : ℝ × ℝ => φ p.2 p.1) (univ ×ˢ U))
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => deriv (φ p.2) p.1) (univ ×ˢ U))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (φ p.2)) p.1) (univ ×ˢ U)) :
    let g := fun l => φ l ∘ H l
    ContinuousOn (fun p : Amb n × ℝ => g p.2 p.1) (univ ×ˢ U) ∧
    ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (g p.2) p.1) (univ ×ˢ U) ∧
    ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (gradS (g p.2)) p.1) (univ ×ˢ U) := by
  let D := (univ : Set (Amb n)) ×ˢ U
  let T := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hz : MapsTo (fun p : Amb n × ℝ => (H p.2 p.1,p.2)) D (univ ×ˢ U) :=
    fun _ hl => ⟨mem_univ _,hl.2⟩
  have hC (j : ℝ × ℝ → ℝ) (hj : ContinuousOn j (univ ×ˢ U)) :
      ContinuousOn (fun p : Amb n × ℝ => j (H p.2 p.1,p.2)) D :=
    hj.comp (h₀.prodMk continuousOn_snd) hz
  have hP : ContinuousOn (fun p : Amb n × ℝ => gradS (H p.2) p.1) D :=
    (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
      (T.continuous.comp_continuousOn h₁)
  have hFi (l : ℝ) (hl : l ∈ U) (x : Amb n) : fderiv ℝ (φ l ∘ H l) x =
      deriv (φ l) (H l x) • fderiv ℝ (H l) x := by
    exact (((hφ l hl).differentiable (by simp) (H l x)).hasDerivAt.comp_hasFDerivAt x
      (((hH l hl).differentiable (by simp) x).hasFDerivAt)).fderiv
  have hG (l : ℝ) (hl : l ∈ U) (x : Amb n) : fderiv ℝ (gradS (φ l ∘ H l)) x =
      deriv (φ l) (H l x) • fderiv ℝ (gradS (H l)) x +
        (deriv (deriv (φ l)) (H l x) • fderiv ℝ (H l) x).smulRight (gradS (H l) x) := by
    rw [round_gradient_chain ((hH l hl).differentiable (by simp)) ((hφ l hl).differentiable (by simp))]
    have hφd : ContDiff ℝ ∞ (deriv (φ l)) := ((show ContDiff ℝ (∞+1) (φ l) by
      simpa using hφ l hl).deriv')
    have hd := ((hφd.differentiable (by simp) (H l x)).hasDerivAt.comp_hasFDerivAt x
      ((hH l hl).differentiable (by simp) x).hasFDerivAt)
    change HasFDerivAt (fun y => deriv (φ l) (H l y)) _ x at hd
    exact (hd.smul (((contDiff_roundGrad (hH l hl)).differentiable (by simp) x).hasFDerivAt)).fderiv
  dsimp only
  refine ⟨hC _ hc₀,((hC _ hc₁).smul h₁).congr (fun z hz => hFi z.2 hz.2 z.1),?_⟩
  have hs : ContinuousOn (fun z : Amb n × ℝ =>
      (deriv (deriv (φ z.2)) (H z.2 z.1) • fderiv ℝ (H z.2) z.1).smulRight
      (gradS (H z.2) z.1)) D := by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)
    exact (L.continuous.comp_continuousOn ((hC _ hc₂).smul h₁)).clm_apply hP
  exact (((hC _ hc₁).smul h₂).add hs).congr (fun z hz => hG z.2 hz.2 z.1)

end YauGap.Moving
