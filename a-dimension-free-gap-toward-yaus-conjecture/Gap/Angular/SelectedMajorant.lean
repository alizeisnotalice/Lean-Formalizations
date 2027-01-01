module

public import Gap.Angular.ClippingMajorantMassBudget
public import Gap.Angular.SelectedClipping

open MeasureTheory Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap.Endpoint

open YauGap.Moving YauGap.Selection YauGap.Geometry

theorem roundGraph_X_next_of_smooth {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ)
    {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    weightedH2X p h.1.continuous s (smoothRoundH2 (round n) (round_support n) a ha) =
      weightedH2Value p (smoothRoundH2 (round n) (round_support n) b hb) := by
  apply Lp.ext
  filter_upwards [weightedH2X_smooth_ae p h.1.continuous s ha,
    weightedH2Value_smooth_ae p hb,h.2.2.1.2.1] with x h₁ h₂ hx
  exact h₁.trans ((hX x hx).trans h₂.symm)

/-- Lemma 5.2's positive majorant for the entire actual selected chain,
with a uniform form bound derived from its four masses and defects. -/
theorem selected_clipping_majorant (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ i, RoundDensityBounds (I i).ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      let hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
      let h := (I i).pair
      let a := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.a i) (r.smooth i).2.1
      let b := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.b i) (r.smooth i).2.2.1
      let c := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.c₂ i) (r.smooth i).2.2.2
      let M := actualAmplitudeMajorant hn (p i) h (r.scale_pos i) a b c
      let V := weightedH2Value (p i)
      let X := weightedH2X (p i) h.1.continuous (r.s i)
      graphClipNorm (p i) h (r.s i) M ≤ C ∧
      (∀ᵐ x ∂weighted (I i).ρ, |V a x| + |V b x| ≤ V M x) ∧
      (∀ᵐ x ∂weighted (I i).ρ, -(V M x) ≤ X M x) := by
  let K := Real.sqrt (3*B+1)
  let τ i := weighted (I i).ρ
  let D (f : (i : ℕ) → Amb (I i).dim → ℝ) i :=
    defectFormValue (τ i) (I i).A (f i)
  refine ⟨1 + 7*K,by positivity,?_⟩
  obtain ⟨_,hDA,hDB,hDC⟩ := selected_response_defects_tendsto I r
  filter_upwards [hDA.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    hDB.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    hDC.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with i hda hdb hdc
  dsimp only
  let h := (I i).pair
  have hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
  let a := r.a i
  let b := r.b i
  let c := r.c₂ i
  let ha := (r.smooth i).2.1
  let hb := (r.smooth i).2.2.1
  let hc := (r.smooth i).2.2.2
  let s := r.s i
  have hs := r.scale_pos i
  have hA0 : (∫ x, a x ∂τ i) = 0 := (r.centered i).2.1
  have hB0 : (∫ x, b x ∂τ i) = 0 := (r.centered i).2.2.1
  have hC0 : (∫ x, c x ∂τ i) = 0 := (r.centered i).2.2.2
  have hM := r.mass_bound i
  have hMy := massSq_nonneg (τ i) (r.y i)
  have hMa := massSq_nonneg (τ i) a
  have hMb := massSq_nonneg (τ i) b
  have hMc := massSq_nonneg (τ i) c
  have hMA : massSq (τ i) a ≤ B := by linarith only [hM,hMy,hMb,hMc]
  have hMB : massSq (τ i) b ≤ B := by linarith only [hM,hMy,hMa,hMc]
  have hMC : massSq (τ i) c ≤ B := by linarith only [hM,hMy,hMa,hMb]
  have hB : 0 ≤ B := hMa.trans hMA
  have hEn (f : Amb (I i).dim → ℝ) (hf : (∫ x, f x ∂τ i) = 0)
      (hm : massSq (τ i) f ≤ B) (hd : defectFormValue (τ i) (I i).A f ≤ 1) :
      energy (τ i) (I i).A f ≤ B/2+1 := by
    unfold defectFormValue variance at hd
    rw [hf] at hd
    have hd' : energy (τ i) (I i).A f - (1/2) * massSq (τ i) f ≤ 1 := by
      simpa only [sub_zero,massSq] using hd
    linarith only [hd',hm]
  have hEA := hEn a hA0 hMA hda.le
  have hEB := hEn b hB0 hMB hdb.le
  have hEC := hEn c hC0 hMC hdc.le
  have hXA : ∀ x, ‖x‖ = Real.sqrt (I i).dim → Xop s (I i).ρ a x = b x :=
    fun x hx ↦ (r.chain i x hx).2.1
  have hXB : ∀ x, ‖x‖ = Real.sqrt (I i).dim → Xop s (I i).ρ b x = c x :=
    fun x hx ↦ (r.chain i x hx).2.2
  have hGA : s*roundGradSq (I i).dim a ≤ B :=
    scaled_volume_gradient_le_of_chain hn h hB ha hb hXA hB0 hA0 hMA hMB
  have hGB : s*roundGradSq (I i).dim b ≤ B :=
    scaled_volume_gradient_le_of_chain hn h hB hb hc hXB hC0 hB0 hMB hMC
  let N := smoothFormNorm (I i).dim (I i).ρ (I i).A
  have hNA : N s a ≤ K := Real.sqrt_le_sqrt (by linarith only [hMA,hEA,hGA,hB])
  have hNB : N s b ≤ K := Real.sqrt_le_sqrt (by linarith only [hMB,hEB,hGB,hB])
  have hNC : N 0 c ≤ K := by
    apply Real.sqrt_le_sqrt
    rw [zero_mul,add_zero]
    linarith only [hMC,hEC,hB]
  have hMassC : Real.sqrt (massSq (τ i) c) ≤ K :=
    Real.sqrt_le_sqrt (by linarith only [hMC,hB])
  have h1 := actualAmplitudeMajorant_formNorm_massBudget hn (p i) h hs ha hb hc
  have h2 := actualAmplitudeMajorant_order hn (p i) h hs _ _ _
    (roundGraph_X_next_of_smooth (p i) h s ha hb hXA)
    (roundGraph_X_next_of_smooth (p i) h s hb hc hXB)
  exact ⟨h1.trans (by linarith only [hNA,hNB,hNC,hMassC]),h2⟩

end YauGap.Endpoint
