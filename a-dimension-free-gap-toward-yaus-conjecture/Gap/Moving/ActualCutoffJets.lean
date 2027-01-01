module

public import Gap.Moving.ActualMovingJets
public import Gap.Moving.JointSpatialChain

@[expose] public noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The unsplit time-integrand on the compact interval of active heat times.
Its spatial jets match the actual moving scale, whose later tail is constant in space. -/
theorem actual_cutoff_spatial_jets (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) :
    let H := actualMovingDensity hn p h hε b u q
    let G := fun l x => activeSaturation s H l x/l^97
    let I := Icc t (ε^2/32)
    let D := (univ : Set (Amb n)) ×ˢ I
    (∀ l ∈ I, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) D := by
  let H := actualMovingDensity hn p h hε b u q
  let I := Icc t (ε^2/32)
  let D := (univ : Set ℝ) ×ˢ I
  let C := fun l => scaleCeiling s l/l^97
  let B := fun l => l/scaleCeiling s l
  let φ := fun l z => C l * heatCutoff (B l*z)
  let G := fun l x => activeSaturation s H l x/l^97
  have heq : G = fun l => φ l ∘ H l := by
    funext l x
    change scaleCeiling s l * heatCutoff (l*H l x/scaleCeiling s l) / l^97 =
      (scaleCeiling s l/l^97) * heatCutoff ((l/scaleCeiling s l)*H l x)
    have he : l*H l x/scaleCeiling s l = (l/scaleCeiling s l)*H l x := by ring
    rw [he]
    ring
  have hC : ContinuousOn C I := by
    have hc : ContinuousOn (scaleCeiling s) I := continuousOn_const.div (continuousOn_id.pow _)
      (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
    exact hc.div (continuousOn_id.pow _) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hB : ContinuousOn B I := by
    have hc : ContinuousOn (scaleCeiling s) I := continuousOn_const.div (continuousOn_id.pow _)
      (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
    exact continuousOn_id.div hc (fun l hl => (scaleCeiling_pos hs (ht.trans_le hl.1)).ne')
  have hSnd : MapsTo Prod.snd D I := fun z hz => hz.2
  have hBC : ContinuousOn (fun z : ℝ × ℝ => B z.2*z.1) D :=
    (hB.comp continuousOn_snd hSnd).mul continuousOn_fst
  have hCc : ContinuousOn (fun z : ℝ × ℝ => C z.2) D := hC.comp continuousOn_snd hSnd
  have hBs : ContinuousOn (fun z : ℝ × ℝ => B z.2) D := hB.comp continuousOn_snd hSnd
  have hp0 : ContinuousOn (fun z : ℝ × ℝ => φ z.2 z.1) D :=
    hCc.mul (heatCutoff_smooth.continuous.comp_continuousOn hBC)
  have hslope (l z : ℝ) : HasDerivAt (φ l) (C l*(saturationSlope (B l*z)*B l)) z := by
    have hb := (hasDerivAt_id z).const_mul (B l)
    simpa only [φ, Function.comp_def,id_eq,mul_one] using
      ((hasDerivAt_heatCutoff (B l*z)).comp z hb).const_mul (C l)
  have hp1 : ContinuousOn (fun z : ℝ × ℝ => deriv (φ z.2) z.1) D := by
    simp_rw [(hslope _ _).deriv]
    exact hCc.mul ((saturationSlope_smooth.continuous.comp_continuousOn hBC).mul hBs)
  have hslope2 (l z : ℝ) : deriv (deriv (φ l)) z =
      C l*((deriv saturationSlope (B l*z)*B l)*B l) := by
    simp_rw [show deriv (φ l) = fun z => C l*(saturationSlope (B l*z)*B l) from funext fun z => (hslope l z).deriv]
    have hd := (saturationSlope_smooth.differentiable (by simp) (B l*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (B l))
    simpa only [Function.comp_def,id_eq,mul_one] using ((hd.mul_const (B l)).const_mul (C l)).deriv
  have hp2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (φ z.2)) z.1) D := by
    simp_rw [hslope2]
    have hDs : Continuous (deriv saturationSlope) := saturationSlope_smooth.continuous_deriv (by simp)
    exact hCc.mul (((hDs.comp_continuousOn hBC).mul hBs).mul hBs)
  have hφ (l : ℝ) : ContDiff ℝ ∞ (φ l) :=
    contDiff_const.mul (heatCutoff_smooth.comp (contDiff_const.mul contDiff_id))
  have hH (l : ℝ) (hl : l ∈ I) : ContDiff ℝ ∞ (H l) :=
    actual_moving_density_smooth hn p h (b := b) hs.le hε u q hq hu (ht.trans_le hl.1)
  have hJ := actual_moving_heat_jets hn p h (b := b) hs.le hε hM u q hq hu ht
  have hchain := joint_spatial_chain hH (fun l _ => hφ l) hJ.1 hJ.2.1 hJ.2.2 hp0 hp1 hp2
  change (∀ l ∈ I, ContDiff ℝ ∞ (G l)) ∧ _
  have hJs : ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ I) ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ I) ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ I) := by
    rw [heq]
    exact hchain
  exact ⟨fun l hl => by rw [heq]; exact (hφ l).comp (hH l hl),hJs⟩

end YauGap.Moving
