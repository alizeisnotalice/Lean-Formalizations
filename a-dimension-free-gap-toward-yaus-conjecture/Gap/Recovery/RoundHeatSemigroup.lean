module

public import Gap.Recovery.RoundMarkov
public import Gap.Recovery.RoundHeatUniqueness

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter Selection Moving YauGap.Limit
open scoped InnerProductSpace ContDiff Topology

/-- The regularity of the classical kernel at strictly positive heat
times needed for differentiating space-integrated moments. -/
def RoundHeatJointLaplacian {n : ℕ} (K : RoundKernel n) : Prop :=
  ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
    ContinuousOn (fun p : ℝ × Amb n => lapS (heatApply K p.1 f) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})

set_option maxHeartbeats 600000 in
/-- Composition follows from energy uniqueness for smooth initial data on the actual sphere. -/
theorem round_heatKernel_semigroup_smooth_ae {n : ℕ} (hn : 0 < n)
    {K : RoundKernel n} (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    heatApply K (t+s) f =ᵐ[round n] heatApply K t (heatApply K s f) := by
  let u : ℝ → Amb n → ℝ := fun r => heatApply K r f
  let g : Amb n → ℝ := u s
  let w : ℝ → Amb n → ℝ := fun r => u (r+s)
  let v : ℝ → Amb n → ℝ := fun r => heatApply K r g
  have hu : SolvesRoundHeat f u := hK.2.2.2 f hf
  have hg : ContDiff ℝ ∞ g := hu.2.1 s hs
  have hw : SolvesRoundHeat g w := solvesRoundHeat_time_shift hu hs.le
  have hv : SolvesRoundHeat g v := hK.2.2.2 g hg
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left 0 C₀
  have hF (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |f x| ≤ C := by
    have hx' : x ∈ sphere (0 : Amb n) (Real.sqrt n) := by
      simpa only [mem_sphere, dist_zero_right] using hx
    rw [← Real.norm_eq_abs]
    exact (hC₀ x hx').trans (le_max_right 0 C₀)
  have hU (r : ℝ) (hr : 0 ≤ r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |u r x| ≤ C := by
    change |heatApply K r f x| ≤ C
    exact round_heatKernel_apply_abs_le hK (f := f) hf.continuous C hF hr hx
  have hW (r : ℝ) (hr : 0 ≤ r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |w r x| ≤ C := by
    change |u (r+s) x| ≤ C
    exact hU (r+s) (add_nonneg hr hs.le) x hx
  have hV (r : ℝ) (hr : 0 ≤ r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |v r x| ≤ C := by
    change |heatApply K r g x| ≤ C
    exact round_heatKernel_apply_abs_le hK (f := g) hg.continuous C (fun y hy => hU s hs.le y hy) hr hx
  let T : Set (ℝ × Amb n) := Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}
  let Shift : ℝ × Amb n → ℝ × Amb n := fun p => (p.1+s, p.2)
  have hShiftC : Continuous Shift := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hShiftMap : MapsTo Shift T T := fun p hp => ⟨add_pos hp.1 hs, hp.2⟩
  have hShift : ContinuousOn (fun p : ℝ × Amb n => lapS (w p.1) p.2)
      T := by
    let P : ℝ × Amb n → ℝ := fun p => lapS (u p.1) p.2
    change ContinuousOn (P ∘ Shift) T
    have hc : ContinuousOn P T := hLap f hf
    exact hc.comp hShiftC.continuousOn hShiftMap
  exact round_heat_unique_ae hn hw hv C C hC hC hW hV hShift (hLap g hg) t ht

theorem heatApply_congr_ae_of_ne_zero {n : ℕ} (K : RoundKernel n) {t : ℝ} (ht : t ≠ 0)
    {f g : Amb n → ℝ} (hfg : f =ᵐ[round n] g) :
    heatApply K t f = heatApply K t g := by
  funext x
  simp only [heatApply, ite_eq_right ht]
  apply integral_congr_ae
  exact hfg.mono fun y hy => congrArg (K t x y * ·) hy

theorem roundHeatL2_comp {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    roundHeatL2 hK (add_pos ht hs) = (roundHeatL2 hK ht).comp (roundHeatL2 hK hs) := by
  let A := roundHeatL2 hK (add_pos ht hs)
  let B := (roundHeatL2 hK ht).comp (roundHeatL2 hK hs)
  let E : Set (Lp ℝ 2 (round n)) := {f | A f = B f}
  have hClosed : IsClosed E := isClosed_eq A.continuous B.continuous
  have hDens : DenseRange (roundH2Value : RoundDomain n → Lp ℝ 2 (round n)) := by
    simpa [shiftedRoundLoad] using
      denseRange_shiftedRoundLoad (n := n) hn (a := 1) (b := 0) zero_lt_one le_rfl
  have hTests := hDens.comp (smoothRoundH2_denseRange (round_support n)) roundH2Value.continuous
  apply ContinuousLinearMap.ext
  intro f
  change f ∈ E
  apply closure_minimal _ hClosed (hTests f)
  rintro _ ⟨g, rfl⟩
  let hg := SmoothSphereTests.smooth g
  let v := smoothRoundH2 (round n) (round_support n) g.val hg
  let G := roundH2Value v
  have hRep : G =ᵐ[round n] g.val :=
    (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  change A G = B G
  apply Lp.ext
  have hAG : A G =ᵐ[round n] heatApply K (t+s) g.val :=
    (roundHeatL2_ae hK (add_pos ht hs) G).trans
      (Filter.Eventually.of_forall (congrFun (heatApply_congr_ae_of_ne_zero K (add_pos ht hs).ne' hRep)))
  have hSG : roundHeatL2 hK hs G =ᵐ[round n] heatApply K s g.val :=
    (roundHeatL2_ae hK hs G).trans
      (Filter.Eventually.of_forall (congrFun (heatApply_congr_ae_of_ne_zero K hs.ne' hRep)))
  have hBG : B G =ᵐ[round n] heatApply K t (heatApply K s g.val) :=
    (roundHeatL2_ae hK ht (roundHeatL2 hK hs G)).trans
      (Filter.Eventually.of_forall (congrFun (heatApply_congr_ae_of_ne_zero K ht.ne' hSG)))
  exact hAG.trans ((round_heatKernel_semigroup_smooth_ae hn hK hLap hg hs ht.le).trans hBG.symm)

/-- Physical round L² heat operator, using the identity at time zero. -/
def roundHeatOperator {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K) (t : ℝ) :
    Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n) :=
  if ht : 0 < t then roundHeatL2 hK ht else ContinuousLinearMap.id ℝ _

theorem roundHeatOperator_norm_apply_le {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    (t : ℝ) (f : Lp ℝ 2 (round n)) : ‖roundHeatOperator hK t f‖ ≤ ‖f‖ := by
  unfold roundHeatOperator
  split_ifs with ht
  · exact ((roundHeatL2 hK ht).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right (roundHeatL2_contraction hK ht) (norm_nonneg f))
  · simp

theorem roundHeatOperator_comp {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    roundHeatOperator hK (t+s) = (roundHeatOperator hK t).comp (roundHeatOperator hK s) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [roundHeatOperator]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [roundHeatOperator]
  simpa [roundHeatOperator, add_pos ht' hs', ht', hs'] using roundHeatL2_comp hn hK hLap hs' ht'

theorem roundHeatOperator_eq_classical {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    roundHeatOperator hK t ((memLp_roundSupport (round_support n) hf.continuous).toLp f) =
      classicalRoundHeatLp f hf (fun r => heatApply K r f) (hK.2.2.2 f hf) t := by
  unfold roundHeatOperator classicalRoundHeatLp
  split_ifs with ht
  · apply Lp.ext
    let F := (memLp_roundSupport (round_support n) hf.continuous).toLp f
    have hF : F =ᵐ[round n] f := MemLp.coeFn_toLp _
    change roundHeatL2 hK ht F =ᵐ[round n] _
    apply (roundHeatL2_ae hK ht F).trans
    rw [heatApply_congr_ae_of_ne_zero K ht.ne' hF]
    exact (MemLp.coeFn_toLp _).symm
  · rfl

/-- Strong continuity on the entire round L² space, from positivity and
classical continuity on the dense smooth restrictions. -/
theorem roundHeatOperator_continuousOn {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (f : Lp ℝ 2 (round n)) :
    ContinuousOn (fun t => roundHeatOperator hK t f) (Ici (0 : ℝ)) := by
  have hDens : DenseRange (roundH2Value : RoundDomain n → Lp ℝ 2 (round n)) := by
    simpa [shiftedRoundLoad] using
      denseRange_shiftedRoundLoad (n := n) hn (a := 1) (b := 0) zero_lt_one le_rfl
  have hTests := hDens.comp (smoothRoundH2_denseRange (round_support n)) roundH2Value.continuous
  intro t ht
  apply Metric.continuousWithinAt_iff.2
  intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hNear⟩ :=
    Metric.mem_closure_iff.1 (hTests f) (ε / 3) (by positivity)
  let hg := SmoothSphereTests.smooth g
  let G := (memLp_roundSupport (round_support n) hg.continuous).toLp g.val
  have hNorm : ‖f - G‖ < ε / 3 := by
    change dist _ G < ε / 3 at hNear
    simpa [dist_eq_norm, norm_sub_rev] using hNear
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let B := max 0 B₀
  have hB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |g.val x| ≤ B := by
    have hx' : x ∈ sphere (0 : Amb n) (Real.sqrt n) := by
      simpa only [mem_sphere, dist_zero_right] using hx
    rw [← Real.norm_eq_abs]
    exact (hB₀ x hx').trans (le_max_right _ _)
  have hG : ContinuousOn (fun r => roundHeatOperator hK r G) (Ici (0 : ℝ)) := by
    simp_rw [G, roundHeatOperator_eq_classical hK hg]
    exact classicalRoundHeatLp_continuousOn hg (hK.2.2.2 g.val hg) B
      (fun _ hr _ hx => round_heatKernel_apply_abs_le hK hg.continuous B hB hr hx)
  obtain ⟨δ, hδ, hDist⟩ := Metric.continuousWithinAt_iff.1 (hG t ht) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun r hr hr' => ?_⟩
  have hrDist : dist (roundHeatOperator hK r G) (roundHeatOperator hK t G) < ε / 3 :=
    hDist hr hr'
  have hBound (p : ℝ) : dist (roundHeatOperator hK p f) (roundHeatOperator hK p G) ≤ ‖f-G‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact roundHeatOperator_norm_apply_le hK p (f-G)
  calc
    _ ≤ dist (roundHeatOperator hK r f) (roundHeatOperator hK r G) +
        dist (roundHeatOperator hK r G) (roundHeatOperator hK t G) +
        dist (roundHeatOperator hK t G) (roundHeatOperator hK t f) := by
      rw [add_assoc]
      exact (dist_triangle (roundHeatOperator hK r f) (roundHeatOperator hK r G)
        (roundHeatOperator hK t f)).trans (add_le_add_right
          (dist_triangle (roundHeatOperator hK r G) (roundHeatOperator hK t G)
            (roundHeatOperator hK t f)) _)
    _ < ε := by
      rw [dist_comm (roundHeatOperator hK t G)]
      linarith [hBound r, hBound t]

end YauGap.Recovery
