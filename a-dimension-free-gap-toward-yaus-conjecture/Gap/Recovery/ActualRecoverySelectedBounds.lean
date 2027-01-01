module
public import Gap.Endpoint.SelectedTailParameters
public import Gap.Angular.SelectedMajorant
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

/-- The retained response b has the same genuine selected chain volume
and stress form norm, bounded eventually by a dimension-independent
constant. This is the original b needed in the localized charge current. -/
theorem selected_recovery_b_form_bound (I : ℕ→Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i,RoundDensityBounds (I i).ρ) :
    ∀ᶠ i in atTop,(graphClipNorm (p i) (I i).pair (r.s i)
      (smoothGraphMap (I i).dim ⟨r.b i,(r.smooth i).2.2.1⟩))^2≤3*B+1 := by
  have hD := (selected_response_defects_tendsto I r).2.2.1.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [hD] with i hi
  let n := (I i).dim
  let h := (I i).pair
  let τ := weighted (I i).ρ
  let s := r.s i
  let b := r.b i
  let c := r.c₂ i
  let hb := (r.smooth i).2.2.1
  let hc := (r.smooth i).2.2.2
  have hn : 0<n := zero_lt_two.trans_le (I i).dim_ge
  have hB := (massSq_nonneg τ b).trans (show massSq τ b≤B from by
    have h := r.mass_bound i
    have ha := massSq_nonneg τ (r.a i)
    have hy := massSq_nonneg τ (r.y i)
    have hc := massSq_nonneg τ c
    linarith only [h,ha,hy,hc])
  have hMb : massSq τ b≤B := by
    have h := r.mass_bound i
    have ha := massSq_nonneg τ (r.a i)
    have hy := massSq_nonneg τ (r.y i)
    have hc := massSq_nonneg τ c
    linarith only [h,ha,hy,hc]
  have hMc : massSq τ c≤B := by
    have h := r.mass_bound i
    have ha := massSq_nonneg τ (r.a i)
    have hy := massSq_nonneg τ (r.y i)
    have hb := massSq_nonneg τ b
    linarith only [h,ha,hy,hb]
  have hEn : energy τ (I i).A b≤B/2+1 := by
    unfold defectFormValue variance at hi
    rw [(r.centered i).2.2.1] at hi
    have hi' : energy τ (I i).A b-(1/2)*massSq τ b<1 := by simpa only [sub_zero,massSq] using hi
    linarith only [hi',hMb]
  have hVol := scaled_volume_gradient_le_of_chain hn h hB hb hc (fun x hx=>(r.chain i x hx).2.2)
    (r.centered i).2.2.2 (r.centered i).2.2.1 hMb hMc
  change (graphClipNorm (p i) h s (smoothRoundH2 (round n) (round_support n) b hb))^2≤3*B+1
  rw [graphClipNorm_smooth hn (p i) h s hb]
  unfold smoothFormNorm
  have hG : 0≤roundGradSq n b := integral_nonneg fun _=>sq_nonneg _
  change (Real.sqrt (massSq τ b+energy τ (I i).A b+s*roundGradSq n b))^2≤_
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (massSq_nonneg τ b) (h.2.2.1.energy_nonneg b))
    (mul_nonneg (r.scale_pos i).le hG))]
  change massSq τ b+energy τ (I i).A b+s*(∫ x,‖gradS b x‖^2 ∂round n)≤_
  linarith only [hMb,hEn,hVol,hB]

end YauGap.Recovery
