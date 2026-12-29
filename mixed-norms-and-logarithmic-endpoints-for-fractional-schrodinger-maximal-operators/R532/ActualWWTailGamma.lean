module
public import R532.ActualWWTailChord

@[expose] public section
namespace R532
open Set Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Actual last contact with a level in a compact interval, followed
by exact strict above-level property. -/
theorem ww_last_level_contact {g:ℝ → ℝ}{a y:ℝ}(ha:0 ≤ a)(hg:ContinuousOn g (Icc 0 a))
    (hTop:y < g a)(hLow:∃x∈Icc 0 a,g x ≤ y):
    ∃b∈Icc 0 a,g b=y∧∀x∈Icc b a,y ≤ g x:=by
  obtain ⟨x,hx,hxy⟩:=hLow
  have hg':ContinuousOn g (Icc x a):=hg.mono (Icc_subset_Icc_left hx.1)
  obtain ⟨z,hz,hzy⟩:=intermediate_value_Icc hx.2 hg' ⟨hxy,hTop.le⟩
  let K:=Icc (0:ℝ) a∩g ⁻¹' {y}
  have hKc:IsCompact K:=isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hK0:K.Nonempty:=⟨z,⟨⟨hx.1.trans hz.1,hz.2⟩,hzy⟩⟩
  obtain ⟨b,hb,hMax⟩:=hKc.exists_isMaxOn hK0 continuous_id.continuousOn
  have hby:g b=y:=hb.2
  refine ⟨b,hb.1,hby,?_⟩
  intro v hv
  by_contra! hvBad
  have hbv:b < v:=lt_of_le_of_ne hv.1 (by intro he;subst v;linarith)
  have hg'':ContinuousOn g (Icc v a):=hg.mono (Icc_subset_Icc_left (hb.1.1.trans hv.1))
  obtain ⟨w,hw,hwy⟩:=intermediate_value_Icc hv.2 hg'' ⟨hvBad.le,hTop.le⟩
  have hW:w∈K:=⟨⟨hb.1.1.trans (hv.1.trans hw.1),hw.2⟩,hwy⟩
  have hwb:w ≤ b:=hMax hW
  linarith [hw.1]

/-- Simple scalar gamma control: the selected coarse point either has
g(b) <=g(1), or is an actual prefix minimum of g=f−t x. At the same time
the terminal chord has true positive length, local lower profile and
slope no smaller than the original monotone profile's average slope.
This is the geometric core of WW Lemma2.23; no covering-count or
physical gamma identification is silently assumed here. -/
theorem ww_actual_tail_gamma {f:ℝ → ℝ}(hLip:LipschitzOnWith 1 f (Icc 0 1))
    (hMono:MonotoneOn f (Icc 0 1)){η t:ℝ}(hη:0 < η)(hη1:η ≤ 1):
    let g:=fun x=> f x-t*x
    ∃b∈Ico (0:ℝ) 1,η^(⌈1/η⌉₊+1) ≤ 1-b∧
      wwTailSlope f 0 ≤ wwTailSlope f b∧wwTailGood f η b∧
      (g b ≤ g 1∨∀x∈Icc 0 b,g b ≤ g x):=by
  intro g
  obtain ⟨a,ha,hLen,hS,hGood⟩:=ww_actual_tail_chord hLip hMono hη hη1
  have ha0:0 ≤ a:=ha.1
  have ha1:a < 1:=ha.2
  have hEq:=wwTailSlope_identity f ha1
  by_cases hA:g a ≤ g 1
  · exact ⟨a,ha,hLen,hS,hGood,Or.inl hA⟩
  · have hAt:g 1 < g a:=lt_of_not_ge hA
    have hst:wwTailSlope f a < t:=by
      apply (div_lt_iff₀ (sub_pos.mpr ha1)).2
      dsimp[g] at hAt
      linarith
    have hg:ContinuousOn g (Icc (0:ℝ) a):= (hLip.continuousOn.sub (continuous_const.mul continuous_id).continuousOn).mono
      (Icc_subset_Icc_right ha1.le)
    by_cases hLow:∃x∈Icc (0:ℝ) a,g x ≤ g 1
    · obtain ⟨b,hb,hby,hPost⟩:=ww_last_level_contact ha0 hg hAt hLow
      have hb1:b < 1:=hb.2.trans_lt ha1
      have hsb:wwTailSlope f b=t:=by
        apply (div_eq_iff (sub_pos.mpr hb1).ne').2
        dsimp[g] at hby
        linarith
      refine ⟨b,⟨hb.1,hb1⟩,hLen.trans (by linarith [hb.2]),?_,?_,Or.inl hby.le⟩
      · exact hS.trans (by rw [hsb];exact hst.le)
      · intro x hx
        by_cases hxa:x ≤ a
        · have H:=hPost x ⟨hx.1,hxa⟩
          dsimp[g] at H
          rw [hsb]
          have hE:0 ≤ η*(1-b):=mul_nonneg hη.le (sub_nonneg.mpr hb1.le)
          linarith
        · have H:=hGood x ⟨(le_of_not_ge hxa),hx.2⟩
          rw [hsb]
          have h1:=mul_le_mul_of_nonneg_right hst.le (sub_nonneg.mpr hx.2)
          have h2:=mul_le_mul_of_nonneg_left (show 1-a ≤ 1-b by linarith [hb.2]) hη.le
          linarith
    · obtain ⟨b,hb,hMin⟩:=isCompact_Icc.exists_isMinOn ⟨0,by simp [ha0]⟩ hg
      have hb1:b < 1:=hb.2.trans_lt ha1
      have hsb:t > wwTailSlope f b:=by
        have H:g 1 < g b:=lt_of_not_ge (fun h=> hLow ⟨b,hb,h⟩)
        apply (div_lt_iff₀ (sub_pos.mpr hb1)).2
        dsimp[g] at H
        linarith
      have hsb':wwTailSlope f a ≤ wwTailSlope f b:=by
        have H:=hMin (a:=a) ⟨ha0,le_rfl⟩
        change g b ≤ g a at H
        dsimp[g] at H
        have h0:0 ≤ a-b:=sub_nonneg.mpr hb.2
        have h1:=mul_le_mul_of_nonneg_right hst.le h0
        have h2:=wwTailSlope_identity f hb1
        apply le_of_mul_le_mul_right _ (sub_pos.mpr hb1)
        nlinarith only [H,h0,h1,hEq,h2]
      refine ⟨b,⟨hb.1,hb1⟩,hLen.trans (by linarith [hb.2]),hS.trans hsb',?_,
        Or.inr (fun x hx=> hMin ⟨hx.1,hx.2.trans hb.2⟩)⟩
      intro x hx
      by_cases hxa:x ≤ a
      · have H:=hMin (a:=x) ⟨hb.1.trans hx.1,hxa⟩
        change g b ≤ g x at H
        dsimp[g] at H
        have h2:=wwTailSlope_identity f hb1
        have h3:=mul_le_mul_of_nonneg_right hsb.le (sub_nonneg.mpr hx.1)
        have h4:0 ≤ η*(1-b):=mul_nonneg hη.le (sub_nonneg.mpr hb1.le)
        nlinarith only [H,h2,h3,h4]
      · have H:=hGood x ⟨le_of_not_ge hxa,hx.2⟩
        have h1:=mul_le_mul_of_nonneg_right hsb' (sub_nonneg.mpr hx.2)
        have h2:=mul_le_mul_of_nonneg_left (show 1-a ≤ 1-b by linarith [hb.2]) hη.le
        linarith

end
end R532
