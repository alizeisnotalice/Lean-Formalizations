module
public import R532.ActualMixedLowerWitness

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixed_zero_witness {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(p:ℝ≥0∞)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ∃d b:ℝ,0<d∧0≤b∧actualMixedWitness α s γ κ τ p U 1 1 d 1 b:=by
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hU c hc
  obtain ⟨a,ha,hWa⟩:=actualMixedWeight_annular_lower s γ κ τ
  let d:=a/(4*Real.pi)
  let b:=(2*Real.pi*2)^((1/p).toReal)*(eLpNorm actualMixedPhysicalProfile p volume).toReal
  have hd:0<d:=by dsimp[d];positivity
  have hb:0≤b:=by dsimp[b];positivity
  refine ⟨d,b,hd,hb,?_⟩
  let N₀:=max 2 (1/δ)
  refine ⟨N₀,fun N hN hN1=>?_⟩
  have hN2:2≤N:=(le_max_left _ _).trans hN
  have hN0:0<N:=by linarith
  let h:=2/N
  have hh:0<h:=by dsimp[h];positivity
  have hW:2≤h*N:=by dsimp[h];field_simp <;> norm_num
  let f:=(actualMixedPacket N hh).compSubConstCLM ℂ c
  let E:=Icc (c-1/(2*N)) (c+1/(2*N))
  have hE:MeasurableSet E:=measurableSet_Icc
  have hEvol:volume.real E=1/N:=by
    unfold E Measure.real
    rw [Real.volume_Icc,ENNReal.toReal_ofReal]
    · field_simp [hN0.ne'] <;> ring
    · linarith [show 0<1/(2*N) by positivity]
  have hEpos:0<volume E:=by
    by_contra! H
    have hz:volume E=0:=le_antisymm H bot_le
    rw [show volume.real E=(volume E).toReal from rfl,hz,ENNReal.toReal_zero] at hEvol
    exact (one_div_pos.mpr hN0).ne' hEvol.symm
  have hEfin:volume E<⊤:=measure_Icc_lt_top
  have hEU:E⊆U:=by
    intro x hx
    apply hBall
    change dist x c<δ
    rw [Real.dist_eq]
    have hx':|x-c|≤1/(2*N):=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hNδ:1/δ≤N:=(le_max_right _ _).trans hN
    have h1:1/N≤δ:=(div_le_iff₀ hN0).2 (by
      have H:1≤N*δ:=by
        have H:= (div_le_iff₀ hδ).mp hNδ
        linarith
      simpa [mul_comm] using H)
    have hHalf:1/(2*N)<1/N:=by exact div_lt_div_of_pos_left zero_lt_one hN0 (by linarith)
    exact hx'.trans_lt (hHalf.trans_le h1)
  have hScale:h=2*N^(-1:ℝ):=by unfold h;rw [Real.rpow_neg_one,div_eq_mul_inv]
  refine ⟨f,E,hE,hEU,hEpos,hEfin,?_,?_,?_⟩
  · rw [hEvol,Real.rpow_neg_one,one_mul,one_div]
  · rw [show eLpNorm f p volume=eLpNorm (actualMixedPacket N hh) p volume from actualMixedInput_translate_norm _ c p]
    have H:=actualMixed_packet_norm_upper hh hN0 (by norm_num : (0:ℝ)<2) hScale p
    exact (by simpa [b, mul_comm 2] using H.le)
  · intro x hx
    have hx':|x-c|≤1/(2*N):=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    let k:=a*N^(-s)/actualLogWeight γ κ τ N
    have hk:0<k:=div_pos (mul_pos ha (Real.rpow_pos_of_pos hN0 _)) (actualLogWeight_pos _ _ _ _)
    have hPhase:∀z∈Icc (-1:ℝ) 1,|(x-c)*(N+z/h)+(0:ℝ)*|N+z/h|^α-(x-c)*N|≤1:=by
      intro z hz
      rw [show (x-c)*(N+z/h)+0*|N+z/h|^α-(x-c)*N=(x-c)*(z/h) by ring,abs_mul,abs_div,abs_of_pos hh]
      have H:=mul_le_mul hx' (div_le_div_of_nonneg_right (abs_le.mpr hz) hh.le) (div_nonneg (abs_nonneg _) hh.le) (by positivity)
      refine H.trans ?_
      dsimp[h]
      field_simp [hN0.ne']
      norm_num
    have H:=actualMixedPacket_phase_lower hα hh hk.le
      (fun z hz=>hWa N hN2 _ (actualMixedPacket_annular hN2 hh hW z hz)) hPhase
    rw [actualMixedInput_translate_maximal]
    exact (ENNReal.ofReal_le_ofReal (show d*N^(-s)/actualLogWeight γ κ τ N≤_ from by
      refine H.trans' ?_
      dsimp[d,k];ring_nf;exact le_rfl)).trans
      (actualMixedPacket_maximal_lower hα (t:=0) (by norm_num) s γ κ τ (x-c) N hh)

theorem actualMixed_moving_witness {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ)(p:ℝ≥0∞)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ∃d b:ℝ,0<d∧0≤b∧actualMixedWitness α s γ κ τ p U (1-α/2) (1-α) d (α/4) b:=by
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hU c hc
  obtain ⟨a,ha,hWa⟩:=actualMixedWeight_annular_lower s γ κ τ
  let d:=a/(4*Real.pi)
  let b:=(2*Real.pi*4)^((1/p).toReal)*(eLpNorm actualMixedPhysicalProfile p volume).toReal
  have hd:0<d:=by dsimp[d];positivity
  have hb:0≤b:=by dsimp[b];positivity
  refine ⟨d,b,hd,hb,?_⟩
  have hV:Tendsto (actualMixedMovingSpeed α) atTop (𝓝 0):=by
    unfold actualMixedMovingSpeed
    have H:=tendsto_rpow_neg_atTop (show 0<1-α by linarith)
    rw [show -(1-α)=α-1 by ring] at H
    simpa only [mul_zero] using H.const_mul α
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.1 ((tendsto_order.1 hV).2 δ hδ)
  refine ⟨max 2 N₀,fun N hN hN1=>?_⟩
  have hN2:2≤N:=(le_max_left _ _).trans hN
  have hN0:0<N:=by linarith
  let h:=actualMixedMovingWidth α N
  let v:=actualMixedMovingSpeed α N
  have hv:0<v:=mul_pos hα (Real.rpow_pos_of_pos hN0 _)
  have hvδ:v<δ:=hN₀ N ((le_max_right _ _).trans hN)
  obtain ⟨hh,hW⟩:=actualMixed_moving_width hα hN2
  change 0<h at hh
  change 2≤h*N at hW
  let f:=(actualMixedPacket N hh).compSubConstCLM ℂ c
  let E:=Icc (c-v/2) (c-v/4)
  have hE:MeasurableSet E:=measurableSet_Icc
  have hEvol:volume.real E=v/4:=by
    unfold E Measure.real
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have hEfin:volume E<⊤:=measure_Icc_lt_top
  have hEpos:0<volume E:=by
    by_contra! hc
    have hz:volume E=0:=le_antisymm hc bot_le
    rw [show volume.real E=(volume E).toReal from rfl,hz,ENNReal.toReal_zero] at hEvol
    linarith
  have hEU:E⊆U:=by
    intro x hx
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    have hx':|x-c|≤v/2:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact hx'.trans_lt (by linarith)
  have hScale:h=4*N^(-(1-α/2)):=by unfold h actualMixedMovingWidth;congr 2 <;> ring
  refine ⟨f,E,hE,hEU,hEpos,hEfin,?_,?_,?_⟩
  · rw [hEvol,show -(1-α)=α-1 by ring]
    unfold v actualMixedMovingSpeed
    ring
  · rw [show eLpNorm f p volume=eLpNorm (actualMixedPacket N hh) p volume from actualMixedInput_translate_norm _ c p]
    have H:=actualMixed_packet_norm_upper hh hN0 (by norm_num : (0:ℝ)<4) hScale p
    exact H.le
  · intro x hx
    let t:= -(x-c)/v
    have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith [hx.2]) hv.le,(div_le_one hv).2 (by linarith [hx.1])⟩
    have he:x-c= -t*v:=by dsimp[t];field_simp [hv.ne'] <;> ring
    let k:=a*N^(-s)/actualLogWeight γ κ τ N
    have hk:0<k:=div_pos (mul_pos ha (Real.rpow_pos_of_pos hN0 _)) (actualLogWeight_pos _ _ _ _)
    have hPhase:∀z∈Icc (-1:ℝ) 1,|(x-c)*(N+z/h)+t*|N+z/h|^α-((x-c)*N+t*N^α)|≤1:=by
      intro z hz
      rw [he]
      exact actualMixed_moving_phase hα hα1 hN2 ht (abs_le.mpr hz)
    have H:=actualMixedPacket_phase_lower hα hh hk.le
      (fun z hz=>hWa N hN2 _ (actualMixedPacket_annular hN2 hh hW z hz)) hPhase
    rw [actualMixedInput_translate_maximal]
    have hd':d*N^(-s)/actualLogWeight γ κ τ N=k/(4*Real.pi):=by dsimp[d,k];ring
    rw [hd']
    exact (ENNReal.ofReal_le_ofReal H).trans
      (actualMixedPacket_maximal_lower hα (t:=t) (by rw [abs_of_nonneg ht.1];exact ht.2) s γ κ τ (x-c) N hh)

end
end R532
