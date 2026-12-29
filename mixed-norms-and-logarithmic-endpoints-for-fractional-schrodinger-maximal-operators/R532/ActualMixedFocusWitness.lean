module
public import R532.ActualMixedFocusNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- A physical Schwartz-packet witness with actual support set measure
and input norm exponents. -/
def actualMixedGeneralWitness (α s γ κ τ:ℝ)(p:ℝ≥0∞)(U:Set ℝ)(β θ d e b:ℝ):Prop:=
  ∃N₀:ℝ,∀N≥N₀,1≤N→∃f:SchwartzMap ℝ ℂ,∃E:Set ℝ,MeasurableSet E∧E⊆U∧
     0<volume E∧volume E<⊤∧volume.real E=e*N^(-θ)∧
     (eLpNorm f p volume).toReal≤b*N^(-β)∧
     ∀x∈E,ENNReal.ofReal (d*N^(-s)/actualLogWeight γ κ τ N)≤actualEndpointMaximal α s γ κ τ f x

theorem actualMixedGeneralWitness_force {α s γ κ τ β θ d e b:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (hd:0<d)(he:0<e)(hb:0≤b)(hW:actualMixedGeneralWitness α s γ κ τ p U β θ d e b)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    ∃C N₀:ℝ,∀N≥N₀,N^(β-θ*(1/q).toReal-s)≤C*actualLogWeight γ κ τ N:=by
  obtain ⟨N₀,hN⟩:=hW
  obtain ⟨C,hC,H⟩:=actualMixedWeak_real_test hWeak
  let u:=(1/p).toReal
  let v:=(1/q).toReal
  let K:=C*b/(d*e^v)
  have hE:0<e^v:=Real.rpow_pos_of_pos he _
  have hK:0≤K:=by dsimp[K];positivity
  refine ⟨K,max 1 N₀,fun N hN'=>?_⟩
  have hN1:1≤N:=(le_max_left _ _).trans hN'
  have hN0:0<N:=zero_lt_one.trans_le hN1
  obtain ⟨f,E,hEmeas,hEU,hE0,hEfin,hEvol,hFn,hPt⟩:=hN N ((le_max_right _ _).trans hN') hN1
  have hW0:0<actualLogWeight γ κ τ N:=actualLogWeight_pos _ _ _ _
  have hlevel:0<d*N^(-s)/actualLogWeight γ κ τ N:=div_pos (mul_pos hd (Real.rpow_pos_of_pos hN0 _)) hW0
  have H1:=H f E hEmeas hEU hE0 hEfin _ hlevel hPt
  have H2:=H1.trans (mul_le_mul_of_nonneg_left hFn hC.le)
  change d*N^(-s)/actualLogWeight γ κ τ N*(volume.real E)^v≤C*(b*N^(-β)) at H2
  rw [hEvol,Real.mul_rpow he.le (Real.rpow_nonneg hN0.le _),←Real.rpow_mul hN0.le] at H2
  have hF:0<N^(-β):=Real.rpow_pos_of_pos hN0 _
  have H3: d*e^v*N^(β-θ*v-s)≤C*b*actualLogWeight γ κ τ N:=by
    apply le_of_mul_le_mul_right _ hF
    have H:=mul_le_mul_of_nonneg_right H2 hW0.le
    have hPow:N^(β-θ*v-s)*N^(-β)=N^(-s)*N^(-θ*v):=by
      rw [←Real.rpow_add hN0,←Real.rpow_add hN0]
      congr 1 <;> ring
    calc
      _ = d*e^v*(N^(β-θ*v-s)*N^(-β)):=by ring
      _ = d*e^v*(N^(-s)*N^(-θ*v)):=by rw[hPow]
      _ = (d*N^(-s)/actualLogWeight γ κ τ N*(e^v*N^(-θ*v)))*actualLogWeight γ κ τ N:=by field_simp [hW0.ne'] <;> ring
      _ ≤ _:=by simpa only [mul_assoc,mul_comm,mul_left_comm] using H
  apply (le_of_mul_le_mul_left _ (show 0<d*e^v by positivity))
  calc
    _≤_:=H3
    _=d*e^v*(K*actualLogWeight γ κ τ N):=by dsimp[K];field_simp [hd.ne',hE.ne'] <;> ring

theorem actualMixed_focus_witness {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ){p:ℝ≥0∞}(hp:1≤p)
    {U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ∃d b:ℝ,0<d∧0≤b∧actualMixedGeneralWitness α s γ κ τ p U (α/2+(1-α)*(1/p).toReal) 1 d 1 b:=by
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hBall⟩:=Metric.isOpen_iff.mp hU c hc
  obtain ⟨a,ha,hWa⟩:=actualMixedWeight_annular_lower s γ κ τ
  let d:=a/(4*Real.pi)
  obtain ⟨b,hb,hNorm⟩:=actualMixedFocusPacket_norm_upper hα hα1 hp
  have hd:0<d:=by dsimp[d];positivity
  refine ⟨d,b,hd,hb,?_⟩
  let N₀:=max 2 (1/δ)
  refine ⟨N₀,fun N hN hN1=>?_⟩
  have hN2:2≤N:=(le_max_left _ _).trans hN
  have hN0:0<N:=by linarith
  let h:=4/N
  have hh:0<h:=by dsimp[h];positivity
  have hW:2≤h*N:=by dsimp[h];field_simp <;> norm_num
  let F:=actualMixedFocusPacket α hh hN2 hW
  let f:=F.compSubConstCLM ℂ c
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
  refine ⟨f,E,hE,hEU,hEpos,hEfin,?_,?_,?_⟩
  · rw [hEvol,Real.rpow_neg_one,one_mul,one_div]
  · rw [show eLpNorm f p volume=eLpNorm F p volume from actualMixedInput_translate_norm _ c p]
    have H:=hNorm N hN2 hh hW rfl
    convert H using 1
    congr 1
    ring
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
    have hd':d*N^(-s)/actualLogWeight γ κ τ N=k/(4*Real.pi):=by dsimp[d,k];ring
    rw [hd']
    refine (ENNReal.ofReal_le_ofReal H).trans ?_
    rw [←actualMixedFocusPacket_focus α s γ κ τ (x-c) hh hN2 hW]
    unfold actualEndpointMaximal
    have ht:actualEndpointTime ((1:ℚ):ℝ)=1:=by norm_num [actualEndpointTime]
    change ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ 1 (x-c) F‖≤_
    rw [←ht]
    exact le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (q:ℝ)) (x-c) F‖) 1

end
end R532
