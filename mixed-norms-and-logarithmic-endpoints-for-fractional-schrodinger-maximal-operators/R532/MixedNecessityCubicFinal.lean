module
public import R532.MixedNecessityLpInterpolation
public import R532.CubicStoppingDivergence

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- The genuine cubic small stages force strict power above α/6 on
every nonempty open U, for every p≥2 and arbitrary output q. This uses
only already proved finite physical cubic stages, not a presumed
almost-everywhere divergence principle or diagonal maximal theorem. -/
theorem actualMixed_local_cubic_weak_failure {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:s≤α/6)
    {p q:ℝ≥0∞}(hp:2≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ¬actualMixedWeakBound α s 0 0 0 p q U:=by
  intro hWeak
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hδU⟩:=Metric.isOpen_iff.mp hU c hc
  obtain ⟨C,hC,hT⟩:=actualMixedWeak_real_test hWeak
  let D:=α/6-s
  have hD:0≤D:=sub_nonneg.mpr hs
  obtain ⟨K,hK,hTransfer⟩:=mixedNecessityBessel_bound hD hp
  let B:=max 1 (|c|+δ)
  let η:=δ/2
  let v:=(1/q).toReal
  let L:=(δ/2)^v
  have hL:0<L:=by unfold L;positivity
  let eps:=L/(2*C*K)
  have heps:0<eps:=by unfold eps;positivity
  have hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 0 0 x:=Eventually.of_forall (by simp [actualLogWeight])
  have hSeries:¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*(0:ℝ))*(Real.log ((j+2:ℕ):ℝ))^(-2*(0:ℝ))):=by
    simp [summable_const_iff]
  have H:=cubic_stop_small_stage hα hα1 hW hSeries
  obtain ⟨S,hReal,hE,hRaw,hWt,hTimes,hBig,hCover⟩:=H (1/8) B η eps (by norm_num) (by norm_num)
    (le_max_left _ _) (by unfold η;positivity) heps 1
  let g₀:=shortWeightedInput (α/6) 0 S.f
  have h2:(eLpNorm g₀ 2 volume).toReal≤eps:=by
    have H:=hWt 0 (by omega)
    rw [cubicDivergenceWeighted_eq,cubicDivergenceExponents] at H
    rw [←SchwartzMap.norm_toLp]
    exact H
  have hInf:(eLpNorm g₀ ⊤ volume).toReal≤eps:=by
    have H:=hWt 1 (by omega)
    rw [cubicDivergenceWeighted_eq,cubicDivergenceExponents] at H
    rw [←SchwartzMap.norm_toLp]
    exact H
  have hpNorm:=mixedNecessity_Lp_from_two_top g₀ heps hp h2 hInf
  let g:=shortWeightedInput s 0 S.f
  have hg:shortWeightedInput (-D) 0 g₀=g:=by
    unfold g₀ g
    rw [mixedNecessityWeight_add,show -D+α/6=s by unfold D;ring]
  have hgNorm:(eLpNorm g p volume).toReal≤K*eps:=by
    have HH:=hTransfer g₀
    rw [hg] at HH
    have Hfin:ENNReal.ofReal K*eLpNorm g₀ p volume<⊤:=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (g₀.eLpNorm_lt_top p volume)
    have HH':=(ENNReal.toReal_mono Hfin.ne HH)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK.le] at HH'
    exact HH'.trans (mul_le_mul_of_nonneg_left hpNorm hK.le)
  let I:=Icc (c-δ/2) (c+δ/2)
  let G:=S.E∩I
  have hG:MeasurableSet G:=hE.inter measurableSet_Icc
  have hGfin:volume G<⊤:=(measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hIU:I⊆U:=by
    intro x hx
    apply hδU
    change dist x c<δ
    rw [Real.dist_eq]
    have hX:|x-c|≤δ/2:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    linarith
  have hBo:|c|+δ≤B:=le_max_right _ _
  have hLow:-B≤c-δ/2:=by linarith [neg_abs_le c]
  have hHigh:c+δ/2≤B:=by linarith [le_abs_self c]
  have hμ:=hCover (c-δ/2) (c+δ/2) hLow hHigh
  change (1:ℝ≥0∞)*volume I≤volume G+ENNReal.ofReal η at hμ
  rw [one_mul] at hμ
  have hIv:volume I=ENNReal.ofReal δ:=by
    unfold I
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hIv] at hμ
  have hμr:=ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hGfin, ENNReal.ofReal_lt_top⟩).ne hμ
  rw [ENNReal.toReal_add hGfin.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le,ENNReal.toReal_ofReal (by unfold η;positivity)] at hμr
  have hμG:δ/2≤volume.real G:=by change δ/2≤(volume G).toReal;unfold η at hμr;linarith
  have hG0:0<volume G:=by
    have H:0<volume.real G:=(by positivity:0<δ/2).trans_le hμG
    exact (ENNReal.toReal_pos_iff.mp H).1
  have hInv:mixedNecessityInverse s 0 0 0 g=S.f:=by
    unfold g mixedNecessityInverse
    simpa [shortWeightedInput] using shortWeightedInverse s 0 S.f
  have hGood:∀x∈G,ENNReal.ofReal 1≤actualEndpointMaximal α s 0 0 0 g x:=by
    intro x hx
    obtain ⟨t,ht,hBig'⟩:=hBig x hx.1
    have ht1:|(t:ℝ)|≤1:=by rw [abs_of_pos ((by norm_num:0<(1:ℝ)/8).trans (hTimes t ht).1)]; linarith [(hTimes t ht).2]
    have hEq:actualEndpointMultiplier α s 0 0 0 (t:ℝ) x g=glideObserve α (t:ℝ) S.f x:=by
      rw [mixedNecessity_physical_evolution,hInv]
    refine (ENNReal.ofReal_le_ofReal hBig').trans ?_
    rw [←hEq,←actualEndpointTime_eq ht1]
    exact le_iSup (fun t:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s 0 0 0 (actualEndpointTime (t:ℝ)) x g‖) t
  have H1:=hT g G hG (inter_subset_right.trans hIU) hG0 hGfin 1 zero_lt_one hGood
  rw [one_mul] at H1
  have HL:L≤(volume.real G)^v:=Real.rpow_le_rpow (by positivity) hμG ENNReal.toReal_nonneg
  have H2:=HL.trans (H1.trans (mul_le_mul_of_nonneg_left hgNorm hC.le))
  unfold eps at H2
  have HE:C*(K*(L/(2*C*K)))=L/2:=by field_simp [hC.ne',hK.ne'] <;> ring
  rw [HE] at H2
  linarith

end
end R532
