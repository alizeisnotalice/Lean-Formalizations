module
public import R532.ActualMixedPacketMaximal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- Restricted weak-norm characterization for the actual maximal
operator, including the essential supremum at q=∞. Every witness set
has strictly positive finite measure, and the restriction is genuinely
almost everywhere on the outcome set. -/
def actualMixedWeakBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:SchwartzMap ℝ ℂ,∀E:Set ℝ,MeasurableSet E→E⊆U→
    0<volume E→volume E<⊤→∀ell:ℝ,0<ell→
    (∀ᵐ x∂volume.restrict E,ENNReal.ofReal ell≤actualEndpointMaximal α s γ κ τ f x)→
    ENNReal.ofReal ell*(volume E)^((1/q).toReal)≤ENNReal.ofReal C*eLpNorm f p volume

theorem actualMixedWeak_real_test {α s γ κ τ:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (h:actualMixedWeakBound α s γ κ τ p q U):
    ∃C:ℝ,0<C∧∀f:SchwartzMap ℝ ℂ,∀E:Set ℝ,MeasurableSet E→E⊆U→
      0<volume E→volume E<⊤→∀ell:ℝ,0<ell→
      (∀x∈E,ENNReal.ofReal ell≤actualEndpointMaximal α s γ κ τ f x)→
      ell*(volume.real E)^((1/q).toReal)≤C*(eLpNorm f p volume).toReal:=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨C,hC,fun f E hE hEU hE0 hEfin ell hell hellM=>?_⟩
  have h:=H f E hE hEU hE0 hEfin ell hell (by
    filter_upwards [ae_restrict_mem (μ:=volume) hE] with x hx
    exact hellM x hx)
  have hf:eLpNorm f p volume<⊤:=f.eLpNorm_lt_top p volume
  have Hfin:ENNReal.ofReal C*eLpNorm f p volume<⊤:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  have Hreal:=ENNReal.toReal_mono Hfin.ne h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hell.le,
    ENNReal.toReal_ofReal hC.le,←ENNReal.toReal_rpow] at Hreal
  exact Hreal

theorem actualMixed_recipient_inverse_bounds {p:ℝ≥0∞}(hp:1≤p):
    (1/p).toReal∈Icc (0:ℝ) 1:=⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa only [ENNReal.ofReal_one,one_div] using ENNReal.inv_le_one.mpr hp)⟩

theorem actualMixedPacket_normReal (N:ℝ){h:ℝ}(hh:0<h)(p:ℝ≥0∞):
    (eLpNorm (actualMixedPacket N hh) p volume).toReal=
      (2*Real.pi*h)^((1/p).toReal)*(eLpNorm actualMixedPhysicalProfile p volume).toReal:=by
  rw [actualMixedPacket_norm N hh,ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal (by positivity)]

theorem actualMixedWeak_force_power {s e γ κ τ:ℝ}
    (H:∃C N₀:ℝ,∀N≥N₀,N^(e-s)≤C*actualLogWeight γ κ τ N):
    e≤s:=by
  by_contra! h
  obtain ⟨C,N₀,hC⟩:=H
  let ε:ℝ:=(e-s)/2
  have hε:0<ε:=by dsimp[ε];linarith
  obtain ⟨P,hP,hPot⟩:=actualLogWeight_potter γ κ τ hε
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos _ _ _ _
  have hC0:0≤C:=by
    let N:=max 1 N₀
    have HN:=hC N (le_max_right _ _)
    exact nonneg_of_mul_nonneg_left ((Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) (e-s)).le.trans HN)
      (actualLogWeight_pos _ _ _ _)
  have hB:∀N≥max 1 N₀,N^ε≤C*P*W:=by
    intro N hN
    have h1:1≤N:=(le_max_left _ _).trans hN
    have hN0:0<N:=zero_lt_one.trans_le h1
    have H':=hPot N 1 h1 le_rfl
    rw [div_one,max_eq_left (Real.rpow_le_rpow (one_div_nonneg.mpr hN0.le)
        ((div_le_one hN0).2 h1 |>.trans h1) hε.le)] at H'
    have hWN:= (div_le_iff₀ hW).mp H'
    have hPow:N^(e-s)=N^ε*N^ε:=by rw [←Real.rpow_add hN0];congr 1;dsimp[ε];ring
    have HN:=hC N ((le_max_right _ _).trans hN)
    rw [hPow] at HN
    have H2:=HN.trans (mul_le_mul_of_nonneg_left hWN hC0)
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hN0 ε)
    exact H2.trans_eq (by ring)
  have hAt:=tendsto_rpow_atTop hε
  obtain ⟨N,hN,hN'⟩:=((eventually_ge_atTop (max (1:ℝ) N₀)).and
    (hAt.eventually (eventually_gt_atTop (C*P*W)))).exists
  exact (not_lt_of_ge (hB N hN)) hN'

theorem actualMixedWeak_force_log {s e γ:ℝ}
    (H:∃C N₀:ℝ,∀N≥N₀,N^(e-s)≤C*actualLogWeight γ 0 0 N)
    (he:s=e):0≤γ:=by
  by_contra! hγ
  obtain ⟨C,N₀,hC⟩:=H
  have hW:Tendsto (actualLogWeight γ 0 0) atTop (𝓝 0):=by
    have H: Tendsto (fun N:ℝ=>(actualLogLevel 1 N)^γ) atTop (𝓝 0):=by
      have H':=tendsto_rpow_neg_atTop (show 0< -γ by linarith)
      rw [neg_neg] at H'
      exact H'.comp (actualLogLevel_atTop 1)
    apply H.congr
    intro N
    simp [actualLogWeight]
  have hT:Tendsto (fun N=>C*actualLogWeight γ 0 0 N) atTop (𝓝 0):=by simpa only [mul_zero] using hW.const_mul C
  obtain ⟨N,hN,hN'⟩:=((eventually_ge_atTop N₀).and ((tendsto_order.1 hT).2 1 zero_lt_one)).exists
  have H:=hC N hN
  rw [he,sub_self,Real.rpow_zero] at H
  exact (not_lt_of_ge H) hN'

end
end R532
