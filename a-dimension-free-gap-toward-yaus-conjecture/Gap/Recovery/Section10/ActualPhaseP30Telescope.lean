module
public import Gap.Recovery.Section10.ActualPhaseP30RemainderLimit
public import Gap.Recovery.Section10.PhaseNonnegativeAssembly
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}
theorem phase_dyadic_fraction_pos_le {h:ℝ}(hh:0<h)(n:ℕ):dyadicHeatFraction h n∈Ioc 0 h:=by
  unfold dyadicHeatFraction
  exact ⟨by positivity,(div_le_self hh.le (one_le_pow₀ (by norm_num:1≤(2:ℝ))))⟩

set_option maxHeartbeats 1700000 in
theorem actual_phase_P30_telescope_of_P28
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ):
    ∃ A>0,∀ {φ₀ φ₁:ℝ→ℝ}(hφ₀:ContDiff ℝ ∞ φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
      {N N' M:ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ₀ v|≤N)(hφDD:∀v,|deriv (deriv φ₀) v|≤N')
      (hφ₁:ContDiff ℝ ∞ φ₁)(hφ₁B:∀v,|φ₁ v|≤1)(hM:0≤M)(hφ₁D:∀v,|deriv φ₁ v|≤M)
      {ℓ:ℝ}(hℓ:0<ℓ){C₁:ℝ}(hC₁:0≤C₁){h:ℝ}(hh:h∈Ioc 0 1)(hSmall:2*A*h^(49/100:ℝ)≤1)
      (hAnn:∀ n,iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowAnnulusBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ)
          (dyadicHeatFraction h n) (dyadicHeatFraction h (n+1)) else 0)≤
        ENNReal.ofReal (C₁*(dyadicHeatFraction h n)^(49/200:ℝ))),
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowEnergyBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ) h else 0)≤
      ENNReal.ofReal ((C₁/(1-(1/2:ℝ)^(49/200:ℝ)))*h^(49/200:ℝ)):=by
  obtain ⟨A,hA,hTail⟩:=actual_phase_P30_remainder_limit Q hj hK hC S
  refine ⟨A,hA,?_⟩
  intro φ₀ φ₁ hφ₀ hφ₀B N N' M hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D ℓ hℓ C₁ hC₁ h hh hSmall hAnn
  obtain ⟨R,hR,hRem⟩:=hTail hφ₀ hφ₀B hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D hℓ
  let P₀ n δ k:=if hδ:0<δ then phaseRowEnergyBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ) (dyadicHeatFraction h n) else 0
  let Q₀ n δ k:=if hδ:0<δ then phaseRowAnnulusBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ)
      (dyadicHeatFraction h n) (dyadicHeatFraction h (n+1)) else 0
  have hStep(n:ℕ):∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,P₀ n δ k≤Q₀ n δ k+P₀ (n+1) δ k:=by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall fun k=>by
      have hd:0<δ:=hδ
      simp only [P₀,Q₀,dif_pos hd]
      apply phaseRowEnergy_step hφ₀.continuous.measurable hφ₀B _ _ _ (phase_dyadic_fraction_pos_le hh.1 (n+1)).1.le
      · exact (S δ hd k).localizedHD_borel hφ₁ ℓ
      · intro i hi
        exact Eventually.of_forall fun t=>((S δ hd k).localizedH_jet hφ₁ hℓ i hi t).2.1
  have hBound:=phase_nonnegative_dyadic_assembly P₀ Q₀ hC₁ (by norm_num:0<(49/200:ℝ)) hh.1 hR hStep hAnn
    (fun n=>hRem hh (phase_dyadic_fraction_pos_le hh.1 n) hSmall)
  have he:dyadicHeatFraction h 0=h:=by simp [dyadicHeatFraction]
  unfold P₀ at hBound
  rw [he] at hBound
  exact hBound
end YauGap.Recovery
