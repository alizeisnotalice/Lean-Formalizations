module

public import Gap.Recovery.AnnulusWeakTransfer
public import Gap.Recovery.AnnulusWeakRootEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

set_option maxHeartbeats 800000 in
/-- The actual bounded H¹ annulus charge estimate for a real charge,
using the normalized time average of the physical angle. -/
theorem actual_annulus_charge_weak_real_open {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e p : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      {dv de dp : Amb n → Amb n} (hV : VolumeHOne V dv) (he : VolumeHOne e de)
      (hp : VolumeHOne p dp) (hVm : Measurable V)
      {Mv Me : ℝ} (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
      (hVb : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 Mv)
      (heB : ∀ᵐ x ∂round n, |e x| ≤ Me)
      {l s d N : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d)
      (hd₁ : d < 1) (hN : 0 ≤ N)
      (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂round n, |p x| ≤ C₀*|e x| *Real.sqrt (V x))
      (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A dp) Y)^2 ≤
          N*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let L := scaledChargeAnnulus n l s ρ p
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ) ≤
        C*(s⁻¹*(2*N))+C*Real.sqrt d*(B₀+∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ) := by
  obtain ⟨C,hC,hTransfer⟩ := annulus_weak_transfer hC₀
  refine ⟨C,hC,?_⟩
  intro n hn ρ V e p A h dv de dp hV he hp hVm Mv Me hMv hMe hVb heB l s d N hl hl₁ hs hd hd₁ hN
    hVJ heJ hpB hDual
  let hn₀ : 0 < n := by omega
  obtain ⟨D⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  obtain ⟨x₀,hx₀⟩ := (round_support n).exists
  have hUP : 0 < D.upper := (D.lower_pos.trans_le (D.lower_le _ hx₀)).trans_le (D.le_upper _ hx₀)
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  let eSq := fun x => e x^2
  let deSq := fun x => (2*e x) • de x
  have hSq : VolumeHOne eSq deSq := volumeHOne_square_bounded he hMe heB
  let P₀ := fun j => regularizedCharge D (t j) p
  let W₀ := fun j => regularizedCharge D (t j) V
  let U₀ := fun j => regularizedCharge D (t j) eSq
  have hT (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  obtain ⟨hPS,hPM,hPD⟩ := round_density_heat_volumeHOne hn₀ D h.1 hp
  obtain ⟨hWS,hWM,hWD⟩ := round_density_heat_volumeHOne hn₀ D h.1 hV
  obtain ⟨hUS,hUM,hUD⟩ := round_density_heat_volumeHOne hn₀ D h.1 hSq
  have hρV : VolumeHOne (ρ*V) (fun x => ρ x • dv x+V x • gradS ρ x) := by
    simpa only [mul_comm ρ V] using volumeHOne_mul_smooth hV h.1
  have hρE : VolumeHOne (ρ*eSq) (fun x => ρ x • deSq x+eSq x • gradS ρ x) := by
    simpa only [mul_comm ρ eSq] using volumeHOne_mul_smooth hSq h.1
  have hρP : VolumeHOne (ρ*p) (fun x => ρ x • dp x+p x • gradS ρ x) := by
    simpa only [mul_comm ρ p] using volumeHOne_mul_smooth hp h.1
  have hρPb : Integrable (ρ*p) (round n) := hρP.1.integrable (by norm_num)
  have hVsrc : ∀ᵐ x ∂round n, |ρ x*V x| ≤ D.upper*Mv := by
    filter_upwards [round_support n] with x hx
    rw [abs_mul,abs_of_nonneg ((h.2.2.2 x hx).1.le),abs_of_nonneg (hVb x hx).1]
    exact mul_le_mul (D.le_upper _ hx) (hVb x hx).2 (hVb x hx).1 hUP.le
  have hEsrc : ∀ᵐ x ∂round n, |ρ x*eSq x| ≤ D.upper*(Me^2) := by
    filter_upwards [round_support n,heB] with x hx he'
    rw [abs_of_nonneg (mul_nonneg ((h.2.2.2 x hx).1.le) (sq_nonneg _))]
    exact mul_le_mul (D.le_upper _ hx) (by simpa only [eSq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he' 2)
      (sq_nonneg _) hUP.le
  have hV₀ : 0 ≤ᵐ[round n] V := (round_support n).mono fun x hx => (hVb x hx).1
  have hE₀ : 0 ≤ᵐ[round n] eSq := ae_of_all _ fun x => sq_nonneg _
  have hDom : ∀ᵐ x ∂round n, p x^2 ≤ C₀^2*eSq x*V x := by
    filter_upwards [hpB,round_support n] with x hx hx'
    simpa only [mul_pow,sq_abs,eSq,Real.sq_sqrt (hVb x hx').1] using
      pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hUL (j : ℕ) : MemLp (U₀ j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hUS j).2.continuous
  have hUlim := tendsto_toLp_of_norm_sq_difference hUL hSq.1
    (by simpa only [U₀,t,regularizedCharge,Real.norm_eq_abs,sq_abs] using hUM)
  obtain ⟨k,hk,hA⟩ := (tendstoInMeasure_of_tendsto_Lp hUlim).exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂round n, ∀ j, (hUL (k j)).toLp (U₀ (k j)) x = U₀ (k j) x :=
    ae_all_iff.mpr fun j => (hUL (k j)).coeFn_toLp
  have hUA : ∀ᵐ x ∂round n, Tendsto (fun j => U₀ (k j) x) atTop (𝓝 (eSq x)) := by
    filter_upwards [hA,hRep,hSq.1.coeFn_toLp] with x hx hy hz
    have hh : Tendsto (fun j => (hUL (k j)).toLp (U₀ (k j)) x) atTop (𝓝 (hSq.1.toLp eSq x)) := hx
    rw [hz] at hh
    exact hh.congr hy
  let P := P₀ ∘ k
  let W := W₀ ∘ k
  let U := U₀ ∘ k
  have hP' (j : ℕ) : ContDiff ℝ ∞ (P j) := (hPS (k j)).2
  have hW' (j : ℕ) : ContDiff ℝ ∞ (W j) := (hWS (k j)).2
  have hU' (j : ℕ) : ContDiff ℝ ∞ (U j) := (hUS (k j)).2
  have hWpos (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W j x :=
    regularizedCharge_nonneg hn₀ D (hT _) hV₀ hx
  have hUpos (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ U j x :=
    regularizedCharge_nonneg hn₀ D (hT _) hE₀ hx
  let BV := max Mv (D.upper*Mv/D.lower)
  have hBV : 0 ≤ BV := hMv.trans (le_max_left _ _)
  have hWB (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |W j x| ≤ BV :=
    (regularizedCharge_abs_le hn₀ D (hT _) (mul_nonneg hUP.le hMv) (hρV.1.integrable (by norm_num))
      hVsrc hx).trans (le_max_right _ _)
  let BE := max (Me^2) (D.upper*Me^2/D.lower)
  have hBE : 0 ≤ BE := (sq_nonneg Me).trans (le_max_left _ _)
  have hUB (j : ℕ) : ∀ᵐ x ∂round n, U j x ∈ Icc 0 BE :=
    (round_support n).mono fun x hx => ⟨hUpos j x hx, (le_abs_self _).trans
      ((regularizedCharge_abs_le hn₀ D (hT _) (mul_nonneg hUP.le (sq_nonneg Me))
        (hρE.1.integrable (by norm_num)) hEsrc hx).trans (le_max_right _ _))⟩
  have hEb : ∀ᵐ x ∂round n, eSq x ∈ Icc 0 BE :=
    heB.mono fun x hx => ⟨sq_nonneg _,(by simpa only [eSq,sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (le_max_left (Me^2) (D.upper*Me^2/D.lower)))⟩
  have hWJ (j : ℕ) (x : RoundSupport n) : Endpoint.roundHeatPrimitive n l (ρ*W j) x.1 ≤ C₀*s :=
    regularizedCharge_primitive hn₀ D h.1 hl.le (hT _) (mul_nonneg hUP.le hMv) hρV.1 hVsrc hVJ x.2
  have hPraw := (hPM.comp hk.tendsto_atTop : Tendsto (fun j => ∫ x,(P j x-p x)^2 ∂round n) atTop (𝓝 0))
  have hPgrad := (hPD.comp hk.tendsto_atTop : Tendsto (fun j => ∫ x,‖gradS (P j) x-dp x‖^2 ∂round n) atTop (𝓝 0))
  have hPmul := (round_smooth_multiplier_approx hP' h.1 hp.1 hp.2.1 hPraw hPgrad).1
  have hPL (j : ℕ) : MemLp (P j*ρ) 2 (round n) :=
    memLp_roundSupport (round_support n) ((hP' j).mul h.1).continuous
  have hP₀ : Tendsto (fun j => ∫ x,|ρ x*P j x-ρ x*p x| ∂round n) atTop (𝓝 0) := by
    simpa only [Pi.mul_apply,mul_comm (_ : ℝ)] using
      round_bounded_lone_of_ltwo hPL (volumeHOne_mul_smooth hp h.1).1 hPmul
  let B := (∫ x,V x ∂weighted ρ) + (2/(s*l))*
    (∫ t in l/2..l, RoundNormal.angularI n hn₀ ρ A t (V ∘ radial n) (V ∘ radial n))
  let E₀ := ∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ
  let L := scaledChargeAnnulus n l s ρ p
  let I := ∫ x,⟪gradS L x,A x (gradS L x)⟫_ℝ*V x ∂weighted ρ
  let u := l*D.upper/s
  have hu : 0 < u := by dsimp [u]; positivity
  have hεBound (ε : ℝ) (hε : 0 < ε) (hεd : d+ε*u ≤ 1) :
      I ≤ C*(s⁻¹*(2*N))+C*Real.sqrt (d+ε*u)*(B+E₀) := by
    let E := fun j => shiftedPositiveRoot ε ∘ U j
    let E₁ := fun x => (2*Real.sqrt (e x^2+ε))⁻¹ • deSq x
    have hE' (j : ℕ) : ContDiff ℝ ∞ (E j) := (shiftedPositiveRoot_smooth hε).comp (hU' j)
    have hEJ' (j : ℕ) : ∀ᵐ x ∂round n,
        Endpoint.roundHeatPrimitive n l (fun y => ρ y*(E j y)^2) x ≤ (d+ε*u)*s := by
      filter_upwards [round_support n] with x hx
      have hh := regularizedCharge_root_primitive hn₀ D h.1 hl.le (hT (k j))
        (mul_nonneg hUP.le (sq_nonneg Me)) hε hρE.1 hE₀ hEsrc heJ hx
      refine hh.trans_eq ?_
      dsimp [u]
      field_simp
    have hDom' (j : ℕ) : ∀ᵐ x ∂weighted ρ, |P j x| ≤ C₀*|E j x| *Real.sqrt (W j x) := by
      filter_upwards [h.2.2.1.2.1] with x hx
      have h1 := regularizedCharge_domination hn₀ D (hT (k j)) hC₀
        (hρE.1.integrable (by norm_num)) (hρV.1.integrable (by norm_num)) hE₀ hV₀ hDom hx
      have h2 : Real.sqrt (U j x) ≤ |E j x| := by
        have hU₁ := hUpos j x hx
        change Real.sqrt (U j x) ≤ |shiftedPositiveRoot ε (U j x)|
        rw [shiftedPositiveRoot_eq hε (by linarith),abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₀) (Real.sqrt_nonneg _))
    have hEL : Tendsto (fun j => ∫ x,‖gradS (E j) x-E₁ x‖^2 ∂round n) atTop (𝓝 0) :=
      shiftedPositiveRoot_approx hε hBE hU' hSq.1 hSq.2.1 hUB hEb hUA (hUD.comp hk.tendsto_atTop)
    obtain ⟨hELp,hEOrder⟩ := shifted_weak_root_energy h D he.1 he.2.1 hε
    have hOut := hTransfer n hn h D hV.1 hρPb hp.2.1 hELp hVm hl hl₁ hs
      (add_nonneg hd (mul_nonneg hε.le hu.le)) hεd hN hBV
      (fun x hx => (abs_of_nonneg (hVb x hx).1).trans_le ((hVb x hx).2.trans (le_max_left _ _))) hDual
      hP' hW' hE' hWpos hWB hWJ hEJ' hDom' hP₀ hPgrad (hWM.comp hk.tendsto_atTop) hEL
    exact hOut.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hEOrder) (mul_nonneg hC (Real.sqrt_nonneg _))))
  have hEvent : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ d+ε*u ≤ 1 := by
    have hlim : Tendsto (fun ε => d+ε*u) (𝓝[>] (0:ℝ)) (𝓝 d) := by
      have hc : Continuous (fun ε : ℝ => d+ε*u) := by fun_prop
      have hct : ContinuousWithinAt (fun ε : ℝ => d+ε*u) (Ioi 0) 0 := hc.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt,zero_mul,add_zero] using hct
    filter_upwards [self_mem_nhdsWithin,hlim.eventually_lt_const hd₁] with ε (hε : 0 < ε) hdε
    exact ⟨hε,hdε.le⟩
  have hR : Tendsto (fun ε => C*(s⁻¹*(2*N))+C*Real.sqrt (d+ε*u)*(B+E₀))
      (𝓝[>] (0:ℝ)) (𝓝 (C*(s⁻¹*(2*N))+C*Real.sqrt d*(B+E₀))) := by
    have hh : Continuous (fun ε : ℝ => C*(s⁻¹*(2*N))+C*Real.sqrt (d+ε*u)*(B+E₀)) := by fun_prop
    have hct : ContinuousWithinAt (fun ε : ℝ => C*(s⁻¹*(2*N))+C*Real.sqrt (d+ε*u)*(B+E₀)) (Ioi 0) 0 :=
      hh.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt,zero_mul,add_zero] using hct
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hR (hEvent.mono fun ε hε => hεBound ε hε.1 hε.2)

end YauGap.Recovery
