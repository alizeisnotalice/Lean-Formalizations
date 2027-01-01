module
public import Gap.Recovery.Section10.ActualPhaseP32ChiPair
public import Gap.Recovery.Section10.ActualRetainedWeakPhasePairing
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

def phaseCos (freq:ℝ)(x:ℝ):ℝ:=Real.cos (freq*x)
def phaseSin (freq:ℝ)(x:ℝ):ℝ:=Real.sin (freq*x)
theorem phaseCos_smooth (freq:ℝ):ContDiff ℝ ∞ (phaseCos freq):=Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
theorem phaseSin_smooth (freq:ℝ):ContDiff ℝ ∞ (phaseSin freq):=Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
theorem phaseCos_bound (freq:ℝ)(v:ℝ):|phaseCos freq v|≤1:=Real.abs_cos_le_one _
theorem phaseSin_bound (freq:ℝ)(v:ℝ):|phaseSin freq v|≤1:=Real.abs_sin_le_one _

set_option maxHeartbeats 1500000 in
theorem actual_phase_P32_heat_row (S:ActualPhaseP18Data P δ C hδ)
    {ψ:ℝ→ℝ}(hψ:ContDiff ℝ ∞ ψ)(hψB:∀v,ψ v∈Icc 0 1)
    (freq:ℝ)(i:ℕ)(hi:i∈P.indices){h t:ℝ}(hh:0<h)(ht:0<t):
    let n:=(I k).dim
    let s:=r.s k
    let R:=phaseCos freq
    let J:=phaseSin freq
    let LR:=phaseScaledGraph (P:=P) (phaseCos_smooth freq).continuous.measurable (phaseCos_bound freq) h i t
    let LI:=phaseScaledGraph (P:=P) (phaseSin_smooth freq).continuous.measurable (phaseSin_bound freq) h i t
    let dR:=S.second.displacementMarkerGradient (ψ*R) i t
    let dI:=S.second.displacementMarkerGradient (ψ*J) i t
    let m:=S.second.displacementMarker ψ i t
    let u:=activatedFactor K ∘ P.ctx i t
    s*(∫x,⟪dR x,roundH2Gradient LR x⟫_ℝ∂round n)+s*(∫x,⟪dI x,roundH2Gradient LI x⟫_ℝ∂round n)=
      ∫y,∫x,kernel n (h*t) x y*markerPhase (u y) (m y) (m x) freq (P.list.f i x-P.list.f i y)
        ∂round n∂weighted (I k).ρ:=by
  intro n s R J LR LI dR dI m u
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hR:ContDiff ℝ ∞ R:=phaseCos_smooth freq
  have hI:ContDiff ℝ ∞ J:=phaseSin_smooth freq
  have hjR:=S.second.displacementMarker_jet (hψ.mul hR) i hi t
  have hjI:=S.second.displacementMarker_jet (hψ.mul hI) i hi t
  have hmR:VolumeHOne (fun x=>m x*Real.cos (freq*P.list.f i x)) dR:=by
    apply volumeHOne_congr_ae hjR (ae_of_all _ fun x=>?_) EventuallyEq.rfl
    unfold m ActualPhaseSecondMarkerData.displacementMarker R phaseCos
    simp only [Pi.mul_apply]
    ring
  have hmI:VolumeHOne (fun x=>m x*Real.sin (freq*P.list.f i x)) dI:=by
    apply volumeHOne_congr_ae hjI (ae_of_all _ fun x=>?_) EventuallyEq.rfl
    unfold m ActualPhaseSecondMarkerData.displacementMarker J phaseSin
    simp only [Pi.mul_apply]
    ring
  have hRm:MemLp ((I k).ρ*(fun x=>u x*Real.cos (freq*P.list.f i x))) 2 (round n):=
    selected_phase_oscillating_source_memLp (P:=P) hR.continuous.measurable (phaseCos_bound freq) i t
  have hIm:MemLp ((I k).ρ*(fun x=>u x*Real.sin (freq*P.list.f i x))) 2 (round n):=
    selected_phase_oscillating_source_memLp (P:=P) hI.continuous.measurable (phaseSin_bound freq) i t
  have heR:=actual_weak_phase_primitive_equation hn (I k).pair (mul_pos hh ht) (r.scale_pos k) hRm LR
    (phaseScaledGraph_eq (P:=P) hR.continuous.measurable (phaseCos_bound freq) (mul_pos hh ht).le i).2
  have heI:=actual_weak_phase_primitive_equation hn (I k).pair (mul_pos hh ht) (r.scale_pos k) hIm LI
    (phaseScaledGraph_eq (P:=P) hI.continuous.measurable (phaseSin_bound freq) (mul_pos hh ht).le i).2
  have hu:Measurable u:=phaseActivation_measurable (P:=P) i t
  have huB (x:Amb n):|u x|≤1:=by
    change |activatedFactor K (P.ctx i t x)|≤1
    unfold activatedFactor
    rw [abs_of_nonneg (risingCutoff_nonneg _ _ _)]
    exact risingCutoff_le_one _ _ _
  have hFm:Measurable (fun x:Amb n=>S.second.F i (t,x)):=(S.second.fields i hi).1.comp (measurable_const.prodMk measurable_id)
  have hm:Measurable m:=((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp hFm).mul (hψ.continuous.measurable.comp (P.list.f_smooth i).continuous.measurable)
  have hmB (x:Amb n):|m x|≤1:=by
    unfold m ActualPhaseSecondMarkerData.displacementMarker
    rw [abs_mul,abs_of_nonneg (risingCutoff_nonneg _ _ _),abs_of_nonneg (hψB _).1]
    exact mul_le_one₀ (risingCutoff_le_one _ _ _) (hψB _).1 (hψB _).2
  have he:=weak_actual_round_oscillatory_heat_pairing hn (I k).pair (mul_pos hh ht) u m (P.list.f i)
    LR LI dR dI freq s hu huB hm hmB (P.list.f_smooth i).continuous.measurable hmR hmI (heR.mono fun x hx=>by simpa only [mul_assoc] using hx)
    (heI.mono fun x hx=>by simpa only [mul_assoc] using hx)
  rw [←he,mul_add]
  congr 1 <;> congr 1 <;> apply integral_congr_ae <;> exact ae_of_all _ fun x=>real_inner_comm _ _
end YauGap.Recovery
