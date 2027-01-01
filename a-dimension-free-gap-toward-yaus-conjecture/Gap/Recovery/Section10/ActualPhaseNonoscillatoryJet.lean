module
public import Gap.Recovery.Section10.ActualRetainedPsiAmplitude
public import Gap.Recovery.ActualPhaseP18Tail
public import Gap.Recovery.VolumeHOneZeroSet

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def nonoscMarker (i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=P.sec10Psi i t x+(P.sec10w i t x)^2

def nonoscGradient (i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  S.ψJets.d i t x+((P.sec10w i t x) • S.wJets.d i t x+(P.sec10w i t x) • S.wJets.d i t x)

theorem nonoscMarker_bounds (hK:0<K) (i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    0≤nonoscMarker (P:=P) i t x∧nonoscMarker (P:=P) i t x≤2*P.sec10Psi i t x:=by
  have hψ:=activationEnlargement_between K (P.ctx i t x)
  have hw:=activationWeight_le_one K (P.ctx i t x)
  change 0≤P.sec10Psi i t x+(P.sec10w i t x)^2∧_≤2*P.sec10Psi i t x
  have hwψ:(P.sec10w i t x)^2≤P.sec10Psi i t x:=by
    by_cases hz:P.sec10w i t x=0
    · rw [hz,zero_pow (by norm_num:2≠0)];exact hψ.1
    · have he: P.sec10Psi i t x=1:=activationEnlargement_one_of_activation_ne_zero hK hz
      rw [he];exact pow_le_one₀ hw.1 hw.2
  refine ⟨add_nonneg hψ.1 (sq_nonneg _),?_⟩
  change P.sec10Psi i t x+(P.sec10w i t x)^2≤2*P.sec10Psi i t x
  linarith only [hwψ]

theorem nonoscMarker_jet (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (nonoscMarker (P:=P) i t) (S.nonoscGradient i t):=by
  have hw:VolumeHOne (P.sec10w i t) (S.wJets.d i t):=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hψ:VolumeHOne (P.sec10Psi i t) (S.ψJets.d i t):=by
    change VolumeHOne (fun x=>activationEnlargement K (P.ctx i t x)) _
    simpa only [phasePsiWindow_eq] using S.ψJets.hJet i hi t ht
  have hb:∀ᵐx∂round (I k).dim,|P.sec10w i t x|≤1:=Eventually.of_forall fun x=>by
    have hh:=activationWeight_le_one K (P.ctx i t x)
    change |activationWeight K (P.ctx i t x)|≤1
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hW:=volumeHOne_mul_bounded hw hw (by norm_num:0≤(1:ℝ)) (by norm_num:0≤(1:ℝ)) hb hb
  exact volumeHOne_congr_ae (volumeHOne_add hψ hW) (Eventually.of_forall fun x=>by simp [nonoscMarker,pow_two]) (EventuallyEq.rfl)

theorem nonoscGradient_point (i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    ‖S.nonoscGradient i t x‖^2≤2*‖S.ψJets.d i t x‖^2+8*‖S.wJets.d i t x‖^2:=by
  let X:=S.ψJets.d i t x
  let Y:=(2*P.sec10w i t x) • S.wJets.d i t x
  have hY:‖Y‖^2≤4*‖S.wJets.d i t x‖^2:=by
    have hw:0≤P.sec10w i t x∧P.sec10w i t x≤1:=activationWeight_le_one K (P.ctx i t x)
    unfold Y
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num) hw.1),mul_pow,mul_pow]
    have h:(P.sec10w i t x)^2≤1:=pow_le_one₀ hw.1 hw.2
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖S.wJets.d i t x‖)]
  have htri:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  have he:S.nonoscGradient i t x=X+Y:=by
    unfold nonoscGradient X Y
    rw [show (2:ℝ)*P.sec10w i t x=P.sec10w i t x+P.sec10w i t x by ring,add_smul]
  rw [he]
  dsimp [X] at htri
  nlinarith only [htri,hY,sq_nonneg (‖X‖-‖Y‖)]

end ActualPhaseP18Data
end YauGap.Recovery
