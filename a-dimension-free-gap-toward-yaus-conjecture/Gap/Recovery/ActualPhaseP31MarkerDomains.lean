module
public import Gap.Recovery.ActualPhaseP31MarkerInputs
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

theorem actual_P31_dynamic_marker_bounds (S:ActualPhaseP18Data P δ C hδ)
    (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T) :
    let a:=c j*(3/16:ℝ)^4
    let M:=1+(1:ℝ)+a⁻¹+1/a
    VolumeHOne (P.phaseWeight i t) (S.wJets.d i t) ∧
    (S.second.W i t=ᵐ[weighted (I k).ρ]P.phaseWeight i t)∧
    (∀ᵐx∂round (I k).dim,|P.phaseWeight i t x|≤1)∧
    (∀ᵐx∂round (I k).dim,(P.phaseWeight i t x)^2≤M*(P.Q i).weight x ∧
      ((P.phaseWeight i t x=0∧S.wJets.d i t x=0)∨1≤M*(P.Q i).weight x))∧
    (∀ᵐx∂weighted (I k).ρ,|S.second.W i t x|≤M∧(S.second.W i t x)^2≤M*(P.Q i).weight x) :=by
  intro a M
  have hJ:VolumeHOne (P.phaseWeight i t) (S.wJets.d i t):=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hW : S.second.W i t=ᵐ[weighted (I k).ρ]P.phaseWeight i t:=
    (S.second.fields i hi).2.2.2.2.2.2.1 t
  have hG:∀ᵐx∂round (I k).dim,|P.phaseWeight i t x|≤1:=ae_of_all _ fun x=>by
    change |activationWeight K (P.ctx i t x)|≤1
    rw [abs_of_nonneg (activationWeight_le_one K _).1]
    exact (activationWeight_le_one K _).2
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  have h:=actual_P31_marker_support_multiplier (round (I k).dim) ha zero_le_one
    (ae_of_all _ ((P.Q i).weight_bounded (r.scale_pos k).le).1) hG (actual_P31_second_input_support S hj hK i hi ht)
  have hM:(∀ᵐx∂round (I k).dim,|P.phaseWeight i t x|≤M ∧
    (P.phaseWeight i t x)^2≤M*(P.Q i).weight x∧
      ((P.phaseWeight i t x=0∧S.wJets.d i t x=0)∨1≤M*(P.Q i).weight x)):=by
    simpa only [M,one_pow] using h.2
  refine ⟨hJ,hW,hG,hM.mono fun x hx=>hx.2,?_⟩
  filter_upwards [hW,(Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le hM] with x hx hy
  rw [hx]
  exact ⟨hy.1,hy.2.1⟩

theorem actual_P31_fixed_marker_bounds {ℓ:ℕ}(hℓ:ℓ∈Finset.Icc 2 J)
    (hZero:∀l≥P.O.N ℓ,P.O.up ℓ l=0∧P.O.un ℓ l=0)
    (i:ℕ)(hi:i∈P.indices) :
    let a:=c ℓ*((coefficientOrderParameters L ℓ).θ)^4
    let B:=baseMaskPointwiseBound ℓ
    let M:=1+B+a⁻¹+B^2/a
    ∀sgn:Bool,
    let G:=if sgn then P.O.signedInput ℓ i else P.O.tailInput ℓ i
    (∀ᵐx∂round (I k).dim,|G.g x|≤B)∧
    (∀ᵐx∂round (I k).dim,(G.g x)^2≤M*(P.Q i).weight x ∧
      ((G.g x=0∧G.dg x=0)∨1≤M*(P.Q i).weight x))∧
    (∀ᵐx∂weighted (I k).ρ,|G.G x|≤M∧(G.G x)^2≤M*(P.Q i).weight x):=by
  intro a B M sgn G
  have ha:0<a:=mul_pos (hc ℓ) (pow_pos (coefficientOrderParameters L ℓ).θ_pos _)
  have hPos:0<ℓ:=by have :=(Finset.mem_Icc.mp hℓ).1;omega
  have hb:0≤B:=by unfold B baseMaskPointwiseBound;positivity
  have hSupp:∀ᵐx∂round (I k).dim,(P.Q i).weight x<a→G.g x=0∧G.dg x=0:=by
    filter_upwards [actual_P31_fixed_input_support P hℓ hZero i hi] with x hx h
    cases sgn
    · exact (hx h).2
    · exact (hx h).1
  have hG:∀ᵐx∂round (I k).dim,|G.g x|≤B:=by
    cases sgn
    · exact P.O.tail_bound hPos hZero i
    · exact P.O.signed_bound hPos hZero i
  have h:=actual_P31_marker_support_multiplier (round (I k).dim) ha hb
    (ae_of_all _ ((P.Q i).weight_bounded (r.scale_pos k).le).1) hG hSupp
  refine ⟨hG,h.2.mono fun x hx=>hx.2,?_⟩
  filter_upwards [G.hG,(Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le h.2] with x hx hy
  rw [hx]
  exact ⟨hy.1,hy.2.1⟩
end YauGap.Recovery
