module
public import Gap.Recovery.Section10.ActualPhaseP30ThetaRow
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}
set_option maxHeartbeats 1500000 in
theorem actual_phase_P30_theta_fisher_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E):
    ∃ C₀≥0,∀ᶠ k in atTop,∀ ℓ>0,∀ {δ C:ℝ}(hδ:0<δ)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1),
      let l:=k+Q.offset;let P:=Q.row k
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>
        ∫⁻x,ENNReal.ofReal (weakFisherDensity (I l).A (S.second.enlargedValue i t)
          (S.second.phaseThetaD φ ℓ i t) x)∂weighted (I l).ρ)≤
        ENNReal.ofReal (C₀/ℓ^2):=by
  obtain ⟨C₀,hC₀,h⟩:=selected_phase_P30_majorant_energy I r p
  obtain ⟨A,hA,hDer⟩:=phaseUpperCutoff_derivative_uniform
  let H:=3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hH:0≤H:=by unfold H;positivity
  let C':=27*A^2*2*H*C₀
  refine ⟨C',by unfold C';positivity,?_⟩
  have hShift:Tendsto (fun k:ℕ=>k+Q.offset) atTop atTop:=
    tendsto_atTop_mono (fun k=>Nat.le_add_right k Q.offset) tendsto_id
  filter_upwards [hShift.eventually h] with k hk
  intro ℓ hℓ δ C hδ S φ hφ l P
  let ν:=phaseMajorantGradientLaw I r p l
  have hνBound:ν univ≤ENNReal.ofReal C₀:=by
    unfold ν phaseMajorantGradientLaw
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hk
  let _ : IsFiniteMeasure ν:=⟨hνBound.trans_lt ENNReal.ofReal_lt_top⟩
  have hν:ν≪round (I l).dim:=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  let M i t:=ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
    (∫⁻x,ENNReal.ofReal (S.second.F i (t,x))∂ν)
  let A':=ENNReal.ofReal (27*(A/ℓ)^2)
  have hb:=S.second.sec10Marker_overlap_measure ν hν
  change recoveryBracket P.indices P.list.weight (T l) M≤2*ENNReal.ofReal H*ν univ at hb
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=fun i t=>A'*M i t) ?_).trans ?_
  · intro i hi
    exact Eventually.of_forall fun t=>S.second.phaseThetaD_fisher_row hφ (hDer ℓ hℓ) i hi t
  have hM(i:ℕ)(hi:i∈P.indices):Measurable (M i):=
    measurable_const.mul ((S.second.fields i hi).1.ennreal_ofReal.lintegral_prod_right')
  have hScale:recoveryBracket P.indices P.list.weight (T l) (fun i t=>A'*M i t)=
    A'*recoveryBracket P.indices P.list.weight (T l) M:=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_const_mul _ (hM i hi)]
    ac_rfl
  rw [hScale]
  refine (mul_le_mul' le_rfl (hb.trans (mul_le_mul' le_rfl hνBound))).trans_eq ?_
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
    ←ENNReal.ofReal_mul (mul_nonneg (by norm_num) hH),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg _))]
  congr 1
  unfold C'
  field_simp [hℓ.ne']
  <;> ring
end YauGap.Recovery
