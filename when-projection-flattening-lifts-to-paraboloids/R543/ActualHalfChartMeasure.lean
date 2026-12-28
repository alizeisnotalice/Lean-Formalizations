module

public import R543.ActualFiniteHalfCover
public import R543.ActualHalfChord
public import R543.ActualParameterCurve

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 9000000

variable {d k:ℕ}{γ:ℝ→EVec d}{a b:ℝ}

def halfPieceArc (P:CurveHalfPiece γ a b k):Set (EVec d):=γ '' Icc P.l P.r

def halfPieceProjected (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d)):Measure ℝ:=
  (σ.restrict (halfPieceArc P)).map (scalarProjection P.chart.θ)

def halfPiecePullback (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d)):Measure ℝ:=
  (halfPieceProjected P σ).map (halfInverse P.chart)

theorem halfPieceArc_compact (P:CurveHalfPiece γ a b k):IsCompact (halfPieceArc P):=
  isCompact_Icc.image_of_continuousOn P.chart.γcont

theorem halfPieceArc_nonempty (P:CurveHalfPiece γ a b k):(halfPieceArc P).Nonempty:=
  (nonempty_Icc.mpr P.chart.hab.le).image _

theorem halfPieceArc_inverseLip (P:CurveHalfPiece γ a b k):
    ∀x∈halfPieceArc P,∀y∈halfPieceArc P,dist x y≤ 2*|scalarProjection P.chart.θ x-scalarProjection P.chart.θ y| :=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact halfArc_inverseLip P.chart hx hy

theorem halfPiece_projected_support (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d)):
    ∀ᵐx∂halfPieceProjected P σ,x∈Icc (halfLeft P.chart) (halfRight P.chart) :=by
  unfold halfPieceProjected
  change ∀ᵐx∂(σ.restrict (halfPieceArc P)).map (scalarProjection P.chart.θ),halfLeft P.chart≤x ∧ x≤halfRight P.chart
  rw [ae_map_iff (scalarProjection_continuous P.chart.θ).measurable.aemeasurable (show MeasurableSet (Icc (halfLeft P.chart) (halfRight P.chart)) from measurableSet_Icc)]
  filter_upwards [ae_restrict_mem (halfPieceArc_compact P).measurableSet] with y hy
  obtain ⟨t,ht,rfl⟩:=hy
  exact halfProjection_mem P.chart t ht

theorem halfPiece_projected_eq (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d)):
    (halfPieceProjected P σ).map (halfGraph P.chart)=σ.restrict (halfPieceArc P) :=by
  unfold halfPieceProjected
  rw [Measure.map_map (halfGraph_continuous P.chart).measurable (scalarProjection_continuous P.chart.θ).measurable]
  conv_rhs => rw [←show (σ.restrict (halfPieceArc P)).map id = σ.restrict (halfPieceArc P) from Measure.map_id]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (halfPieceArc_compact P).measurableSet] with y hy
  obtain ⟨t,ht,rfl⟩:=hy
  change γ (halfInverse P.chart (halfProjection P.chart t))=γ t
  rw [halfInverse_left P.chart t ht]

theorem halfPiece_pullback_support (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d)):
    ∀ᵐx∂halfPiecePullback P σ,x∈Icc P.l P.r :=by
  unfold halfPiecePullback
  change ∀ᵐx∂(halfPieceProjected P σ).map (halfInverse P.chart),P.l≤x ∧ x≤P.r
  rw [ae_map_iff (halfInverse_continuous P.chart).measurable.aemeasurable (show MeasurableSet (Icc P.l P.r) from measurableSet_Icc)]
  exact Filter.Eventually.of_forall (halfInverse_mem P.chart)

theorem halfPiece_projected_mass (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d))[IsProbabilityMeasure σ]:
    halfPieceProjected P σ univ≤ 1 :=by
  unfold halfPieceProjected
  rw [Measure.map_apply (scalarProjection_continuous P.chart.θ).measurable MeasurableSet.univ,preimage_univ]
  exact (Measure.restrict_le_self _).trans_eq (measure_univ)

theorem halfPiece_pullback_mass (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d))[IsProbabilityMeasure σ]:
    halfPiecePullback P σ univ≤ 1 :=by
  unfold halfPiecePullback
  rw [Measure.map_apply (halfInverse_continuous P.chart).measurable MeasurableSet.univ,preimage_univ]
  exact halfPiece_projected_mass P σ

/-- Actual pullback of the arc restriction has the needed absolute ball
power, using the original C¹ Lipschitz parametrization; no reverse doubling
of the restricted or pulled-back measure is assumed. -/
theorem halfPiece_pullback_ball (P:CurveHalfPiece γ a b k)(σ:Measure (EVec d))
    {C L δ:ℝ}(hδ:0≤δ)(hL:1≤ L)
    (hLip:∀x∈Icc a b,∀y∈Icc a b,‖γ x-γ y‖≤ L*|x-y|)
    (hBall:∀x:EVec d,∀r>0,σ (ball x r)≤ ENNReal.ofReal (C*r^δ)):
    ∀x:ℝ,∀r>0,halfPiecePullback P σ (ball x r)≤ ENNReal.ofReal ((C*L^δ)*r^δ) :=by
  intro x r hr
  let A:=halfPieceArc P
  let F:=halfInverse P.chart ∘ scalarProjection P.chart.θ
  have hF:Measurable F:=(halfInverse_continuous P.chart).measurable.comp (scalarProjection_continuous P.chart.θ).measurable
  unfold halfPiecePullback halfPieceProjected
  rw [Measure.map_map (halfInverse_continuous P.chart).measurable (scalarProjection_continuous P.chart.θ).measurable,
    Measure.map_apply hF measurableSet_ball,Measure.restrict_apply (hF measurableSet_ball)]
  have hSub:F⁻¹' ball x r ∩ A⊆ball (γ (clampReal a b x)) (L*r):=by
    rintro y ⟨hy,⟨t,ht,rfl⟩⟩
    have hFt:F (γ t)=t:=halfInverse_left P.chart t ht
    have hNear:|t-x|< r:=by simpa [hFt,Real.dist_eq] using hy
    have hc:=clampReal_mem ((P.sub (left_mem_Icc.mpr P.chart.hab.le)).1.trans (P.chart.hab.le.trans (P.sub (right_mem_Icc.mpr P.chart.hab.le)).2)) x
    have ht':t∈Icc a b:=P.sub ht
    have hd:=clampReal_lipschitz a b t x
    rw [clampReal_eq ht'] at hd
    rw [mem_ball,dist_eq_norm]
    exact (hLip t ht' (clampReal a b x) hc).trans_lt
      (mul_lt_mul_of_pos_left (hd.trans_lt hNear) (zero_lt_one.trans_le hL))
  refine (measure_mono hSub).trans ((hBall _ _ (mul_pos (zero_lt_one.trans_le hL) hr)).trans_eq ?_)
  rw [Real.mul_rpow (zero_le_one.trans hL) hr.le,mul_assoc]

theorem halfPiece_tangent_eq (P:CurveHalfPiece γ a b k)(hγ:finiteTypeCurve γ a b k)(hk:0< k)
    {t:ℝ}(ht:t∈Icc P.l P.r):
    curveJet γ a b 1 t=halfWeight P.chart t•halfTangent P.chart t :=by
  have H:=curveJet_hasDerivWithinAt (j:=0) γ hγ.1 hγ.2.1 hk (P.sub ht)
  rw [curveJet_zero] at H
  have hUnique:=uniqueDiffOn_Icc P.chart.hab t ht
  have he:=((H.mono P.sub).derivWithin hUnique).symm.trans ((P.chart.γderiv t ht).derivWithin hUnique)
  rw [he]
  exact (halfWeight_tangent P.chart ht).symm

theorem halfPiece_weight_bound (P:CurveHalfPiece γ a b k)(hγ:finiteTypeCurve γ a b k)(hk:0< k)
    {C:ℝ}(hC:∀t∈Icc a b,‖curveJet γ a b 1 t‖≤ C){t:ℝ}(ht:t∈Icc P.l P.r):
    halfWeight P.chart t≤ C :=by
  have he:=halfPiece_tangent_eq P hγ hk ht
  have h₀:scalarProjection P.chart.θ (halfTangent P.chart t)=1:=by
    unfold halfTangent scalarProjection
    rw [real_inner_smul_right]
    exact inv_mul_cancel₀ (show scalarProjection P.chart.θ (P.chart.V t)≠0 from (P.chart.cpos.trans_le (P.chart.Vnormal t ht)).ne')
  have hProj:scalarProjection P.chart.θ (curveJet γ a b 1 t)=halfWeight P.chart t:=by
    rw [he]; unfold scalarProjection at *
    rw [real_inner_smul_right,h₀,mul_one]
  have hh:=abs_real_inner_le_norm P.chart.θ (curveJet γ a b 1 t)
  rw [P.chart.θunit,one_mul] at hh
  change |scalarProjection P.chart.θ (curveJet γ a b 1 t)|≤‖curveJet γ a b 1 t‖ at hh
  rw [hProj,abs_of_nonneg (halfWeight_nonneg P.chart ht)] at hh
  exact hh.trans (hC t (P.sub ht))

end
end R543.Actual
