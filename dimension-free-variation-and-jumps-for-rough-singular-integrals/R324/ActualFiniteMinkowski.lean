module

public import R324.ActualPositiveDualLp
public import R17.ActualStrongMax
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import R324.ActualCircularEnergyClass
public import R324.ActualAngularSymbolLinearity
public import R324.ActualAdaptiveGreedy
public import R324.ActualComplexDualLp
public import R324.ActualJumpPerturbation

/-! ## R324.ActualLineChart -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Complex Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def realLineIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv:=(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.symm
  norm_map' r:=by
    rw [EuclideanSpace.norm_eq]
    simp [LinearEquiv.funUnique,EuclideanSpace.equiv]
    rw [Real.sqrt_sq_eq_abs] <;> rfl
lemma realLineIso_zero_coord (t:ℝ):realLineIso t 0=t:=rfl
lemma realLineIso_measurePreserving:MeasurePreserving realLineIso volume volume:=realLineIso.measurePreserving

def complexCircleRotation (z:Circle):ℂ ≃ₗᵢ[ℝ] ℂ:=by
  letI : Fact (Module.finrank ℝ ℂ=2):=⟨Complex.finrank_real_complex⟩
  exact Complex.orientation.rotation ((z:ℂ).arg:Real.Angle)
lemma complexCircleRotation_apply (z:Circle)(w:ℂ):complexCircleRotation z w=(z:ℂ)*w:=by
  unfold complexCircleRotation
  rw [Complex.rotation]
  congr 1
  rw [Real.Angle.toCircle_coe,Circle.exp_arg]
def circleLineChart (z:Circle):ℝ×ℝ ≃ᵐ Plane:=
  (Complex.measurableEquivRealProd.symm.trans (complexCircleRotation z).toMeasurableEquiv).trans
    Complex.orthonormalBasisOneI.repr.toMeasurableEquiv
lemma circleLineChart_preserving (z:Circle):MeasurePreserving (circleLineChart z) (volume.prod volume) volume:=by
  exact (Complex.orthonormalBasisOneI.repr.measurePreserving.comp
    ((complexCircleRotation z).measurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm _)))
lemma circleLineChart_eq (z:Circle)(u v:ℝ):
    circleLineChart z (u,v)=Complex.orthonormalBasisOneI.repr ((z:ℂ)*((u:ℂ)+(v:ℂ)*Complex.I)):=by
  change Complex.orthonormalBasisOneI.repr (complexCircleRotation z (Complex.measurableEquivRealProd.symm (u,v)))=_
  rw [complexCircleRotation_apply]
  have he:Complex.measurableEquivRealProd.symm (u,v)=(u:ℂ)+(v:ℂ)*Complex.I:=by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [he]
lemma euclideanCircle_repr (z:Circle):euclideanCircle z=Complex.orthonormalBasisOneI.repr z:=by
  change (WithLp.equiv 2 (Fin 2→ℝ)).symm ![(z:ℂ).re,(z:ℂ).im] = Complex.orthonormalBasisOneI.repr (z:ℂ)
  apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
  rw [Equiv.apply_symm_apply]
  exact (Complex.orthonormalBasisOneI_repr_apply (z:ℂ)).symm
lemma circleLineChart_add (z:Circle)(u v t:ℝ):
    circleLineChart z (u+t,v)=circleLineChart z (u,v)+t•euclideanCircle z:=by
  rw [circleLineChart_eq,circleLineChart_eq,euclideanCircle_repr,←map_smul,←map_add]
  congr 1
  push_cast
  rw [Complex.real_smul]
  ring
lemma circleLineChart_sub (z:Circle)(u v t:ℝ):
    circleLineChart z (u-t,v)=circleLineChart z (u,v)-t•euclideanCircle z:=by
  rw [sub_eq_add_neg,circleLineChart_add,neg_smul,sub_eq_add_neg]

lemma realLineIso_ball (x:ℝ){r:ℝ}(hr:0<r):
    realLineIso ⁻¹' Metric.ball (realLineIso x) r=Ioo (x-r) (x+r):=by
  ext y
  change dist (realLineIso y) (realLineIso x)<r ↔ _
  rw [realLineIso.isometry.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
lemma realLineIso_ball_volume (x:ℝ){r:ℝ}(hr:0<r):
    volume (Metric.ball (realLineIso x) r)=ENNReal.ofReal (2*r):=by
  rw [←realLineIso_measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    realLineIso_ball x hr,Real.volume_Ioo]
  congr 1
  ring
end
end R324

end

/-! ## R324.ActualRealCenteredStrong -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def realCenteredMax (h:ℝ→ℝ)(u:ℝ):ℝ≥0∞:=
  R136.posMax 0 (fun z=>ENNReal.ofReal (h (realLineIso.symm z))) (realLineIso u)
def realCenteredStrongC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*3)*p*2^(p-1)/(p-1))
lemma realCenteredMax_measurable {h:ℝ→ℝ}(hm:Measurable h):Measurable (realCenteredMax h):=
  (R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (h (realLineIso.symm z)))).comp realLineIso.continuous.measurable
lemma realCenteredMax_bound {h:ℝ→ℝ}{M:ℝ}(hM:∀u,h u≤ M)(u:ℝ):realCenteredMax h u≤ ENNReal.ofReal M:=by
  unfold realCenteredMax R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hY
  · refine le_trans ?_ (R17.posBallAvg_const (d:=1) (ENNReal.ofReal M) y hY.1).le
    unfold R136.posBallAvg
    exact ENNReal.div_le_div_right (lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (hM _))) _
  · exact bot_le

theorem realCenteredMax_strong {h:ℝ→ℝ}(hm:Measurable h)(hi:Integrable h volume)(hn:∀u,0≤ h u)
    {M p:ℝ}(hb:∀x,h x≤ M)(hp:1<p):
    (∫⁻u,(realCenteredMax h u)^p)≤ realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((h u)^p)):=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ:=fun z=>h (realLineIso.symm z)
  have hmg:Measurable g:=hm.comp realLineIso.symm.continuous.measurable
  have hig:Integrable g volume:=(realLineIso.symm.measurePreserving.integrable_comp hm.aestronglyMeasurable).2 hi
  have hnG:∀z,0≤ g z:=fun z=>hn _
  have H:=R17.actual_maximal_strong_rpow (d:=1) hmg hig hnG (α:=0) (by norm_num) hp
  have he:∀u,ENNReal.ofReal ((R17.maxReal 0 g (realLineIso u))^p)=(realCenteredMax h u)^p:=by
    intro u
    unfold R17.maxReal
    change ENNReal.ofReal ((realCenteredMax h u).toReal^p)=_
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (realCenteredMax_bound hb u))]
  have hgM:Measurable (fun z=>ENNReal.ofReal ((R17.maxReal 0 g z)^p)):=
    (((R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (g z))).ennreal_toReal).pow_const p).ennreal_ofReal
  rw [←realLineIso_measurePreserving.lintegral_comp hgM] at H
  simp_rw [he] at H
  rw [←realLineIso_measurePreserving.lintegral_comp (hmg.pow_const p).ennreal_ofReal] at H
  simpa [g,realCenteredStrongC] using H

end
end R324

end

/-! ## R324.ActualLineStrongMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

lemma realCenteredAvg_compare {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){r:ℝ}(hr:0<r):
    (∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y))/ENNReal.ofReal (2*r)≤ realCenteredMax h u:=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ≥0∞:=fun z=>ENNReal.ofReal (h (realLineIso.symm z))
  have hI:∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y) =
      ∫⁻z in Metric.ball (realLineIso u) r,g z:=by
    have h:=realLineIso_measurePreserving.restrict_preimage_emb realLineIso.toMeasurableEquiv.measurableEmbedding
      (Metric.ball (realLineIso u) r)
    rw [realLineIso_ball u hr] at h
    simpa [g] using (h.lintegral_comp (hm.comp realLineIso.symm.continuous.measurable).ennreal_ofReal)
  rw [hI,←realLineIso_ball_volume u hr]
  exact R136.posAvg_le_max (d:=1) hr (by simp)

lemma annularLineAvg_bound {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){R:ℝ}(hR:0<R):
    (∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤6*realCenteredMax h u:=by
  let I:=Ioo (u-3*R) (u+3*R)
  let G:ℝ→ℝ≥0∞:=I.indicator (fun y=>ENNReal.ofReal (h y))
  have hmG:Measurable G:=hm.ennreal_ofReal.indicator measurableSet_Ioo
  have hPt:(∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤∫⁻t,G (u+R*t):=by
    rw [←lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro t
    by_cases ht:t∈Ioc (1:ℝ) 2
    · have ht':u+R*t∈I:=⟨by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
      simp only [indicator_of_mem ht,G,indicator_of_mem ht']
      exact le_rfl
    · rw [indicator_of_notMem ht];exact bot_le
  have hMap:Measure.map (fun t:ℝ=>u+R*t) volume=ENNReal.ofReal R⁻¹•volume:=by
    have he:(fun t:ℝ=>u+R*t)=(fun y:ℝ=>y+u)∘(fun t:ℝ=>R*t):=by funext t;simp [add_comm]
    rw [he,←Measure.map_map (measurable_add_const u) (measurable_const_mul R),Real.map_volume_mul_left hR.ne',
      abs_of_pos (inv_pos.mpr hR),Measure.map_smul _ (measurable_add_const u).aemeasurable,(measurePreserving_add_right volume u).map_eq]
  refine hPt.trans ?_
  rw [←lintegral_map hmG (show Measurable (fun t:ℝ=>u+R*t) from measurable_const.add (measurable_const.mul measurable_id)),hMap,lintegral_smul_measure]
  unfold G
  rw [lintegral_indicator measurableSet_Ioo]
  have hAvg:=realCenteredAvg_compare hm u (r:=3*R) (by positivity)
  refine le_trans ?_ (mul_le_mul_right hAvg 6)
  rw [div_eq_mul_inv]
  change ENNReal.ofReal R⁻¹ * _ ≤ _
  have he:ENNReal.ofReal R⁻¹=6*(ENNReal.ofReal (2*(3*R)))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0<2*(3*R)),←ENNReal.ofReal_ofNat (n:=6),
      ←ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ))]
    congr 1
    field_simp [hR.ne']
    <;> ring
  rw [he]
  exact le_of_eq (by ac_rfl)

end
end R324

end

/-! ## R324.ActualDirectionalMaxLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]

def directionalPositiveAvg (R:ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (x+(R*t)•euclideanCircle z))
def directionalPositiveMax (r:I→ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun i=>directionalPositiveAvg (r i) h z x)
lemma directionalPositiveAvg_measurable (R:ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveAvg R h zx.1 zx.2):=by
  let f:(Circle×Plane)×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (h (p.1.2+annulusShift R (p.1.1,p.2)))
  have hf:Measurable f:=(hm.comp ((measurable_snd.comp measurable_fst).add
    ((annulusShift_measurable R).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).ennreal_ofReal
  exact hf.lintegral_prod_right'
lemma directionalPositiveMax_measurable (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2):=by
  unfold directionalPositiveMax
  have hS:∀S:Finset I,Measurable (fun zx:Circle×Plane=>S.sup (fun i=>directionalPositiveAvg (r i) h zx.1 zx.2)):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Circle×Plane=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>simp_rw [Finset.sup_insert];exact (directionalPositiveAvg_measurable _ hm).max ih
  exact hS Finset.univ

lemma directionalMax_chart_bound (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)
    (z:Circle)(u v:ℝ):
    directionalPositiveMax r h z (circleLineChart z (u,v))≤6*realCenteredMax (fun y=>h (circleLineChart z (y,v))) u:=by
  unfold directionalPositiveMax
  apply Finset.sup_le
  intro i hi
  unfold directionalPositiveAvg
  simp_rw [←circleLineChart_add]
  exact annularLineAvg_bound (hm.comp ((circleLineChart z).measurable.comp (measurable_id.prodMk measurable_const))) u (hr i)

theorem actual_directional_max_Lp (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤ h x){M p:ℝ}(hB:∀x,h x≤ M)(hp:1<p)(z:Circle):
    (∫⁻x,(directionalPositiveMax r h z x)^p)≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let A:=circleLineChart z
  let H:ℝ×ℝ→ℝ:=fun uv=>h (A uv)
  let D:ℝ×ℝ→ℝ≥0∞:=fun uv=>(directionalPositiveMax r h z (A uv))^p
  have hA:=circleLineChart_preserving z
  have hH:Measurable H:=hm.comp A.measurable
  have hD:Measurable D:=(((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk A.measurable))).pow_const p
  have hHI:Integrable H (volume.prod volume):=(hA.integrable_comp hm.aestronglyMeasurable).2 hi
  obtain ⟨hF,_⟩:=(integrable_prod_iff' hHI.aestronglyMeasurable).mp hHI
  have hPt:∀ᵐv:ℝ ∂volume,(∫⁻u,D (u,v))≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=by
    filter_upwards [hF] with v hv
    have hM:Measurable (fun u=>H (u,v)):=hH.comp (measurable_id.prodMk measurable_const)
    have hh:=realCenteredMax_strong hM hv (fun u=>hn _) (fun u=>hB _) hp
    have hPoint:∀u,D (u,v)≤(6:ℝ≥0∞)^p*(realCenteredMax (fun y=>H (y,v)) u)^p:=by
      intro u
      exact (ENNReal.rpow_le_rpow (directionalMax_chart_bound r hr hm z u v) (by linarith:0≤ p)).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_const_mul _ ((realCenteredMax_measurable hM).pow_const p)]
    exact (mul_le_mul_right hh _).trans_eq (by ring)
  have hm1:Measurable (fun x:Plane=>(directionalPositiveMax r h z x)^p):=
    ((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk measurable_id)).pow_const p
  have hm2:Measurable (fun x:Plane=>ENNReal.ofReal ((h x)^p)):=(hm.pow_const p).ennreal_ofReal
  rw [←hA.lintegral_comp hm1,←hA.lintegral_comp hm2]
  change (∫⁻uv,D uv ∂volume.prod volume)≤_* (∫⁻uv,ENNReal.ofReal ((H uv)^p) ∂volume.prod volume)
  rw [lintegral_prod_symm _ hD.aemeasurable,lintegral_prod_symm _ ((hH.pow_const p).ennreal_ofReal).aemeasurable]
  have hMe:Measurable (fun v:ℝ=>∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=((hH.pow_const p).ennreal_ofReal).lintegral_prod_left'
  rw [←lintegral_const_mul _ hMe]
  exact lintegral_mono_ae hPt
end
end R324

end

/-! ## R324.ActualAngularDirectionalMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]
def angularAbsMeasure (K:Circle→ℂ):Measure Circle:=circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖)
def angularMass (K:Circle→ℂ):ℝ≥0∞:=∫⁻z,ENNReal.ofReal ‖K z‖ ∂circleProb
lemma angularMass_ne_top {K:Circle→ℂ}(hK:Integrable K circleProb):angularMass K≠⊤:=by
  unfold angularMass
  exact ((hasFiniteIntegral_iff_norm K).mp hK.hasFiniteIntegral).ne
lemma angularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K):angularAbsMeasure K univ=angularMass K:=by
  unfold angularAbsMeasure angularMass
  calc
    _=∫⁻_z:Circle,(1:ℝ≥0∞) ∂circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖):=by simp
    _=_:=by rw [lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal measurable_const];simp
lemma angularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):IsFiniteMeasure (angularAbsMeasure K):=by
  constructor
  rw [angularAbsMeasure_mass hmK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
def angularDirectionalMax (K:Circle→ℂ)(r:I→ℝ)(h:Plane→ℝ)(x:Plane):ℝ≥0∞:=
  ∫⁻z,directionalPositiveMax r h z x ∂angularAbsMeasure K
lemma angularDirectionalMax_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):Measurable (angularDirectionalMax K r h):=by
  letI:=angularAbsMeasure_finite hmK hK
  exact (directionalPositiveMax_measurable r hm).lintegral_prod_left'
theorem actual_angular_directional_max_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤ h x){M p:ℝ}(hB:∀x,h x≤ M)(hp:1<p):
    (∫⁻x,(angularDirectionalMax K r h x)^p)≤
      (angularMass K)^p*(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let ν:=angularAbsMeasure K
  letI:IsFiniteMeasure ν:=angularAbsMeasure_finite hmK hK
  let D:=fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2
  have hmD:Measurable D:=directionalPositiveMax_measurable r hm
  have hPt:∀x,(angularDirectionalMax K r h x)^p≤(angularMass K)^(p-1)*
      (∫⁻z,(D (z,x))^p ∂ν):=by
    intro x
    exact (lintegral_power_le_mass ν (fun z=>D (z,x)) (hmD.comp (measurable_id.prodMk measurable_const)) hp).trans_eq
      (by rw [show ν univ=angularMass K from angularAbsMeasure_mass hmK])
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((hmD.pow_const p).lintegral_prod_left'),
    ←lintegral_prod_symm _ (hmD.pow_const p).aemeasurable,lintegral_prod _ (hmD.pow_const p).aemeasurable]
  have hBd:∀z:Circle,(∫⁻x,(D (z,x))^p)≤(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=
    fun z=>actual_directional_max_Lp r hr hm hi hn hB hp z
  refine (mul_le_mul_right (lintegral_mono hBd) _).trans_eq ?_
  rw [lintegral_const,show ν univ=angularMass K from angularAbsMeasure_mass hmK]
  -- use a single power rewrite rather than changing every occurrence of W
  have he:(angularMass K)^(p-1)*angularMass K=(angularMass K)^p:=by
    calc
      _=(angularMass K)^(p-1)*(angularMass K)^(1:ℝ):=by rw [ENNReal.rpow_one]
      _=(angularMass K)^(p-1+1):=(ENNReal.rpow_add_of_nonneg (x:=angularMass K) (p-1) 1 (by linarith) (by norm_num)).symm
      _=_:=by congr 1;ring
  calc
    _=((angularMass K)^(p-1)*angularMass K)*((6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p))):=by ring
    _=_:=by rw [he];ring
end
end R324

end

/-! ## R324.ActualPositiveAnnulusTransport -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

local instance : SigmaFinite annulusParamMeasure := by unfold annulusParamMeasure;infer_instance

def radialUnitMeasure:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
lemma radialUnitMeasure_mass:radialUnitMeasure univ=1:=by
  unfold radialUnitMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num
instance radialUnitMeasure_probability:IsProbabilityMeasure radialUnitMeasure:=⟨radialUnitMeasure_mass⟩

def annularAbsMeasure (K:Circle→ℂ):Measure (Circle×ℝ):=(angularAbsMeasure K).prod radialUnitMeasure
lemma annularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularAbsMeasure K univ=angularMass K:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure
  rw [←Set.univ_prod_univ,Measure.prod_prod,angularAbsMeasure_mass hmK,radialUnitMeasure_mass,mul_one]
lemma annularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    IsFiniteMeasure (annularAbsMeasure K):=by
  constructor
  rw [annularAbsMeasure_mass hmK hK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
lemma annularAbsMeasure_lintegral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {F:Circle×ℝ→ℝ≥0∞}(hF:Measurable F):
    (∫⁻p,F p ∂annularAbsMeasure K)=∫⁻p,ENNReal.ofReal ‖K p.1‖*F p ∂annulusParamMeasure:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure annulusParamMeasure
  have hWF:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal ‖K p.1‖*F p):=((hmK.norm.ennreal_ofReal).comp measurable_fst).mul hF
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hWF.aemeasurable]
  change (∫⁻z,∫⁻t,F (z,t) ∂radialUnitMeasure ∂angularAbsMeasure K)=_
  rw [angularAbsMeasure,lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hF.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hMe:Measurable (fun t:ℝ=>F (z,t)):=hF.comp (measurable_const.prodMk measurable_id)
  change ENNReal.ofReal ‖K z‖*(∫⁻t,F (z,t) ∂radialUnitMeasure)=∫⁻t,ENNReal.ofReal ‖K z‖*F (z,t) ∂radialUnitMeasure
  exact (lintegral_const_mul _ hMe).symm

def positiveAnnulus (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x-annulusShift R p) ∂annularAbsMeasure K

lemma positiveAnnulus_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulus K R F):=by
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  exact (hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)) :
    Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2))).lintegral_prod_right'

lemma actual_positiveAnnulus_pair {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*ENNReal.ofReal (h x))=
      ∫⁻x,F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*ENNReal.ofReal (h p.1)
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*ENNReal.ofReal (h (p.1+annulusShift R p.2))
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.ennreal_ofReal.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.ennreal_ofReal.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*ENNReal.ofReal (h x)=∫⁻p,F (x-annulusShift R p)*ENNReal.ofReal (h x) ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>ENNReal.ofReal (h (x+annulusShift R p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)=F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)
      exact lintegral_const_mul _ hMe

lemma positiveAnnulus_adjoint_le_max {I:Type*}[Fintype I]{K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(i:I){h:Plane→ℝ}(hm:Measurable h)(x:Plane):
    (∫⁻p,ENNReal.ofReal (h (x+annulusShift (r i) p)) ∂annularAbsMeasure K)≤ angularDirectionalMax K r h x:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure angularDirectionalMax
  have hMe:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal (h (x+annulusShift (r i) p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable (r i)))
  rw [lintegral_prod _ hMe.aemeasurable]
  exact lintegral_mono fun z=>Finset.le_sup (f:=fun j=>directionalPositiveAvg (r j) h z x) (Finset.mem_univ i)

def actualAnnulusAt (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ):Plane→ℂ:=
  shiftConvolution annulusParamMeasure (annulusWeight K) (annulusShift R) f
lemma actualAnnulusAt_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f):Measurable (actualAnnulusAt K R f):=by
  unfold actualAnnulusAt shiftConvolution
  let F:Plane×(Circle×ℝ)→ℂ:=fun p=>annulusWeight K p.2*f (p.1-annulusShift R p.2)
  have hF:Measurable F:=((annulusWeight_measurable hmK).comp measurable_snd).mul
    (hmf.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

lemma actualAnnulusAt_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal (‖actualAnnulusAt K R f x‖^2)≤ angularMass K*
      positiveAnnulus K R (fun y=>ENNReal.ofReal (‖f y‖^2)) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_left
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  have h2:=ENNReal.rpow_le_rpow hN (show 0≤(2:ℝ) by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two] at h2
  have h3:=lintegral_power_le_mass ν F hmF (p:=2) (by norm_num)
  refine (h2.trans h3).trans_eq ?_
  rw [show ν univ=angularMass K from annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one]
  simp_rw [F,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two]
  rfl
end
end R324

end

/-! ## R324.ActualAnnulusVectorAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorSq (f:I→Plane→ℂ)(x:Plane):ℝ≥0∞:=∑i,ENNReal.ofReal (‖f i x‖^2)
lemma vectorSq_measurable {f:I→Plane→ℂ}(hf:∀i,Measurable (f i)):Measurable (vectorSq f):=
  Finset.measurable_sum _ (fun i _=>((hf i).norm.pow_const 2).ennreal_ofReal)
lemma actual_vector_positive_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>actualAnnulusAt K (r i) (f i)
  let G:=fun i x=>ENNReal.ofReal (‖f i x‖^2)
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>((hf i).norm.pow_const 2).ennreal_ofReal
  have hmt:∀i,Measurable (t i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,ENNReal.ofReal (‖t i x‖^2)*H x)≤ W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,ENNReal.ofReal (‖t i x‖^2)*H x≤ W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_left (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (f:=fun x=>positiveAnnulus K (r i) (G i) x*H x) ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_right (lintegral_mono fun x=>mul_le_mul_right (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorSq t x*H x)≤ W*(∫⁻x,vectorSq f x*A x)
  unfold vectorSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (f:=fun i x=>ENNReal.ofReal (‖t i x‖^2)*H x) _ (fun i _=>(((hmt i).norm.pow_const 2).ennreal_ofReal.mul hmH)),
    lintegral_finsetSum (f:=fun i x=>G i x*A x) _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

def vectorAnnularHighC (K:Circle→ℂ)(r:ℝ):ℝ≥0∞:=
  (angularMass K)^2*6*(realCenteredStrongC (r/(r-1)))^(1/(r/(r-1)))

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M q:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hM0:0≤ M)(hq:1<q):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>actualAnnulusAt K (r i) (f i)
  let F:=vectorSq T
  let G:=vectorSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorSq_measurable hmt
  have hmG:Measurable G:=vectorSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*ENNReal.ofReal (M^2)
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) ENNReal.ofReal_ne_top
  have hFb:∀x,F x≤ B:=by
    intro x
    have hi:∀i,ENNReal.ofReal (‖T i x‖^2)≤ W^2*ENNReal.ofReal (M^2):=by
      intro i
      refine (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x).trans ?_
      unfold positiveAnnulus
      have hPt:∀p:Circle×ℝ,ENNReal.ofReal (‖f i (x-annulusShift (r i) p)‖^2)≤ ENNReal.ofReal (M^2):=
        fun p=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM i _) _)
      refine (mul_le_mul_right (lintegral_mono hPt) W).trans_eq ?_
      rw [lintegral_const,annularAbsMeasure_mass hmK hK]
      ring
    unfold F vectorSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_payment hmK hK r f hf hm
    refine hPay.trans ?_
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_angular_directional_max_Lp hmK hK r hr hm hi hn hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(W^s*6^s*realCenteredStrongC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (mul_le_mul_right (hh.trans (mul_le_mul_right hA' _)) W).trans_eq ?_
    have hs0:0<s:=by linarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/s),←ENNReal.rpow_mul,
      show s*(1/s)=1 by field_simp,ENNReal.rpow_one]
    unfold D C vectorAnnularHighC W
    ring
  have hP:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hP.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:q≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualPositiveAnnulusPairGeneral -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
lemma actual_positiveAnnulus_pair_ennreal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ≥0∞}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*h x)=
      ∫⁻x,F x*(∫⁻p,h (x+annulusShift R p) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*h p.1
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*h (p.1+annulusShift R p.2)
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*h x=∫⁻p,F (x-annulusShift R p)*h x ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>h (x+annulusShift R p)):=hm.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*h (x+annulusShift R p) ∂ν)=F x*(∫⁻p,h (x+annulusShift R p) ∂ν)
      exact lintegral_const_mul _ hMe


lemma positiveAnnulus_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀x,F x≤ B)(x:Plane):
    positiveAnnulus K R F x≤ angularMass K*B:=by
  unfold positiveAnnulus
  refine (lintegral_mono (fun p=>hB _)).trans_eq ?_
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]
lemma positiveAnnulus_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    (positiveAnnulus K R F x)^2≤ angularMass K*positiveAnnulus K R (fun y=>F y^2) x:=by
  unfold positiveAnnulus
  have hm:Measurable (fun p:Circle×ℝ=>F (x-annulusShift R p)):=hmF.comp (measurable_const.sub (annulusShift_measurable R))
  have h:=lintegral_power_le_mass (annularAbsMeasure K) _ hm (p:=2) (by norm_num)
  rw [annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one] at h
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
end
end R324

end

/-! ## R324.ActualPositiveAnnulusVectorAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorPosSq (f:I→Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=∑i,(f i x)^2
lemma vectorPosSq_measurable {f:I→Plane→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (vectorPosSq f):=
  Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ))
lemma actual_vector_positive_full_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorPosSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>positiveAnnulus K (r i) (f i)
  let G:=fun i x=>(f i x)^2
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>(hf i).pow_const (2:ℕ)
  have hmt:∀i,Measurable (t i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,(t i x)^2*H x)≤ W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,(t i x)^2*H x≤ W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_left (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (f:=fun x=>positiveAnnulus K (r i) (G i) x*H x) ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_right (lintegral_mono fun x=>mul_le_mul_right (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorPosSq t x*H x)≤ W*(∫⁻x,vectorPosSq f x*A x)
  unfold vectorPosSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (f:=fun i x=>t i x^2*H x) _ (fun i _=>(((hmt i).pow_const (2:ℕ)).mul hmH)),
    lintegral_finsetSum (f:=fun i x=>G i x*A x) _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_positive_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let F:=vectorPosSq T
  let G:=vectorPosSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorPosSq_measurable hmt
  have hmG:Measurable G:=vectorPosSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*M^2
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) (ENNReal.pow_ne_top hM0)
  have hFb:∀x,F x≤ B:=by
    intro x
    have hi:∀i,(T i x)^2≤ W^2*M^2:=by
      intro i
      refine (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x).trans ?_
      exact (mul_le_mul_right (positiveAnnulus_bound hmK hK (r i) (fun y=>pow_le_pow_left' (hM i y) 2) x) W).trans_eq (by ring)
    unfold F vectorPosSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_full_payment hmK hK r f hf hm
    refine hPay.trans ?_
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_angular_directional_max_Lp hmK hK r hr hm hi hn hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(W^s*6^s*realCenteredStrongC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (mul_le_mul_right (hh.trans (mul_le_mul_right hA' _)) W).trans_eq ?_
    have hs0:0<s:=by linarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/s),←ENNReal.rpow_mul,
      show s*(1/s)=1 by field_simp,ENNReal.rpow_one]
    unfold D C vectorAnnularHighC W
    ring
  have hP:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hP.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:q≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualPositiveVectorDual -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_le_bound {f:I→Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀i x,f i x≤ B)(x:Plane):
    vectorPosSq f x≤(Fintype.card I:ℝ≥0∞)*B^2:=by
  unfold vectorPosSq
  exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left' (hB i x) 2)).trans_eq (by simp [nsmul_eq_mul])
lemma vectorPosSq_coord_bound (f:I→Plane→ℝ≥0∞)(x:Plane)(i:I):
    f i x≤(vectorPosSq f x)^(1/2:ℝ):=by
  have h:(f i x)^2≤ vectorPosSq f x:=Finset.single_le_sum (f:=fun j=>(f j x)^2) (fun _ _=>bot_le) (Finset.mem_univ i)
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh
lemma vectorPosSq_zero {f:I→Plane→ℝ≥0∞}{x:Plane}(h:vectorPosSq f x=0)(i:I):f i x=0:=by
  have hh:=vectorPosSq_coord_bound f x i
  rw [h,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] at hh
  exact le_antisymm hh bot_le
lemma ennreal_rpow_add_nonzero {a:ℝ≥0∞}(ha:a≠0)(ht:a≠⊤)(u v:ℝ):
    a^u*a^v=a^(u+v):=(ENNReal.rpow_add _ _ ha ht).symm

/-- Positive finite vector ℓ² duality on the actual Euclidean space,
using explicit bounded measurable norming tests on exhausting balls. -/
theorem actual_positive_vector_dual {f:I→Plane→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤ B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(vectorPosSq f x)^(p/2))≤ D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=vectorPosSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤ E:=vectorPosSq_le_bound hB
  have hmS:Measurable S:=vectorPosSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:Plane) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤ D^p:=by
    intro n
    let g:I→Plane→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤ E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_left (vectorPosSq_coord_bound f x i) _).trans ?_
        rw [ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(vectorPosSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [vectorPosSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold vectorPosSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,vectorPosSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩
    change (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤ D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let V:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (V n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone V:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [V,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [V,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,V n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:Plane))
      have hx:x∈U n:=by change dist x (0:Plane)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=V n x by unfold V;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>V k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [V,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold V
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
end
end R324

end

/-! ## R324.ActualPositiveAnnulusVectorAllP -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_cauchy (f g:I→Plane→ℝ≥0∞)(x:Plane):
    (∑i,f i x*g i x)≤(vectorPosSq f x)^(1/2:ℝ)*(vectorPosSq g x)^(1/2:ℝ):=by
  letI:MeasurableSpace I:=⊤
  letI:MeasurableSingletonClass I:=⟨fun _=>by trivial⟩
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure I) Real.HolderConjugate.two_two
    (f:=fun i=>f i x) (g:=fun i=>g i x) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply,lintegral_count,tsum_fintype] at h
  simpa only [vectorPosSq,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h

def positiveAnnulusAdjoint (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x+annulusShift R p) ∂annularAbsMeasure K
lemma positiveAnnulusAdjoint_reflect (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):
    positiveAnnulusAdjoint K R F x=positiveAnnulus K R (fun y=>F (-y)) (-x):=by
  unfold positiveAnnulusAdjoint positiveAnnulus
  simp_rw [neg_sub,sub_neg_eq_add,add_comm]
lemma positiveAnnulusAdjoint_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulusAdjoint K R F):=by
  rw [show positiveAnnulusAdjoint K R F=(fun x=>positiveAnnulus K R (fun y=>F (-y)) (-x)) from funext (positiveAnnulusAdjoint_reflect K R F)]
  exact (positiveAnnulus_measurable hmK hK R (hF.comp continuous_neg.measurable)).comp continuous_neg.measurable

theorem actual_positive_annular_adjoint_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let g:=fun i (x:Plane)=>f i (-x)
  let T:=fun i=>positiveAnnulus K (r i) (g i)
  have hg:∀i,Measurable (g i):=fun i=>(hf i).comp continuous_neg.measurable
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hg i)
  have hh:=actual_positive_annular_vector_above_two hmK hK r hr g hg (fun i x=>hM i (-x)) hM0 hq
  have hneg:MeasurePreserving (fun x:Plane=>-x) volume volume:=Measure.measurePreserving_neg _
  have he:∀x,vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x=vectorPosSq T (-x):=by
    intro x;unfold vectorPosSq T g;simp_rw [positiveAnnulusAdjoint_reflect]
  rw [show (∫⁻x,(vectorPosSq g x)^q)=(∫⁻x,(vectorPosSq f x)^q) from
    hneg.lintegral_comp ((vectorPosSq_measurable hf).pow_const q)] at hh
  simp_rw [he]
  rw [hneg.lintegral_comp ((vectorPosSq_measurable ht).pow_const q)]
  exact hh

theorem actual_positive_annular_vector_below_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hp:1<p)(hp2:p<2):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      (vectorAnnularHighC K (p/(p-1)/2))^(p/2)*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let s:=p/(p-1)
  let C:=vectorAnnularHighC K (s/2)
  let D:=C^(1/2:ℝ)*(∫⁻x,(vectorPosSq f x)^(p/2))^(1/p)
  have hs:1<s/2:=by
    unfold s
    rw [div_div]
    apply (lt_div_iff₀ (mul_pos (by linarith:0<p-1) (by norm_num:0<(2:ℝ)))).2
    linarith
  have hs0:0<s:=by linarith
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hTb:∀i x,T i x≤ angularMass K*M:=fun i x=>positiveAnnulus_bound hmK hK _ (hM i) x
  have hTbt:angularMass K*M≠⊤:=ENNReal.mul_ne_top (angularMass_ne_top hK) hM0
  have hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∫⁻x,∑i,T i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s):=by
    intro g hg hgB
    obtain ⟨A,hAt,hB⟩:=hgB
    let B:=fun i=>positiveAnnulusAdjoint K (r i) (g i)
    have hmB:∀i,Measurable (B i):=fun i=>positiveAnnulusAdjoint_measurable hmK hK _ (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*B i x:=by
      rw [lintegral_finsetSum (f:=fun i x=>T i x*g i x) _ (fun i _=>(ht i).mul (hg i)),lintegral_finsetSum (f:=fun i x=>f i x*B i x) _ (fun i _=>(hf i).mul (hmB i))]
      apply Finset.sum_congr rfl
      intro i hi
      exact actual_positiveAnnulus_pair_ennreal hmK hK _ (hf i) (hg i)
    rw [hSwap]
    refine (lintegral_mono (vectorPosSq_cauchy f B)).trans ?_
    let F:=fun x=>(vectorPosSq f x)^(1/2:ℝ)
    let G:=fun x=>(vectorPosSq B x)^(1/2:ℝ)
    have hmF:Measurable F:=(vectorPosSq_measurable hf).pow_const _
    have hmG:Measurable G:=(vectorPosSq_measurable hmB).pow_const _
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmF.aemeasurable hmG.aemeasurable
    change (∫⁻x,F x*G x)≤(∫⁻x,(F x)^p)^(1/p)*(∫⁻x,(G x)^s)^(1/s) at hh
    unfold F G at hh
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,show (1/2:ℝ)*s=s/2 by ring] at hh
    have hA:=actual_positive_annular_adjoint_above_two hmK hK r hr g hg hB hAt hs
    have hA':(∫⁻x,(vectorPosSq B x)^(s/2))^(1/s)≤(C^(s/2)*(∫⁻x,(vectorPosSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (hh.trans (mul_le_mul_right hA' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show (s/2)*(1/s)=1/2 by field_simp <;> ring]
    unfold D
    ring
  have h:=actual_positive_vector_dual ht hTbt hTb hp D hTest
  refine h.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1/2:ℝ)*p=p/2 by ring,one_div_mul_cancel (by linarith:p≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualAnnularVectorAllP -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {I:Type*}[Fintype I]
lemma actualAnnulusAt_norm_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤ positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_left
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  exact hN
lemma actual_positiveAnnulus_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):
    (∫⁻x,positiveAnnulus K R F x)=angularMass K*(∫⁻x,F x):=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  have hm:Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2)):=
    hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))
  unfold positiveAnnulus
  rw [←lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable]
  have he:∀p:Circle×ℝ,(∫⁻x:Plane,F (x-annulusShift R p))=∫⁻x,F x:=
    fun p=>lintegral_sub_right_eq_self (μ:=volume) F _
  simp_rw [he]
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]

theorem actual_positive_annular_vector_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)≤(angularMass K)^2*(∫⁻x,vectorPosSq f x):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have h:∀i,(∫⁻x,(T i x)^2)≤(angularMass K)^2*(∫⁻x,(f i x)^2):=by
    intro i
    have hPt:=fun x=>positiveAnnulus_square_majorize hmK hK (r i) (hf i) x
    refine (lintegral_mono hPt).trans_eq ?_
    rw [lintegral_const_mul _ (positiveAnnulus_measurable hmK hK _ ((hf i).pow_const (2:ℕ))),
      actual_positiveAnnulus_mass hmK hK _ ((hf i).pow_const (2:ℕ))]
    ring
  unfold vectorPosSq
  rw [lintegral_finsetSum _ (fun i _=>(ht i).pow_const (2:ℕ)),
    lintegral_finsetSum _ (fun i _=>(hf i).pow_const (2:ℕ)),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>h i

def positiveAnnularVectorC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  if 2<p then (vectorAnnularHighC K (p/2))^(p/2)
  else if p<2 then (vectorAnnularHighC K (p/(p-1)/2))^(p/2)
  else (angularMass K)^2

theorem actual_positive_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hp:1<p):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  unfold positiveAnnularVectorC
  split_ifs with h h'
  · exact actual_positive_annular_vector_above_two hmK hK r hr f hf hM hM0 (by linarith)
  · exact actual_positive_annular_vector_below_two hmK hK r hr f hf hM hM0 hp h'
  · have he:p=2:=by linarith
    rw [he,show (2:ℝ)/2=1 by norm_num]
    simp only [ENNReal.rpow_one]
    exact actual_positive_annular_vector_two hmK hK r f hf
/-- Actual complex rough-annulus vector Lp bound at *all* p>1,
independent of finite number of scales and actual choices of radii.
No cancellation or angular L² hypothesis is needed. -/
theorem actual_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hp:1<p):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x;unfold vectorSq vectorPosSq
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' (actualAnnulusAt_norm_majorize hmK hK _ (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324

end

/-! ## R324.ActualShortAbsVectorLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {I:Type*}[Fintype I]
def shortAbsAmplitude (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
lemma shortAbsAmplitude_measurable {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (shortAbsAmplitude K R f):=by
  unfold shortAbsAmplitude
  have hMe:Measurable (fun p:Plane×ℝ=>ENNReal.ofReal ‖circularConvolution K (R*p.2) f p.1‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)).norm.ennreal_ofReal
  exact hMe.lintegral_prod_right'

lemma shortAbsAmplitude_positive_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    shortAbsAmplitude K R f x≤ positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=angularAbsMeasure K
  letI:=angularAbsMeasure_finite hmK hK
  let T:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmT:Measurable T:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hPt:∀t,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖≤∫⁻z,T (z,t) ∂ν:=by
    intro t
    unfold circularConvolution shiftConvolution
    have hN:=enorm_integral_le_lintegral_enorm (μ:=circleProb) (fun z=>K z*f (x-circularShift (R*t) z))
    rw [←ofReal_norm] at hN
    refine hN.trans_eq ?_
    have hMe:Measurable (fun z=>T (z,t)):=hmT.comp (measurable_id.prodMk measurable_const)
    rw [show (∫⁻z,T (z,t) ∂ν)=(∫⁻z,ENNReal.ofReal ‖K z‖*T (z,t) ∂circleProb) from
      lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hMe]
    apply lintegral_congr
    intro z
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  unfold shortAbsAmplitude positiveAnnulus
  refine (lintegral_mono hPt).trans_eq ?_
  exact (lintegral_prod_symm _ hmT.aemeasurable).symm
lemma shortAbsAmplitude_sq_le_energy {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    (shortAbsAmplitude K R f x)^2≤2*spatialCircularEnergy K R f x:=by
  let η:=radialUnitMeasure
  let F:=fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
  have hmF:Measurable F:=((circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  have h:=lintegral_power_le_mass η F hmF (p:=2) (by norm_num)
  rw [show η univ=1 from radialUnitMeasure_mass,ENNReal.one_rpow,one_mul,
    ] at h
  have h':(∫⁻t,F t ∂η)^2≤∫⁻t,(F t)^2 ∂η:=by simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
  refine h'.trans ?_
  unfold spatialCircularEnergy radialSquare
  have hmE:Measurable (fun t:ℝ=>radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=
    radialEnergyWeight_measurable.mul (((circularConvolution_joint_measurable hmK hmf).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.pow_const (2:ℕ) |>.ennreal_ofReal)
  rw [←lintegral_const_mul _ hmE]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (1:ℝ) 2))] with t ht
  unfold F radialEnergyWeight
  rw [←ENNReal.ofReal_pow (norm_nonneg _),←mul_assoc]
  apply le_mul_of_one_le_left'
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_mul_inv_iff₀ (by linarith [ht.1]:0<t)).2 (by linarith [ht.2]))

theorem actual_short_abs_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hp:1<p):
    (∫⁻x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x
    apply Finset.sum_le_sum
    intro i hi
    exact pow_le_pow_left' (shortAbsAmplitude_positive_le hmK hK (r i) (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324

end

/-! ## R324.ActualShortOffsetGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
def shortQReal:ℝ:=(2:ℝ)^(-1/8:ℝ)
lemma shortQReal_pos:0<shortQReal:=by unfold shortQReal;positivity
lemma shortQReal_le_one:shortQReal≤1:=by
  unfold shortQReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma shortQReal_ge_half:(1/2:ℝ)≤ shortQReal:=by
  unfold shortQReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/8:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma shortQReal_signed_le_distance (j c:ℤ):shortQReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ shortQReal_pos shortQReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:shortQReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) shortQReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr shortQReal_pos.le) hq _)

def shortOffsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((8*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h)

lemma shortOffsetFactor_nonneg (m:ℕ)(h:ℤ):0≤ shortOffsetFactor m h:=bot_le

lemma short_high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    circularEnergyRatio^((j-k).toNat)≤ ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:shortQReal^l=shortQReal^h*shortQReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ shortQReal_pos.ne',hl]
    congr 1
    omega
  have hm:shortQReal^l≤ shortQReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (shortQReal_signed_le_distance j (k+h)) (zpow_nonneg shortQReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow shortQReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma short_high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:shortQReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using shortQReal_ge_half) _
  have hR:1≤ shortQReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem short_dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤ A)
    (hL:∀j,j < k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat)):
    a j≤2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [shortOffsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_right (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_right (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [shortOffsetFactor,if_neg hNeg]
    by_cases hm:h < ((8*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_right (short_high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=short_high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324

end

/-! ## R324.ActualShortOffsetL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_short_offset_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤
      512*A*shortOffsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let E:=fun j:ℤ=>ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)
  have hU:∀j,E j≤ A:=fun _=>(circularEnergy_uniform hK hξp).trans hLA
  have hL:∀j,j<k→E j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=
    fun j hj=>(circularEnergy_relative_low hK hZero hξp hk2 hj).trans (mul_le_mul_left hLA _)
  have hR:∀j,k≤ j→E j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat):=
    fun j hj=>(circularEnergy_relative_high hmK hK hξp hk1 hj).trans (mul_le_mul_left hAtom _)
  have hPt:∀j,E j*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤128*A*shortOffsetFactor m h*halfGeom^dyadicDistance j (k+h):=by
    intro j
    let d:=dyadicDistance j (k+h)
    have hd:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;congr 1;ring
    have hE:=short_dyadic_envelope_transport E A m k h j hU hL hR
    have hD:ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤64*halfGeom^(4*d):=by
      have hB:=pow_le_pow_left₀ (heatPhiDiff_nonneg _ _) (heatPhiDiff_geometric hξp hC (j-h)) 2
      rw [hd,mul_pow,←pow_mul,show (2*d)*2=4*d by omega] at hB
      refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      norm_num [halfGeom]
    refine (mul_le_mul' hE hD).trans ?_
    change 2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^d*(64*halfGeom^(4*d))≤128*A*shortOffsetFactor m h*halfGeom^d
    have he:(2:ℝ≥0∞)^d*halfGeom^(4*d)=(halfGeom^d)^3:=by
      unfold halfGeom
      rw [show 4*d=d+3*d by omega,pow_add,←mul_assoc,←mul_pow,show (2:ℝ≥0∞)*2⁻¹=1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul,←pow_mul,mul_comm 3 d]
    calc
      _=128*A*shortOffsetFactor m h*((2:ℝ≥0∞)^d*halfGeom^(4*d)):=by ring
      _≤_:=by
        rw [he,←pow_mul]
        exact mul_le_mul_right (halfGeom_pow_le (by omega)) _
  exact (centered_geometric_sum _ (128*A*shortOffsetFactor m h) _ S hPt).trans_eq (by ring)

theorem actual_short_offset_L2_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:=fun j x=>spatialCircularEnergy K ((2:ℝ)^j) (heatDifference (j-h) f) x
  let F:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  let W:=fun j ξ=>frequencyCircularEnergy K ((2:ℝ)^j) ξ*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)
  have hmE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK (hf.heatDifference _).continuous.measurable _
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmW:∀j,Measurable (W j):=by
    intro j
    have hM:Measurable (heatPhiDiff (j-h)):=by unfold heatPhiDiff heatPhi frequencySize;fun_prop
    exact (frequencyCircularEnergy_measurable hmK _).mul ((hM.pow_const (2:ℕ)).ennreal_ofReal)
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=by
    intro j
    unfold E
    rw [actual_circular_energy_parseval_class hmK hK (hf.heatDifference _) _]
    apply lintegral_congr
    intro ξ
    rw [actual_heatDifference_fourier _ hf,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),
      mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    unfold W F
    ring
  have hPt:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤2*∑j∈S,E j x:=by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>shortAbsAmplitude_sq_le_energy hmK _ (hf.heatDifference _).continuous.measurable x
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hmE j)),lintegral_finsetSum _ (fun j _=>hmE j)]
  simp_rw [hEq]
  rw [←lintegral_finsetSum (f:=fun j ξ=>W j ξ*F ξ) _ (fun j _=>(hmW j).mul hmF)]
  have hB:∀ξ,(∑j∈S,W j ξ*F ξ)≤(512*A*shortOffsetFactor m h)*F ξ:=by
    intro ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_left
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact actual_short_offset_symbol_sum hmK hK hZero m A hLA hAtom S h ξ
  refine (mul_le_mul_right (lintegral_mono hB) _).trans_eq ?_
  rw [lintegral_const_mul _ hmF,←fourierFunction_parseval hf]
  ring
end
end R324

end

/-! ## R324.ActualShortOffsetAELimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000

lemma heatConvolution_measurable_actual (v:ℝ≥0){f:Plane→ℂ}(hm:Measurable f):Measurable (heatConvolution v f):=by
  unfold heatConvolution
  have hM:Measurable (fun p:Plane×Plane=>f (p.1-p.2)):=hm.comp (measurable_fst.sub measurable_snd)
  exact hM.stronglyMeasurable.integral_prod_right'.measurable
lemma heatDifference_measurable_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f):Measurable (heatDifference j f):=
  (heatConvolution_measurable_actual _ hm).sub (heatConvolution_measurable_actual _ hm)
lemma heatDifference_bound_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    ‖heatDifference j f x‖≤2*M:=by
  have h1:=heatConvolution_bound (heatScale j) hm hM x
  have h2:=heatConvolution_bound (heatScale (j+1)) hm hM x
  exact (norm_sub_le _ _).trans (by linarith)
lemma actual_heatDifference_ae_limit (j:ℤ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatDifference j (g n) x) atTop (𝓝 (heatDifference j f x)):=by
  have h:∀v:ℝ≥0,∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatConvolution v (g n) x) atTop (𝓝 (heatConvolution v f x)):=by
    intro v
    simp_rw [heatConvolution_eq_shift]
    exact actual_shiftConvolution_ae_limit (planeGaussian v) measurable_const (integrable_const _) measurable_id g f hmg hmf hM hLim
  filter_upwards [h (heatScale j),h (heatScale (j+1))] with x h1 h2
  exact h1.sub h2

lemma shortAbsAmplitude_eq_integral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    shortAbsAmplitude K R f x=ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,‖circularConvolution K (R*t) f x‖):=by
  let η:=radialUnitMeasure
  have hm:Measurable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm
  have hi:Integrable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖) η:=by
    apply (integrable_const (M*(∫z,‖K z‖ ∂circleProb))).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ f hK (circularShift_measurable _) hmf hM _
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _)).symm
theorem actual_shortAbsAmplitude_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hMf:∀x,‖f x‖≤ M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>shortAbsAmplitude K R (g n) x) atTop (𝓝 (shortAbsAmplitude K R f x)):=by
  let η:=radialUnitMeasure
  let C:=fun n (p:ℝ×Plane)=>circularConvolution K (R*p.1) (g n) p.2
  let D:=fun p:ℝ×Plane=>circularConvolution K (R*p.1) f p.2
  have hmC:∀n,Measurable (C n):=fun n=>(circularConvolution_joint_measurable hmK (hmg n)).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hmD:Measurable D:=(circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hEach:∀t:ℝ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    fun t=>actual_shiftConvolution_ae_limit circleProb hmK hK (circularShift_measurable (R*t)) g f hmg hmf hM hLim
  have hSet:MeasurableSet {p:ℝ×Plane|Tendsto (fun n=>C n p) atTop (𝓝 (D p))}:=measurableSet_tendsto_fun hmC hmD
  have hJoint:∀ᵐx:Plane ∂volume,∀ᵐt:ℝ ∂η,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    (Measure.ae_ae_comm hSet).mp (Eventually.of_forall hEach)
  filter_upwards [hJoint] with x hx
  have heG:∀n,shortAbsAmplitude K R (g n) x=ENNReal.ofReal (∫t,‖C n (t,x)‖ ∂η):=
    fun n=>shortAbsAmplitude_eq_integral hmK hK R (hmg n) (hM n) x
  have heF:shortAbsAmplitude K R f x=ENNReal.ofReal (∫t,‖D (t,x)‖ ∂η):=
    shortAbsAmplitude_eq_integral hmK hK R hmf hMf x
  simp_rw [heG,heF]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>M*(∫z,‖K z‖ ∂circleProb))
  · intro n;exact ((hmC n).comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ (g n) hK (circularShift_measurable _) (hmg n) (hM n) _
  · exact hx.mono fun t ht=>ht.norm

theorem actual_short_offset_L2_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let g:=inputMollified f
  have hg:∀n,Measurable (g n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hMg:∀n x,‖g n x‖≤ M:=fun n x=>inputMollified_bound hmf hM n x
  have hLim:=actual_inputMollified_ae_tendsto hmf hM
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto
      (fun n=>shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x) atTop
      (𝓝 (shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)):=by
    intro j
    exact actual_shortAbsAmplitude_ae_limit hmK hK _ _ _
      (fun n=>heatDifference_measurable_actual _ (hg n)) (heatDifference_measurable_actual _ hmf)
      (fun n=>heatDifference_bound_actual _ (hg n) (hMg n)) (heatDifference_bound_actual _ hmf hM)
      (actual_heatDifference_ae_limit (j-h) g f hg hmf hMg hLim)
  have hAll:=ae_all_iff.mpr hEach
  let F:=fun n x=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x)^2
  have hmF:∀n,Measurable (F n):=fun n=>Finset.measurable_sum _ (fun j _=>
    (shortAbsAmplitude_measurable hmK _ (heatDifference_measurable_actual _ (hg n))).pow_const (2:ℕ))
  have hP:∀ᵐx:Plane ∂volume,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤ liminf (fun n=>F n x) atTop:=by
    filter_upwards [hAll] with x hx
    have hT:Tendsto (fun n=>F n x) atTop
        (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)):=tendsto_finsetSum _ (fun j _=>by
          have ht:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hx j)
          simpa [ENNReal.rpow_natCast,Function.comp_def] using ht)
    exact hT.liminf_eq.ge
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    intro n
    exact (actual_short_offset_L2_class hmK hK hZero m A hLA hAtom S h
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n))).trans
      (mul_le_mul_right (actual_inputMollified_L2_contraction hmf n) _)
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324

end
/-! ## R324.ActualShortOffsetOperator -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
lemma shiftConvolution_add_plane {P:Type*}[MeasurableSpace P](ν:Measure P)(K:P→ℂ)(z:P→Plane)
    (hK:Integrable K ν)(hz:Measurable z){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shiftConvolution ν K z (f+g) x=shiftConvolution ν K z f x+shiftConvolution ν K z g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  have hIf:Integrable (fun p=>K p*f (x-z p)) ν:=by
    simpa [mul_comm] using hK.bdd_mul_uniform (hmf.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨M,fun p=>hBf _⟩
  have hIg:Integrable (fun p=>K p*g (x-z p)) ν:=by
    simpa [mul_comm] using hK.bdd_mul_uniform (hmg.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨N,fun p=>hBg _⟩
  unfold shiftConvolution
  simp only [Pi.add_apply,mul_add]
  exact integral_add hIf hIg

lemma BoundedData.add_plane {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):BoundedData volume (f+g):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  refine ⟨hmf.add hmg,hif.add hig,M+N,add_nonneg hM hN,fun x=>?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hBf x) (hBg x))
lemma BoundedData.heatDifference {f:Plane→ℂ}(hf:BoundedData volume f)(j:ℤ):
    BoundedData volume (heatDifference j f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨heatDifference_measurable_actual j hm,?_,2*M,by positivity,heatDifference_bound_actual j hm hB⟩
  exact (heatConvolution_integrable _ hm hi).sub (heatConvolution_integrable _ hm hi)
lemma heatDifference_add_bounded (j:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    heatDifference j (f+g)=heatDifference j f+heatDifference j g:=by
  funext x
  unfold heatDifference
  simp_rw [heatConvolution_eq_shift]
  rw [shiftConvolution_add_plane _ _ _ (integrable_const _) measurable_id hf hg,
    shiftConvolution_add_plane _ _ _ (integrable_const _) measurable_id hf hg]
  change _=shiftConvolution _ _ _ f x-shiftConvolution _ _ _ f x+(shiftConvolution _ _ _ g x-shiftConvolution _ _ _ g x)
  ring
lemma shortAbsAmplitude_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):shortAbsAmplitude K R f x≠⊤:=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  rw [shortAbsAmplitude_eq_integral hmK hK R hm hB]
  exact ENNReal.ofReal_ne_top
lemma shortAbsAmplitude_add {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shortAbsAmplitude K R (f+g) x≤ shortAbsAmplitude K R f x+shortAbsAmplitude K R g x:=by
  unfold shortAbsAmplitude
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hf.1).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  rw [←lintegral_add_left hm]
  apply lintegral_mono
  intro t
  unfold circularConvolution
  dsimp only
  rw [shiftConvolution_add_plane _ _ _ hK (circularShift_measurable _) hf hg]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
def shortOffsetOperator (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℝ:=
  Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal^2)
lemma shortOffsetOperator_measurable {K:Circle→ℂ}(hmK:Measurable K)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (shortOffsetOperator K S h f):=
  (Finset.measurable_sum _ (fun j _=>((shortAbsAmplitude_measurable hmK _ (heatDifference_measurable_actual _ hmf)).ennreal_toReal).pow_const (2:ℕ))).sqrt
lemma shortOffsetOperator_nonnegative (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):
    0≤ shortOffsetOperator K S h f x:=Real.sqrt_nonneg _
lemma shortOffsetOperator_coarse_sublinear {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    shortOffsetOperator K S h (f+g) x≤2*(shortOffsetOperator K S h f x+shortOffsetOperator K S h g x):=by
  let a:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) g) x).toReal
  let c:=fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (f+g)) x).toReal
  have hC:∀j,c j≤a j+b j:=by
    intro j
    unfold a b c
    rw [heatDifference_add_bounded _ hf hg]
    have hFin1:=shortAbsAmplitude_finite hmK hK ((2:ℝ)^j) (hf.heatDifference (j-h)) x
    have hFin2:=shortAbsAmplitude_finite hmK hK ((2:ℝ)^j) (hg.heatDifference (j-h)) x
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin1,hFin2⟩) (shortAbsAmplitude_add hmK hK _ (hf.heatDifference _) (hg.heatDifference _) x)).trans_eq (ENNReal.toReal_add hFin1 hFin2)
  have hP:∑j∈S,(c j)^2≤2*(∑j∈S,(a j)^2)+2*(∑j∈S,(b j)^2):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have h:=pow_le_pow_left₀ (ENNReal.toReal_nonneg (a:=shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (f+g)) x)) (hC j) 2
    exact h.trans (by nlinarith [sq_nonneg (a j-b j)])
  change Real.sqrt (∑j∈S,(c j)^2)≤2*(Real.sqrt (∑j∈S,(a j)^2)+Real.sqrt (∑j∈S,(b j)^2))
  have hA:=Real.sq_sqrt (show 0≤∑j∈S,(a j)^2 from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hB:=Real.sq_sqrt (show 0≤∑j∈S,(b j)^2 from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (∑j∈S,(a j)^2)) (Real.sqrt_nonneg (∑j∈S,(b j)^2))]
lemma shortOffsetOperator_power {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:BoundedData volume f)(p:ℝ)(hp:0<p)(x:Plane):
    ENNReal.ofReal ((shortOffsetOperator K S h f x)^p)=
      (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)^(p/2):=by
  unfold shortOffsetOperator
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),show (1/2:ℝ)*p=p/2 by ring]
  rw [←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite hmK hK _ (hf.heatDifference _) x)]
end
end R324

end

/-! ## R324.ActualHeatPairAdjoint -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma BoundedData.heat {f:Plane→ℂ}(hf:BoundedData volume f)(t:ℝ≥0):BoundedData volume (heatConvolution t f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  exact ⟨heatConvolution_measurable_actual t hm,heatConvolution_integrable t hm hi,M,hM,heatConvolution_bound t hm hB⟩
lemma BoundedData.sub_plane {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):BoundedData volume (f-g):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  refine ⟨hmf.sub hmg,hif.sub hig,M+N,add_nonneg hM hN,fun x=>?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hBf x) (hBg x))
lemma BoundedData.heatPair {f:Plane→ℂ}(hf:BoundedData volume f)(u v:ℝ≥0)(j:ℤ):
    BoundedData volume (heatPairDifference u v j f):=(hf.heat _).sub_plane (hf.heat _)
lemma actual_heat_pairing (t:ℝ≥0){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    (∫x,heatConvolution t f x*conj (g x))=∫x,f x*conj (heatConvolution t g x):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  let ν:=planeGaussian t
  let A:=fun z:Plane×Plane=>f (z.2-z.1)*conj (g z.2)
  have hmA:Measurable A:=(hmf.comp (measurable_snd.sub measurable_fst)).mul (Complex.continuous_conj.measurable.comp (hmg.comp measurable_snd))
  have hI:Integrable A (ν.prod volume):=by
    have ha:Integrable (fun z:Plane×Plane=>f (z.2-z.1)) (ν.prod volume):=by
      simpa only [one_mul,id_eq] using shiftConvolution_pair_integrable ν (h:=fun _=>(1:ℂ)) (z:=id) measurable_const (integrable_const _) measurable_id hmf hif
    simpa only [A,mul_comm,Function.comp_apply] using ha.bdd_mul_uniform (Complex.continuous_conj.measurable.comp (hmg.comp measurable_snd)).aestronglyMeasurable ⟨N,fun z=>by simpa using hBg z.2⟩
  let B:=fun z:Plane×Plane=>f z.2*conj (g (z.2+z.1))
  have hmB:Measurable B:=(hmf.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp (hmg.comp (measurable_snd.add measurable_fst)))
  have hIB:Integrable B (ν.prod volume):=by
    have hF:Integrable (fun z:Plane×Plane=>f z.2) (ν.prod volume):=by
      change Integrable (f ∘ Prod.snd) (ν.prod volume)
      apply (integrable_prod_iff (hmf.comp measurable_snd).aestronglyMeasurable).2
      refine ⟨Eventually.of_forall (fun _=>hif),?_⟩
      exact integrable_const (μ:=ν) (∫x,‖f x‖)
    simpa only [B,mul_comm,Function.comp_apply] using hF.bdd_mul_uniform (Complex.continuous_conj.measurable.comp (hmg.comp (measurable_snd.fun_add measurable_fst))).aestronglyMeasurable ⟨N,fun z=>by simpa using hBg (z.2+z.1)⟩
  have he:∀z,(∫x,A (z,x))=∫x,B (z,x):=by
    intro z
    calc
      _=∫x,A (z,x+z):=(integral_add_right_eq_self (fun x=>A (z,x)) z).symm
      _=_:=by apply integral_congr_ae (Eventually.of_forall _);intro x;simp [A,B]
  calc
    _=∫x,∫z,A (z,x) ∂ν:=by
      apply integral_congr_ae (Eventually.of_forall _)
      intro x
      unfold heatConvolution A ν
      exact (integral_mul_const _ _).symm
    _=∫z,(∫x,A (z,x)) ∂ν:=by rw [←integral_prod_symm _ hI,integral_prod _ hI]
    _=∫z,(∫x,B (z,x)) ∂ν:=integral_congr_ae (Eventually.of_forall he)
    _=∫x,∫z,B (z,x) ∂ν:=by rw [←integral_prod _ hIB,integral_prod_symm _ hIB]
    _=_:=by
      apply integral_congr_ae (Eventually.of_forall _)
      intro x
      change (∫z,f x*conj (g (x+z)) ∂ν)=_
      rw [integral_const_mul,integral_conj]
      congr 2
      have hm:Measurable (fun z:Plane=>g (x+z)):=hmg.comp (measurable_const.add measurable_id)
      rw [show (∫z,g (x+z) ∂ν)=∫z,g (x-z) ∂ν from ?_]
      · rfl
      · conv_lhs=> rw [show ν=Measure.map (fun y:Plane=>-y) ν from (planeGaussian_symmetric t).symm]
        rw [integral_map continuous_neg.measurable.aemeasurable hm.aestronglyMeasurable]
        simp_rw [←sub_eq_add_neg]

lemma actual_heatPair_pairing (u v:ℝ≥0)(j:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    (∫x,heatPairDifference u v j f x*conj (g x))=∫x,f x*conj (heatPairDifference u v j g x):=by
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  have hL:∀t:ℝ≥0,Integrable (fun x=>heatConvolution t f x*conj (g x)):=fun t=>
    by simpa only [mul_comm,Function.comp_apply] using (heatConvolution_integrable t hmf hif).bdd_mul_uniform (Complex.continuous_conj.measurable.comp hmg).aestronglyMeasurable ⟨N,fun x=>by simpa using hBg x⟩
  have hR:∀t:ℝ≥0,Integrable (fun x=>f x*conj (heatConvolution t g x)):=fun t=>
    by simpa only [mul_comm,Function.comp_apply] using hif.bdd_mul_uniform (Complex.continuous_conj.measurable.comp (heatConvolution_measurable_actual t hmg)).aestronglyMeasurable ⟨N,fun x=>by simpa using heatConvolution_bound t hmg hBg x⟩
  unfold heatPairDifference
  simp_rw [sub_mul,map_sub,mul_sub]
  rw [integral_sub (hL _) (hL _),integral_sub (hR _) (hR _),
    actual_heat_pairing _ ⟨hmf,hif,M,hM,hBf⟩ ⟨hmg,hig,N,hN,hBg⟩,actual_heat_pairing _ ⟨hmf,hif,M,hM,hBf⟩ ⟨hmg,hig,N,hN,hBg⟩]
end
end R324

end

/-! ## R324.ActualShortOffsetRawLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def shortOffsetRawC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  positiveAnnularVectorC K p*(2*2^(p/2)*heatAdaptiveLpC p)
theorem actual_short_offset_raw_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal ((shortOffsetOperator K S h f x)^p))≤
      shortOffsetRawC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨hmf,hfi,M,hM,hB⟩:=hf
  let g:↥S→Plane→ℂ:=fun j=>heatDifference (j.val-h) f
  have hmg:∀j,Measurable (g j):=fun j=>heatDifference_measurable_actual _ hmf
  have hBg:∀j x,‖g j x‖≤2*M:=fun j=>heatDifference_bound_actual _ hmf hB
  have hV:=actual_short_abs_vector_Lp hmK hK (fun j:↥S=>(2:ℝ)^j.val) (fun j=>by positivity) g hmg hBg hp
  have hEq:∀x,(∑j:↥S,(shortAbsAmplitude K ((2:ℝ)^j.val) (g j) x)^2)=
      ∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2:=by
    intro x
    exact Finset.sum_attach S (fun j:ℤ=>(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)
  simp_rw [hEq] at hV
  simp_rw [shortOffsetOperator_power hmK hK S h ⟨hmf,hfi,M,hM,hB⟩ p (by linarith:0<p)]
  refine hV.trans ?_
  unfold shortOffsetRawC
  rw [mul_assoc]
  apply mul_le_mul_right
  have he:∀x,vectorSq g x=∑j∈S.image (fun j=>j-h),ENNReal.ofReal (‖heatDifference j f x‖^2):=by
    intro x
    unfold vectorSq g
    have hAttach:(∑j:↥S,ENNReal.ofReal (‖heatDifference (j.val-h) f x‖^2))=
        ∑j∈S,ENNReal.ofReal (‖heatDifference (j-h) f x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖heatDifference (j-h) f x‖^2))
    rw [hAttach,Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
  simp_rw [he]
  exact actual_heatDifference_square_Lp _ hmf hfi hB hp

lemma angularMass_eq_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb):angularMass K=annularL1 K:=by
  unfold angularMass annularL1
  exact (ofReal_integral_eq_lintegral_ofReal hK.norm (Eventually.of_forall fun _=>norm_nonneg _)).symm
lemma angularMass_le_one_of_short_normalized {K:Circle→ℂ}(hK:Integrable K circleProb)(hA:circularEnergyL1 K≤1):
    angularMass K≤1:=by
  unfold circularEnergyL1 at hA
  rw [←angularMass_eq_annularL1 hK] at hA
  have h1:(angularMass K)^2≤1:=(le_mul_of_one_le_left' (by norm_num) (a:=(angularMass K)^2)).trans hA
  have hh:=ENNReal.rpow_le_rpow h1 (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one,ENNReal.one_rpow] at hh
  exact hh
def shortOffsetUniversalRawC (p:ℝ):ℝ≥0∞:=
  (if 2<p then (6*(realCenteredStrongC ((p/2)/(p/2-1)))^(1/((p/2)/(p/2-1))))^(p/2)
    else if p<2 then (6*(realCenteredStrongC ((p/(p-1)/2)/(p/(p-1)/2-1)))^(1/((p/(p-1)/2)/(p/(p-1)/2-1))))^(p/2)
    else 1)*(2*2^(p/2)*heatAdaptiveLpC p)
lemma shortOffsetRawC_le_universal {K:Circle→ℂ}(hK:Integrable K circleProb)(hA:circularEnergyL1 K≤1){p:ℝ}(hp:1<p):
    shortOffsetRawC K p≤ shortOffsetUniversalRawC p:=by
  have hW:=angularMass_le_one_of_short_normalized hK hA
  have hW2:(angularMass K)^2≤1:=by simpa using pow_le_pow_left' hW 2
  unfold shortOffsetRawC shortOffsetUniversalRawC
  apply mul_le_mul_left
  unfold positiveAnnularVectorC
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    calc
      _≤1*6*(realCenteredStrongC ((p/2)/(p/2-1)))^(1/((p/2)/(p/2-1))):=mul_le_mul_left (mul_le_mul_left hW2 _) _
      _=_:=by simp
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    calc
      _≤1*6*(realCenteredStrongC ((p/(p-1)/2)/(p/(p-1)/2-1)))^(1/((p/(p-1)/2)/(p/(p-1)/2-1))):=mul_le_mul_left (mul_le_mul_left hW2 _) _
      _=_:=by simp
  · exact hW2
end
end R324

end

/-! ## R324.ActualBalancedInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
lemma balanced_scale_power (d:ℝ≥0∞)(hd:d≠0)(hdt:d≠⊤)(u v w:ℝ)(hw:0<w):
    ENNReal.ofReal ((d.toReal^u)^v/w)=d^(u*v)*ENNReal.ofReal w⁻¹:=by
  have hh:0<d.toReal:=ENNReal.toReal_pos hd hdt
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hh.le _) _),←Real.rpow_mul hh.le]
  rw [←ENNReal.ofReal_rpow_of_pos hh,ENNReal.ofReal_toReal hdt]
/-- The two optimized branches of actual sublinear interpolation.
The decay parameter is genuine finite and positive and may depend on the offset. -/
theorem actual_balanced_sublinear {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
    (T:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(T f x+T g x))
    {r p s:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)
    (Cr Cs d:ℝ≥0∞)(hd:d≠0)(hdt:d≠⊤)(lo:Bool)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^r) ∂μ)≤
      (Cr*(if lo then d else 1))*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^s) ∂μ)≤
      (Cs*(if lo then 1 else d))*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*
        d^(if lo then (s-p)/(s-r) else (p-r)/(s-r))*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  let u:ℝ:=if lo then 1/(s-r) else -1/(s-r)
  let a:=d.toReal^u
  have ha:0<a:=Real.rpow_pos_of_pos (ENNReal.toReal_pos hd hdt) _
  have h:=actual_sublinear_interpolation T hm hpos hSub hr hrp hps hp ha _ _ hR hS hf
  refine h.trans_eq ?_
  rw [show ENNReal.ofReal (a^(r-p)/(p-r))=d^(u*(r-p))*ENNReal.ofReal (p-r)⁻¹ from
    balanced_scale_power d hd hdt u (r-p) (p-r) (by linarith),
    show ENNReal.ofReal (a^(s-p)/(s-p))=d^(u*(s-p))*ENNReal.ofReal (s-p)⁻¹ from
    balanced_scale_power d hd hdt u (s-p) (s-p) (by linarith)]
  have hsr:s-r≠0:=by linarith
  cases lo
  · simp only [Bool.false_eq_true,if_false,mul_one]
    have hu:u= -1/(s-r):=rfl
    have e1:u*(r-p)=(p-r)/(s-r):=by rw [hu];ring
    have e2:1+u*(s-p)=(p-r)/(s-r):=by rw [hu];field_simp <;> ring
    rw [e1]
    have hD:d*d^(u*(s-p))=d^((p-r)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e2]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*d^((p-r)/(s-r))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*(d*d^(u*(s-p)))):=by ring
      _=_:=by rw [hD];ring
  · simp only [if_pos rfl,if_true,mul_one]
    have hu:u=1/(s-r):=rfl
    have e1:1+u*(r-p)=(s-p)/(s-r):=by rw [hu];field_simp <;> ring
    have e2:u*(s-p)=(s-p)/(s-r):=by rw [hu];ring
    -- combine the one additional decay factor with the first endpoint
    rw [e2]
    have hD:d*d^(u*(r-p))=d^((s-p)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e1]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*(d*d^(u*(r-p)))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*d^((s-p)/(s-r))):=by ring
      _=_:=by rw [hD];ring
end
end R324

end

/-! ## R324.ActualShortOffsetDecayLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma shortOffsetFactor_ne_zero (m:ℕ)(h:ℤ):shortOffsetFactor m h≠0:=by
  unfold shortOffsetFactor
  split_ifs
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  · norm_num
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos shortQReal_pos _)))
lemma shortOffsetFactor_ne_top (m:ℕ)(h:ℤ):shortOffsetFactor m h≠⊤:=by
  unfold shortOffsetFactor
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · norm_num
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top
def shortInterpolationCoeff (r p s:ℝ)(Cr Cs:ℝ≥0∞):ℝ≥0∞:=
  ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹+
  ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹
def shortDecayExponent (p:ℝ):ℝ:=
  if p<2 then (p-(p+1)/2)/(2-(p+1)/2) else if 2<p then (2*p-p)/(2*p-2) else 1
def shortDecayC (p:ℝ):ℝ≥0∞:=
  if p<2 then shortInterpolationCoeff ((p+1)/2) p 2 (shortOffsetUniversalRawC ((p+1)/2)) 1024
  else if 2<p then shortInterpolationCoeff 2 p (2*p) 1024 (shortOffsetUniversalRawC (2*p))
  else 1024
lemma shortDecayExponent_pos {p:ℝ}(hp:1<p):0<shortDecayExponent p:=by
  unfold shortDecayExponent
  split_ifs with h h'
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)
  · norm_num

lemma shortOffsetUniversalRawC_finite {p:ℝ}(hp:1<p):shortOffsetUniversalRawC p≠⊤:=by
  unfold shortOffsetUniversalRawC
  apply ENNReal.mul_ne_top _ _
  · split_ifs with h h'
    · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
      have hq:1<p/2:=by linarith
      exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
    · have hq:1<p/(p-1)/2:=by
        rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
        linarith
      apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
      exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
    · norm_num
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (heatAdaptiveLpC_ne_top p)

lemma shortInterpolationCoeff_finite (r p s:ℝ){Cr Cs:ℝ≥0∞}(hCr:Cr≠⊤)(hCs:Cs≠⊤):shortInterpolationCoeff r p s Cr Cs≠⊤:=by
  unfold shortInterpolationCoeff
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCr) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCs) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
lemma shortDecayC_finite {p:ℝ}(hp:1<p):shortDecayC p≠⊤:=by
  unfold shortDecayC
  split_ifs
  · exact shortInterpolationCoeff_finite _ _ _ (shortOffsetUniversalRawC_finite (by linarith)) (by norm_num)
  · exact shortInterpolationCoeff_finite _ _ _ (by norm_num) (shortOffsetUniversalRawC_finite (by linarith))
  · norm_num

theorem actual_short_offset_interpolated_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)^(p/2))≤
      shortDecayC p*(shortOffsetFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let T:=shortOffsetOperator K S h
  let d:=shortOffsetFactor m h
  have hmT:∀g,BoundedData volume g→Measurable (T g):=fun g hg=>shortOffsetOperator_measurable hmK S h hg.1
  have hpT:∀g,BoundedData volume g→∀x,0≤T g x:=fun g _=>shortOffsetOperator_nonnegative K S h g
  have hsT:∀g k,BoundedData volume g→BoundedData volume k→∀x,T (g+k) x≤2*(T g x+T k x):=
    fun g k hg hk=>shortOffsetOperator_coarse_sublinear hmK hK S h hg hk
  have hRaw:∀q:ℝ,1<q→∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((T g x)^q))≤
      shortOffsetUniversalRawC q*(∫⁻x,ENNReal.ofReal (‖g x‖^q)):=by
    intro q hq g hg
    exact (actual_short_offset_raw_Lp hmK hK S h hg hq).trans (mul_le_mul_left (shortOffsetRawC_le_universal hK hA hq) _)
  have h2:∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((T g x)^(2:ℝ)))≤
      (1024*d)*(∫⁻x,ENNReal.ofReal (‖g x‖^(2:ℝ))) :=by
    intro g hg
    have hB:=actual_short_offset_L2_bounded hmK hK hZero m 1 hA (by simpa using hAtom) S h hg.1 hg.2.2.choose_spec.2
    simp only [mul_one] at hB
    unfold T
    simp_rw [shortOffsetOperator_power hmK hK S h hg 2 (by norm_num)]
    norm_num
    simpa [d,Real.rpow_two] using hB
  simp_rw [←shortOffsetOperator_power hmK hK S h hf p (by linarith:0<p)]
  change (∫⁻x,ENNReal.ofReal ((T f x)^p))≤_
  by_cases hP:p<2
  · have hr:1<(p+1)/2:=by linarith
    have hI:=actual_balanced_sublinear T hmT hpT hsT (r:=(p+1)/2) (p:=p) (s:=2)
      (by linarith) (by linarith) hP hp (shortOffsetUniversalRawC ((p+1)/2)) 1024 d
      (shortOffsetFactor_ne_zero m h) (shortOffsetFactor_ne_top m h) false
      (by simpa using hRaw ((p+1)/2) hr) (by simpa using h2) hf
    simpa [shortDecayC,shortDecayExponent,hP,shortInterpolationCoeff,d] using hI
  · by_cases hQ:2<p
    · have hI:=actual_balanced_sublinear T hmT hpT hsT (r:=2) (p:=p) (s:=2*p)
        (by norm_num) hQ (by linarith) hp 1024 (shortOffsetUniversalRawC (2*p)) d
        (shortOffsetFactor_ne_zero m h) (shortOffsetFactor_ne_top m h) true
        (by simpa using h2) (by simpa using hRaw (2*p) (by linarith)) hf
      simpa [shortDecayC,shortDecayExponent,hP,hQ,shortInterpolationCoeff,d] using hI
    · have he:p=2:=by linarith
      subst p
      simpa [shortDecayC,shortDecayExponent,d] using h2 f hf
end
end R324

end

/-! ## R324.ActualShortOffsetSumLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def shortRootBudget (m:ℕ)(u:ℝ):ℝ≥0∞:=
  (1-(ENNReal.ofReal (1/2:ℝ))^u)⁻¹+(8*m:ℕ)+(1-circularEnergyRatio^u)⁻¹
lemma shortOffsetFactor_low_exact (m:ℕ){j:ℤ}(hj:j<0):
    shortOffsetFactor m j=(ENNReal.ofReal (1/2:ℝ))^((-j).toNat):=by
  unfold shortOffsetFactor
  rw [if_pos hj,show j=-(((-j).toNat:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,←inv_pow,
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹)]
  norm_num
  rw [max_eq_left (by omega)]
lemma shortOffsetFactor_high_exact (m:ℕ){j:ℤ}(hj:((8*m:ℕ):ℤ)≤j):
    shortOffsetFactor m j=circularEnergyRatio^((j-(8*m:ℕ)).toNat):=by
  unfold shortOffsetFactor
  rw [if_neg (by omega),if_neg (by omega)]
  let l:ℕ:=(j-(8*m:ℕ)).toNat
  have he:j=(8*m:ℕ)+(l:ℤ):=by omega
  rw [he,zpow_add₀ shortQReal_pos.ne',zpow_natCast,zpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg shortQReal_pos.le _),ENNReal.ofReal_pow shortQReal_pos.le,
    ENNReal.ofReal_pow shortQReal_pos.le,←mul_assoc]
  rw [show ((8*m:ℕ):ℤ)+(l:ℤ)-(8*m:ℕ)=(l:ℤ) by omega,Int.toNat_natCast]
  change ((2:ℝ≥0∞)^m*circularEnergyRatio^(8*m))*circularEnergyRatio^l=_
  rw [circularEnergy_ratio_cancel,one_mul]
lemma shortRootBudget_finite (m:ℕ){u:ℝ}(hu:0<u):shortRootBudget m u≠⊤:=by
  have h1:(ENNReal.ofReal (1/2:ℝ))^u<1:=by
    rw [←ENNReal.one_rpow u]
    exact ENNReal.rpow_lt_rpow (by norm_num) hu
  have h2:circularEnergyRatio^u<1:=by
    rw [←ENNReal.one_rpow u]
    apply ENNReal.rpow_lt_rpow _ hu
    unfold circularEnergyRatio
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold shortRootBudget
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1)),ENNReal.natCast_ne_top _⟩,
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h2))⟩
theorem short_offset_power_sum (m:ℕ)(S:Finset ℤ){u:ℝ}(hu:0<u):
    ∑h∈S,(shortOffsetFactor m h)^u≤ shortRootBudget m u:=by
  let H:ℤ:=(8*m:ℕ)
  let F:=fun j:ℤ=>(shortOffsetFactor m j)^u
  let L:=S.filter (fun j=>j<0)
  let T:=S.filter (fun j=>¬j<0)
  let M:=T.filter (fun j=>j<H)
  let R:=T.filter (fun j=>¬j<H)
  have h1:(∑j∈L,F j)+(∑j∈T,F j)=∑j∈S,F j:=Finset.sum_filter_add_sum_filter_not S _ F
  have h2:(∑j∈M,F j)+(∑j∈R,F j)=∑j∈T,F j:=Finset.sum_filter_add_sum_filter_not T _ F
  let q:ℝ≥0∞:=(ENNReal.ofReal (1/2:ℝ))^u
  let b:ℤ→ℝ≥0∞:=fun j=>q^(j.toNat)
  let L':Finset ℤ:=L.image (fun j=>-j)
  have hLe:∑j∈L,F j=∑j∈L',b j:=by
    unfold L'
    rw [Finset.sum_image (fun x _ y _ h=>neg_injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0: j<0:=(Finset.mem_filter.mp hj).2
    unfold F b q
    rw [shortOffsetFactor_low_exact m hj0,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    congr 1
    ring
  have hL:∑j∈L,F j≤(1-q)⁻¹:=by
    rw [hLe]
    have he:L'.filter (fun j=>¬j<0)=L':=Finset.filter_eq_self.mpr (fun j hj=>by
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
      have h0: k<0:=(Finset.mem_filter.mp hk).2
      omega)
    have hh:=dyadic_high_sum b L' 0 1 q (fun j _=>by simp [b])
    rw [he,one_mul] at hh
    exact hh
  have hMcard:M.card≤8*m:=by
    have he:M⊆Finset.Ico (0:ℤ) H:=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card he).trans_eq (by rw [Int.card_Ico];unfold H;omega)
  have hM:∑j∈M,F j≤(8*m:ℕ):=by
    have he:∀j∈M,F j=1:=by
      intro j hj
      have hj0:¬j<0:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hjH:j<H:=(Finset.mem_filter.mp hj).2
      unfold F shortOffsetFactor
      rw [if_neg hj0,if_pos hjH,ENNReal.one_rpow]
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hMcard
  have hR:∑j∈R,F j≤(1-circularEnergyRatio^u)⁻¹:=by
    have hh:=dyadic_high_sum F T H 1 (circularEnergyRatio^u) (fun j hj=>by
      unfold F
      rw [shortOffsetFactor_high_exact m hj,one_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
      apply le_of_eq
      congr 1
      ring)
    simpa [R] using hh
  unfold shortRootBudget
  rw [←h1,←h2,←add_assoc]
  exact add_le_add (add_le_add hL hM) hR
end
end R324

end

/-! ## R324.ActualFiniteMinkowski -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]
lemma positiveMoment_finset_sum (μ:Measure X){s:ℝ}(hs:0<s){I:Type*}(S:Finset I)
    (f:I→X→ℝ≥0∞)(hm:∀i,Measurable (f i)):
    positiveMoment μ s (fun x=>∑i∈S,f i x)≤∑i∈S,positiveMoment μ s (f i):=by
  induction S using Finset.induction_on with
  | empty=>simp [positiveMoment_zero μ hs]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (positiveMoment_add μ hs (hm i) (Finset.measurable_sum _ (fun j _=>hm j))).trans (add_le_add_right ih _)
lemma BoundedData.sum_plane {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i)):
    BoundedData volume (fun x=>∑i∈S,f i x):=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨by simpa,by simp,0,le_rfl,by simp⟩
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (hf i).add_plane ih
lemma shortAbsAmplitude_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i))(x:Plane):
    shortAbsAmplitude K R (fun y=>∑i∈S,f i y) x≤∑i∈S,shortAbsAmplitude K R (f i) x:=by
  induction S using Finset.induction_on with
  | empty=>simp [shortAbsAmplitude,circularConvolution,shiftConvolution]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (shortAbsAmplitude_add hmK hK R (hf i) (BoundedData.sum_plane S f hf) x).trans (add_le_add_right ih _)
lemma finite_l2_triangle {I J:Type*}[Fintype J](S:Finset I)(f:I→J→ℝ):
    Real.sqrt (∑j: J,(∑i∈S,f i j)^2)≤∑i∈S,Real.sqrt (∑j:J,(f i j)^2):=by
  let e:= (WithLp.equiv (2:ℝ≥0∞) (J→ℝ)).symm
  have he:∀a:J→ℝ,‖e a‖=Real.sqrt (∑j:J,(a j)^2):=by
    intro a
    rw [PiLp.norm_eq_sum (by norm_num:0<(2:ℝ≥0∞).toReal)]
    norm_num [Real.sqrt_eq_rpow,e]
  have hs: e (fun j=>∑i∈S,f i j)=∑i∈S,e (f i):=by
    apply (WithLp.equiv (2:ℝ≥0∞) (J→ℝ)).injective
    change _=_
    ext j
    change (∑i∈S,f i j)=(PiLp.proj (𝕜:=ℝ) 2 (fun _:J=>ℝ) j) (∑i∈S,e (f i))
    rw [map_sum]
    rfl
  have h:=norm_sum_le S (fun i=>e (f i))
  rw [←hs] at h
  simp_rw [he] at h
  exact h
end
end R324

end
