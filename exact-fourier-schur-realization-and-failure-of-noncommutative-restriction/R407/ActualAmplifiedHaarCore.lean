module

public import R407.ActualTraceAverageReceiver
public import R407.ActualLocalHaarAverage
public import R407.ActualFiniteAverageApprox

/-! ## R407.ActualHaarAverageBound -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)

lemma orbitCellBasis_norm (t r:Γ):‖orbitCellBasis D hD E hE hEf t r‖=Real.sqrt (volume (D∩E)).toReal:=by
  unfold orbitCellBasis
  rw [norm_indicatorConstLp (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞)≠∞),
    norm_one,one_mul,measureReal_def,orbitCellSet_measure D hD E t r,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- Actual finite Haar coefficient average bound at the exact L² volume
power, with a constant depending only on the fixed finite labels and p. -/
theorem localHaarAverageL_bound (hE0:volume (D∩E)≠0)(f:HaarHilbert (actualHaar ρ)):
    ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis f‖≤
      ‖matrixToSchattenL p F‖*(Real.sqrt (volume (D∩E)).toReal)⁻¹*‖f‖:=by
  let v:=Real.sqrt (volume (D∩E)).toReal
  have hvol:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<v:=Real.sqrt_pos.mpr hvol
  have hv2:v^2=(volume (D∩E)).toReal:=Real.sq_sqrt hvol.le
  let A:=localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis f
  have hEntry (i j:F):‖A i j‖≤v⁻¹*‖f‖:=by
    unfold A localHaarAverageMatrix
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hvol.le]
    have h:=norm_inner_le_norm (𝕜:=ℂ) (orbitCellBasis D hD E hE hEf i.val j.val⁻¹)
      (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f)
    rw [orbitCellBasis_norm D hD E hE hEf,LinearIsometryEquiv.norm_map] at h
    change _≤v*‖f‖ at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hvol.le)
    calc
      _ ≤ (volume (D∩E)).toReal⁻¹*(v*‖f‖):=h'
      _ = v⁻¹*‖f‖:=by rw [←hv2]; field_simp <;> ring
  have hA:‖A‖≤v⁻¹*‖f‖:=by
    exact (Matrix.norm_le_iff (mul_nonneg (inv_nonneg.mpr hv.le) (norm_nonneg f))).mpr hEntry
  change ‖matrixToSchattenL p F A‖≤_
  exact ((matrixToSchattenL p F).le_opNorm A).trans ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by rw [mul_assoc]))
end
end R407

end

/-! ## R407.ActualIndicatorCoreReceiver -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)

include hD in
lemma orbitDomain_preimage_measure:orbitDomainMeasure D (((↑):D→RealMat d)⁻¹' E)=volume (D∩E):=by
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y.property,hy⟩
  · intro hx;exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩

def indicatorMatrixCore (A:Matrix F F ℂ):FiniteCoreSimple (Γ:=Γ) D:=
  finiteSimpleIndicator D (((↑):D→RealMat d)⁻¹' E) (measurable_subtype_coe hE)
    (by rw [orbitDomain_preimage_measure D hD E];exact (measure_mono inter_subset_right).trans_lt hEf) (matrixToCore F A)
lemma indicatorMatrixCore_apply (A:Matrix F F ℂ)(x:D):
    (indicatorMatrixCore D hD E hE hEf F A).val x=if x.val∈E then matrixToCore F A else 0:=by
  unfold indicatorMatrixCore finiteSimpleIndicator
  simp [SimpleFunc.coe_piecewise,Set.indicator_apply]

variable (p:ℝ)[Fact (1≤p)]
lemma indicatorMatrixCore_trace_norm (A:Matrix F F ℂ):
    ‖coreSimpleTraceMap D hD p (indicatorMatrixCore D hD E hE hEf F A)‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
  rw [←coreSimpleMaps_norm D hD p]
  unfold indicatorMatrixCore
  have hp0:schattenLpExponent p≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  have hpt:schattenLpExponent p≠∞:=ENNReal.ofReal_ne_top
  rw [fieldMap_simpleIndicator D p _ _ _ _,norm_indicatorConstLp hp0 hpt,
    coreValueCompletion_norm,matrixToCore_norm (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)),measureReal_def,orbitDomain_preimage_measure D hD E,
    show (schattenLpExponent p).toReal=p from ENNReal.toReal_ofReal (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)).le]
  rfl

lemma sparseSchur_indicatorMatrixCore (m:Γ→ℂ)(A:Matrix F F ℂ):
    sparseSchurSimple D m (indicatorMatrixCore D hD E hE hEf F A)=indicatorMatrixCore D hD E hE hEf F (finiteLabelSchur m F A):=by
  apply Subtype.ext
  apply SimpleFunc.ext
  intro x
  change coreSchur m ((indicatorMatrixCore D hD E hE hEf F A).val x)=(indicatorMatrixCore D hD E hE hEf F (finiteLabelSchur m F A)).val x
  rw [indicatorMatrixCore_apply,indicatorMatrixCore_apply]
  by_cases hx:x.val∈E
  · rw [if_pos hx,if_pos hx,matrixToCore_schur]
  · rw [if_neg hx,if_neg hx]
    ext z;simp

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

/-- Testing the actual Haar average on its own constant finite matrix
cell recovers the literal matrix exactly, with all normalizations. -/
theorem localHaarAverage_indicatorMatrix (hE0:volume (D∩E)≠0)(A:Matrix F F ℂ):
    localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis
      (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A))=matrixToSchattenL p F A:=by
  change matrixToSchattenL p F (localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis
    (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A)))=_
  congr 1
  ext i j
  unfold localHaarAverageMatrix
  rw [coreSimple_Haar_cell_inner D hD ρ hDX hU hdis e he]
  have hInt:(∫ x in ((↑):D→RealMat d)⁻¹' E,(indicatorMatrixCore D hD E hE hEf F A).val x (i.val,j.val) ∂orbitDomainMeasure D)=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,A i j ∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    change (indicatorMatrixCore D hD E hE hEf F A).val x (i.val,j.val)=A i j
    have hx':x.val∈E:=hx
    rw [indicatorMatrixCore_apply,if_pos hx',matrixToCore_on]
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  have hz:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  rw [RCLike.real_smul_eq_coe_mul,←mul_assoc]
  have hc:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hz.ne'
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*A i j=A i j
  rw [inv_mul_cancel₀ hc,one_mul]
end
end R407

end

/-! ## R407.ActualNarrowIndicator -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Pointwise
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def narrowCell (r:ℝ)(E:Set (RealMat d)):Set (RealMat d):=r⁻¹•E
lemma narrowCell_mem {r:ℝ}(hr:0<r)(E:Set (RealMat d))(x:RealMat d):x∈narrowCell r E↔r•x∈E:=by
  unfold narrowCell
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'),inv_inv]
lemma narrowCell_measurable {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hE:MeasurableSet E):MeasurableSet (narrowCell r E):=by
  have he:narrowCell r E=(fun x:RealMat d=>r•x)⁻¹' E:=by ext x;exact narrowCell_mem hr E x
  rw [he]
  exact (continuous_const_smul r).measurable hE
lemma narrowCell_measure {r:ℝ}(hr:0<r)(E:Set (RealMat d)):
    volume (narrowCell r E)=ENNReal.ofReal ((scaleVol d r)⁻¹)*volume E:=by
  unfold narrowCell
  rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le)]
  change ENNReal.ofReal (scaleVol d r⁻¹)*volume E=_
  rw [scaleVol_inv]
lemma narrowCell_finite {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hEf:volume E<∞):volume (narrowCell r E)<∞:=by
  rw [narrowCell_measure hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEf
lemma narrowCell_positive {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hE0:volume E≠0):volume (narrowCell r E)≠0:=by
  rw [narrowCell_measure hr]
  exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (scaleVol_pos hr))) hE0
lemma narrowCell_subset {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hED:E⊆D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):narrowCell r E⊆D:=
  fun x hx=>(hHom r hr x).mp (hED ((narrowCell_mem hr E x).mp hx))

include hD in
lemma scaleRestrict_QMP {r:ℝ}(hr:0<r)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):
    QuasiMeasurePreserving (fun x:RealMat d=>r•x) (volume.restrict D) (volume.restrict D):=by
  refine ⟨(continuous_const_smul r).measurable.aemeasurable,?_⟩
  have he:(fun x:RealMat d=>r•x)⁻¹' D=D:=by ext x;exact hHom r hr x
  rw [←he,←Measure.restrict_map (continuous_const_smul r).measurable hD,scaleMap_volume hr,Measure.restrict_smul]
  rw [he]
  exact Measure.smul_absolutelyContinuous

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
lemma haarNarrow_field_ae (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (haarNarrow ρ r hr f) x t s)=ᵐ[volume] fun x=>actualHaarField ρ f (r•x) t s:=by
  change (fun x=>partialCoefficients d (actualHaarToProduct ρ (haarNarrow ρ r hr f)) (t*s⁻¹) (realDualAct ρ t x))=ᵐ[volume]
    fun x=>partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t (r•x))
  rw [haarNarrow_coeff]
  have h:=(betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae
    (matRawScale_ae r hr (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)))
  filter_upwards [h] with x hx
  change matRawScale r hr (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)) (realDualAct ρ t x)=
    partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (r•realDualAct ρ t x) at hx
  rw [hx]
  congr 1
  have h1:matrixAction (dualRep ρ) t x=realDualAct ρ t x:=dualRep_act_eq ρ t x
  have h2:matrixAction (dualRep ρ) t (r•x)=realDualAct ρ t (r•x):=dualRep_act_eq ρ t (r•x)
  rw [←h1,←h2]
  exact (matrixAction_smul (dualRep ρ) t r x).symm

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- Physical narrowing sends every genuine constant matrix cell on a
homogeneous measurable transversal to its enlarged frequency cell. -/
theorem haarNarrow_indicator (r:ℝ)(hr:0<r)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset Γ)(A:Matrix F F ℂ):
    haarNarrow ρ r hr (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A))=
      actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let q':=indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have h1:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D)) (haarNarrow_field_ae ρ r hr f t s)
  have h2:=(scaleRestrict_QMP D hD hr hHom).ae (actualHaarCoreVector_spec ρ D hD e he hdis q t s)
  filter_upwards [h1,h2,actualHaarCoreVector_spec ρ D hD e he hdis q' t s,ae_restrict_mem hD] with x hx1 hx2 hx3 hx
  change actualHaarField ρ (haarNarrow ρ r hr f) x t s=actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q') x t s
  rw [hx1,hx2,hx3]
  have hxr:r•x∈D:=(hHom r hr x).mpr hx
  unfold coreRawField
  rw [dif_pos hxr,dif_pos hx]
  unfold q q'
  rw [indicatorMatrixCore_apply,indicatorMatrixCore_apply]
  rw [narrowCell_mem hr E x]

end
end R407

end

/-! ## R407.ActualGeneralMultiplier -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Literal physical Haar coefficient multiplication by an arbitrary bounded
measurable symbol on the actual semidirect product. -/
def haarGeneralMul (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C):
    HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedMulOp M hM hC).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)
lemma haarGeneralMul_coords (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    actualHaarToProduct ρ (haarGeneralMul ρ M hM hC f)=boundedMulOp M hM hC (actualHaarToProduct ρ f):=
  (actualHaarToProduct ρ).apply_symm_apply _
def rescaledSymbol (r:ℝ)(M:RealMat d×Γ→ℂ):RealMat d×Γ→ℂ:=M∘scaleProduct r

lemma boundedMulOp_productScale (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:PhysicalProductL2 Γ d):
    boundedMulOp M hM hC (productRawScale r⁻¹ (inv_pos.mpr hr) f)=
      productRawScale r⁻¹ (inv_pos.mpr hr) (boundedMulOp (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  let hri:=inv_pos.mpr hr
  let b:=boundedMulOp (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f
  apply Lp.ext
  filter_upwards [boundedMulOp_ae M hM hC (productRawScale r⁻¹ hri f),productRawScale_ae r⁻¹ hri f,
    productRawScale_ae r⁻¹ hri b,(scaleProduct_QMP (Γ:=Γ) (d:=d) hri).ae
      (boundedMulOp_ae (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f)] with z h1 h2 h3 h4
  change boundedMulOp M hM hC (productRawScale r⁻¹ hri f) z=productRawScale r⁻¹ hri b z
  rw [h1,h2,h3]
  change _=boundedMulOp (rescaledSymbol r M) _ _ f (scaleProduct r⁻¹ z)
  rw [h4]
  congr 2
  change z=(r•(r⁻¹•z.1),z.2)
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

/-- Actual covariance for all physical L² vectors and arbitrary measurable
bounded M, not merely a formal kernel. -/
theorem haarGeneralMul_narrow (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    haarGeneralMul ρ M hM hC (haarNarrow ρ r hr f)=
      haarNarrow ρ r hr (haarGeneralMul ρ (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  apply (actualHaarToProduct ρ).injective
  rw [haarGeneralMul_coords,haarNarrow_coords,haarNarrow_coords,haarGeneralMul_coords,
    map_smul,boundedMulOp_productScale r hr]

theorem haarLabelMul_narrow (r:ℝ)(hr:0<r)(m:Γ→ℂ){C:ℝ}(hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    haarLabelMul ρ m hm (haarNarrow ρ r hr f)=haarNarrow ρ r hr (haarLabelMul ρ m hm f):=
  haarGeneralMul_narrow ρ r hr (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) f

theorem haarGeneralMul_rescaled_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)(r:ℕ→ℝ)(hr:Tendsto r atTop (𝓝 0))(f:HaarHilbert (actualHaar ρ)):
    Tendsto (fun n=>haarGeneralMul ρ (rescaledSymbol (r n) M) (hM.comp (scaleProduct_measurable (r n))) (fun z=>hC _) f)
      atTop (𝓝 (haarLabelMul ρ (fun g=>M (0,g)) (fun g=>hC _) f)):=by
  have h:=actual_physical_symbol_dilation_limit M hM hMc hC0 hC r hr (actualHaarToProduct ρ f)
  exact (actualHaarToProduct ρ).symm.continuous.continuousAt.tendsto.comp h
end
end R407

end

/-! ## R407.ActualRestrictionTest -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- The actual bounded Fourier extension has the genuine dense common
physical L² and trace-p graph. This imposes precisely compatibility
with literal Haar multiplier multiplication, not a Schur estimate. -/
def IsActualFourierExtension (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p):Prop:=
  ∀q:FiniteCoreSimple (Γ:=Γ) D,
    (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis q),T (actualTraceSimpleCompletionMap D hD p q))
      ∈actualCommonHaarTrace D hD ρ e he hdis p

/-- The constant-label true ambient operator satisfies the actual
Fourier extension definition on the whole sparse common core. -/
theorem constant_actualFourierExtension (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound m p C):
    IsActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p m h):=by
  intro q
  have hp:(actualHaarCoreMap ρ D hD e he hdis q,actualTraceSimpleCompletionMap D hD p q)
      ∈actualCommonHaarTrace D hD ρ e he hdis p:=
    Submodule.le_topologicalClosure _ ⟨q,rfl⟩
  exact actualCommonHaarTrace_schur D hD ρ e he hdis p m hm h _ _ hp

/-- Actual true finite Schatten output estimate on the localized input
cell; the exact p-volume factors cancel, for any bounded physical
Fourier extension and any finite label set. -/
theorem actual_fourier_cell_test (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hE0:volume (D∩E)≠0)
    (F:Finset Γ)(A:Matrix F F ℂ):
    ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis
        (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A)))‖
      ≤‖T‖*finiteSchatten p A:=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis q)
  let t:=T (actualTraceSimpleCompletionMap D hD p q)
  have hpair:(f,t)∈actualCommonHaarTrace D hD ρ e he hdis p:=hT q
  change ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis f‖≤_
  rw [commonHaarTrace_localAverage D hD p E hE hEf F ρ hDX hU hdis e he hE0 f t hpair]
  apply (localTraceAverageL_bound D hD p E hE hEf F hE0 t).trans
  have ht:‖t‖≤‖T‖*(finiteSchatten p A*(volume (D∩E)).toReal^(1/p)):=by
    have h:=T.le_opNorm (actualTraceSimpleCompletionMap D hD p q)
    have hn:‖actualTraceSimpleCompletionMap D hD p q‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
      change ‖((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ) D hD p)‖=_
      rw [UniformSpace.Completion.norm_coe]
      exact indicatorMatrixCore_trace_norm D hD E hE hEf F p A
    rwa [hn] at h
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  let v:ℝ:=(volume (D∩E)).toReal
  calc
    _ ≤ v⁻¹^(1/p)*(‖T‖*(finiteSchatten p A*v^(1/p))):=mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (inv_nonneg.mpr hv.le) _)
    _=‖T‖*finiteSchatten p A:=by
      rw [Real.inv_rpow hv.le]
      have hvp:0<v^(1/p):=Real.rpow_pos_of_pos hv _
      field_simp
      change ‖T‖*finiteSchatten p A*v^(1/p)=v^(1/p)*‖T‖*finiteSchatten p A
      ring

end
end R407

end

/-! ## R407.ActualRestrictionLimit -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- Exact cancellation of the Haar L² narrowing and enlarged receiver
volume. The constant on the right is independent of r>0. -/
lemma narrowAverage_bound (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)
    (hE0:volume E≠0)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset Γ)
    (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    ‖localHaarAverageL D hD p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F ρ hDX hU hdis
      (haarNarrow ρ r hr f)‖
    ≤(‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖f‖:=by
  have hED':narrowCell r E⊆D:=narrowCell_subset D hr hED hHom
  have hI:D∩narrowCell r E=narrowCell r E:=inter_eq_right.mpr hED'
  have hpos:volume (D∩narrowCell r E)≠0:=by rw [hI];exact narrowCell_positive hr hE0
  apply (localHaarAverageL_bound D hD p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F ρ hDX hU hdis hpos (haarNarrow ρ r hr f)).trans
  rw [hI,narrowCell_measure hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),
    Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_inv,haarNarrow_norm]
  have hv:0<Real.sqrt (volume E).toReal:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hE0 hEf.ne)
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  apply le_of_eq
  field_simp <;> ring

/-- Exact rescaled averaged finite matrix tests converge to the desired
quotient Schur matrix, using physical covariance and strong L²
dominated convergence with completely canceled volumes. -/
theorem actual_restriction_cell_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)
    (hMc:∀g,Continuous fun x=>M (x,g)){C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)(hE0:volume E≠0)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (F:Finset Γ)(A:Matrix F F ℂ)(r:ℕ→ℝ)(hr:∀n,0<r n)(hrlim:Tendsto r atTop (𝓝 0)):
    Tendsto (fun n=>localHaarAverageL D hD p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F ρ hDX hU hdis
      (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))))
      atTop (𝓝 (matrixToSchattenL p F (finiteLabelSchur (fun g=>M (0,g)) F A))):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=actualHaarCoreMap ρ D hD e he hdis q
  let m:Γ→ℂ:=fun g=>M (0,g)
  let hm:∀g,‖m g‖≤C:=fun g=>hC (0,g)
  let z:=matrixToSchattenL p F (finiteLabelSchur m F A)
  let V (n:ℕ):=haarGeneralMul ρ (rescaledSymbol (r n) M)
    (hM.comp (scaleProduct_measurable (r n))) (fun x=>hC _) f
  let W:=haarLabelMul ρ m hm f
  let L (n:ℕ):=localHaarAverageL D hD p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
    (narrowCell_finite (hr n) hEf) F ρ hDX hU hdis
  have hvw:Tendsto V atTop (𝓝 W):=haarGeneralMul_rescaled_limit ρ M hM hMc hC0 hC r hrlim f
  have hV (n:ℕ):L n (haarNarrow ρ (r n) (hr n) (V n))=
      L n (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))) :=by
    congr 1
    rw [←haarGeneralMul_narrow ρ (r n) (hr n) M hM hC]
    congr 1
    exact haarNarrow_indicator D hD ρ e he hdis (r n) (hr n) E hE hEf hHom F A
  have hW(n:ℕ):L n (haarNarrow ρ (r n) (hr n) W)=z:=by
    unfold W m hm f q
    rw [←haarLabelMul_narrow,haarNarrow_indicator D hD ρ e he hdis (r n) (hr n) E hE hEf hHom F A,
      actualHaarCoreMap_schur,sparseSchur_indicatorMatrixCore]
    have hED':narrowCell (r n) E⊆D:=narrowCell_subset D (hr n) hED hHom
    have hpos:volume (D∩narrowCell (r n) E)≠0:=by rw [inter_eq_right.mpr hED'];exact narrowCell_positive (hr n) hE0
    exact localHaarAverage_indicatorMatrix D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F p ρ hDX hU hdis e he hpos _
  have herror(n:ℕ):‖L n (haarNarrow ρ (r n) (hr n) (V n))-z‖≤
      (‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖V n-W‖:=by
    rw [←hW n,←map_sub,←map_sub]
    exact narrowAverage_bound D hD ρ hDX hU hdis p E hE hEf hED hE0 hHom F (r n) (hr n) (V n-W)
  have hlimit:Tendsto (fun n=>L n (haarNarrow ρ (r n) (hr n) (V n))) atTop (𝓝 z):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh:=tendsto_iff_norm_sub_tendsto_zero.mp hvw
    have hc:=tendsto_const_nhds (f:=(atTop:Filter ℕ)) (x:=‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)
    have ht:=hc.mul hh
    rw [mul_zero] at ht
    exact squeeze_zero (fun n=>norm_nonneg _) herror ht
  exact hlimit.congr hV


include hDX hU in
/-- The actual restriction norm cannot exceed the ambient Fourier
multiplier norm. No general Fourier-to-Schur transference theorem is
assumed: this is a direct physical-dilation proof for the semidirect
product's actual group and genuine trace Lp space. -/
theorem actual_restriction_finiteLabelSchurBound (hDpos:0<volume D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T):
    finiteLabelSchurBound (fun g=>M (0,g)) p ‖T‖:=by
  intro F A
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  let r (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr (n:ℕ):0<r n:=by unfold r;positivity
  have hrlim:Tendsto r atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim:=actual_restriction_cell_limit D hD ρ hDX hU hdis e he p M hM hMc hC0 hC
    E hE hEfin hED hEpos.ne' hHom F A r hr hrlim
  have hnorm:=continuous_norm.continuousAt.tendsto.comp hlim
  have hbound:=le_of_tendsto hnorm (Filter.Eventually.of_forall (fun n=>by
    have hEn:D∩narrowCell (r n) E=narrowCell (r n) E:=inter_eq_right.mpr (narrowCell_subset D (hr n) hED hHom)
    have hEn0:volume (D∩narrowCell (r n) E)≠0:=by rw [hEn];exact narrowCell_positive (hr n) hEpos.ne'
    exact actual_fourier_cell_test D hD ρ hDX hU hdis e he p M hM hC T hT
      (narrowCell (r n) E) (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEfin) hEn0 F A))
  rw [matrixToSchattenL_norm] at hbound
  exact hbound

end
end R407

end

/-! ## R407.ActualAmplifiedBochner -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)] (m:Γ→ℂ)
variable (l:ℕ)[NeZero l]
local instance ampBochnerMeasurable : MeasurableSpace (AmpCyclic l) := ⊤
local instance ampBochnerSingleton : MeasurableSingletonClass (AmpCyclic l) := ⟨fun _=>trivial⟩
local instance ampBochnerTopology : TopologicalSpace (AmpCyclic l) := ⊥
local instance ampBochnerDiscrete : DiscreteTopology (AmpCyclic l) := ⟨rfl⟩
local instance ampBochnerBorel : BorelSpace (AmpCyclic l) := ⟨borel_eq_top_of_discrete.symm⟩

def amplifiedLabelSymbol : Γ×AmpCyclic l→ℂ:=fun z=>m z.1

/-- At every positive integer matrix level the actual unnormalized trace
completion in the genuine product-label Hilbert coordinates is isometric
to the corresponding full Bochner Schatten space. Finite cyclic labels
are just the literal permutation of `Fin l` already proved by
`ampCoordinateIso`, not an alteration of the trace or symbol. -/
def actualFullAmplifiedBochner :ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p
    ≃ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ×AmpCyclic l) p (orbitDomainMeasure D):=
  actualTraceBochnerEquiv (Γ:=Γ×AmpCyclic l) D hD p

/-- The fully extended trace operator at this actual amplification level. -/
def actualAmplifiedAmbient {C:ℝ}(h:finiteLabelSchurBound (amplifiedLabelSymbol m l) p C):
    ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p:=
  actualAmbientSchur D hD p (amplifiedLabelSymbol m l) h

theorem actualAmplifiedAmbient_norm_eq {C:ℝ}(h:finiteLabelSchurBound (amplifiedLabelSymbol m l) p C)
    (E:Set D)(hE:MeasurableSet E)(hE0:orbitDomainMeasure D E≠0)(hEf:orbitDomainMeasure D E≠∞):
    ‖actualAmplifiedAmbient D hD p m l h‖=‖completedSchur (amplifiedLabelSymbol m l) p h‖ :=
  actualAmbientSchur_norm_eq D hD p (amplifiedLabelSymbol m l) h E hE hE0 hEf

lemma amplifiedLabelSymbol_on_prod (t s:Γ)(i j:AmpCyclic l):
    amplifiedLabelSymbol m l ((t,i)*(s,j)⁻¹)=m (t*s⁻¹):=rfl

end
end R407

end

/-! ## R407.ActualAmplifiedHaarCore -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]

def ampEntry (i j:K)(z:Γ×Γ):(Γ×K)×(Γ×K):=((z.1,i),(z.2,j))
lemma ampEntry_injective (i j:K):Function.Injective (ampEntry (Γ:=Γ) i j):=by
  intro x y h
  exact Prod.ext (congrArg (fun z:(Γ×K)×(Γ×K)=>z.1.1) h) (congrArg (fun z:(Γ×K)×(Γ×K)=>z.2.1) h)

def ampCoreSlice (i j:K)(a:((Γ×K)×(Γ×K))→₀ℂ):Γ×Γ→₀ℂ:=
  Finsupp.comapDomain (ampEntry i j) a (ampEntry_injective i j).injOn
@[simp] lemma ampCoreSlice_apply (i j:K)(a:((Γ×K)×(Γ×K))→₀ℂ)(t s:Γ):
    ampCoreSlice i j a (t,s)=a ((t,i),(s,j)):=rfl
lemma ampCoreSlice_zero (i j:K):ampCoreSlice (Γ:=Γ) i j 0=0:=by ext ⟨t,s⟩;simp
lemma ampCoreSlice_add (i j:K)(a b:((Γ×K)×(Γ×K))→₀ℂ):
    ampCoreSlice i j (a+b)=ampCoreSlice i j a+ampCoreSlice i j b:=by ext ⟨t,s⟩;simp
lemma ampCoreSlice_smul (i j:K)(c:ℂ)(a:((Γ×K)×(Γ×K))→₀ℂ):
    ampCoreSlice i j (c•a)=c•ampCoreSlice i j a:=by ext ⟨t,s⟩;simp

def ampSimpleSlice (i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D):FiniteCoreSimple (Γ:=Γ) D:=by
  refine ⟨q.val.map (ampCoreSlice i j),?_⟩
  apply (measure_mono _).trans_lt q.property
  intro x hx hz
  apply hx
  change ampCoreSlice i j (q.val x)=0
  rw [hz,ampCoreSlice_zero]
@[simp] lemma ampSimpleSlice_apply (i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D)(x:D)(t s:Γ):
    (ampSimpleSlice D i j q).val x (t,s)=q.val x ((t,i),(s,j)):=rfl
lemma ampSimpleSlice_add (i j:K)(q r:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (q+r)=ampSimpleSlice D i j q+ampSimpleSlice D i j r:=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  simp
lemma ampSimpleSlice_smul (i j:K)(c:ℂ)(q:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (c•q)=c•ampSimpleSlice D i j q:=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  simp
lemma ampSimpleSlice_schur (m:Γ→ℂ)(i j:K)(q:FiniteCoreSimple (Γ:=Γ×K) D):
    ampSimpleSlice D i j (sparseSchurSimple D (fun z:Γ×K=>m z.1) q)=sparseSchurSimple D m (ampSimpleSlice D i j q):=by
  apply Subtype.ext
  ext x a
  rcases a with ⟨t,s⟩
  change m (t*s⁻¹)*q.val x ((t,i),(s,j))=m (t*s⁻¹)*q.val x ((t,i),(s,j))
  rfl

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

abbrev AmpPhysicalHaar (K:Type*) [Fintype K]:Type _:=K→K→HaarHilbert (actualHaar ρ)
/-- Physical Hilbert coefficient array for the true matrix amplification.
The finite index is a matrix row/column, NOT a new group acting on V. -/
def ampHaarCoreMap :FiniteCoreSimple (Γ:=Γ×K) D→ₗ[ℂ]AmpPhysicalHaar ρ K where
  toFun q i j:=actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q)
  map_add' q r:=by funext i j;rw [ampSimpleSlice_add,map_add];rfl
  map_smul' c q:=by funext i j;rw [ampSimpleSlice_smul,map_smul];rfl

def ampPhysicalMul (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C):
    AmpPhysicalHaar ρ K→L[ℂ]AmpPhysicalHaar ρ K where
  toLinearMap:={
    toFun:=fun f i j=>haarGeneralMul ρ M hM hC (f i j)
    map_add':=by intro f g;funext i j;change _=haarGeneralMul ρ M hM hC (f i j)+haarGeneralMul ρ M hM hC (g i j);exact map_add _ _ _
    map_smul':=by intro c f;funext i j;change haarGeneralMul ρ M hM hC (c•f i j)=c•haarGeneralMul ρ M hM hC (f i j);exact (haarGeneralMul ρ M hM hC).map_smul c (f i j) }
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (haarGeneralMul ρ M hM hC).continuous.comp ((continuous_apply j).comp (continuous_apply i))

variable (p:ℝ)[Fact (1≤p)]
def ampActualHaarTracePair:FiniteCoreSimple (Γ:=Γ×K) D→ₗ[ℂ](AmpPhysicalHaar ρ K×ActualTraceLpCompletion (Γ:=Γ×K) D hD p):=
  (ampHaarCoreMap D hD ρ hdis e he).prod (actualTraceSimpleCompletionMap D hD p)
def ampActualCommonGraph:Submodule ℂ (AmpPhysicalHaar ρ K×ActualTraceLpCompletion (Γ:=Γ×K) D hD p):=
  (LinearMap.range (ampActualHaarTracePair D hD ρ hdis e he p)).topologicalClosure

def IsAmpActualFourierExtension (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p):Prop:=
  ∀q:FiniteCoreSimple (Γ:=Γ×K) D,
    (ampPhysicalMul (K:=K) ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he q),
      T (actualTraceSimpleCompletionMap D hD p q))∈ampActualCommonGraph D hD ρ hdis e he p

/-- At every genuine finite matrix level the ambient constant-label
operator is exactly the entrywise physical Fourier extension on the
full common sparse matrix core. -/
theorem amp_constant_actualFourierExtension (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound (fun z:Γ×K=>m z.1) p C):
    IsAmpActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p (fun z:Γ×K=>m z.1) h):=by
  intro q
  apply Submodule.le_topologicalClosure
  refine ⟨sparseSchurSimple D (fun z:Γ×K=>m z.1) q,?_⟩
  apply Prod.ext
  · funext i j
    change actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j (sparseSchurSimple D (fun z:Γ×K=>m z.1) q))=
      haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q))
    rw [ampSimpleSlice_schur,actualHaarCoreMap_schur]
  · exact (actualAmbientSchur_on_simple D hD p (fun z:Γ×K=>m z.1) h q).symm

end
end R407

end
