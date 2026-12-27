module

public import R407.ActualAmplifiedAverage

/-! ## R407.ActualAmplifiedNarrow -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

def ampNarrow (r:ℝ)(hr:0<r):AmpPhysicalHaar ρ K→L[ℂ]AmpPhysicalHaar ρ K where
  toLinearMap:={
    toFun:=fun f i j=>haarNarrow ρ r hr (f i j)
    map_add':=by intro f g;funext i j;change _=haarNarrow ρ r hr (f i j)+haarNarrow ρ r hr (g i j);exact map_add _ _ _
    map_smul':=by intro c f;funext i j;change haarNarrow ρ r hr (c•f i j)=c•haarNarrow ρ r hr (f i j);exact (haarNarrow ρ r hr).map_smul c (f i j)}
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (haarNarrow ρ r hr).continuous.comp ((continuous_apply j).comp (continuous_apply i))
lemma ampNarrow_norm_bound (r:ℝ)(hr:0<r)(f:AmpPhysicalHaar ρ K):
    ‖ampNarrow ρ r hr f‖ ≤(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by
  have hpos:0≤(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by positivity
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hpos).mpr
  intro j
  change ‖haarNarrow ρ r hr (f i j)‖≤_
  rw [haarNarrow_norm]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) (by positivity)

theorem ampPhysicalMul_narrow (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:AmpPhysicalHaar ρ K):
    ampPhysicalMul ρ M hM hC (ampNarrow ρ r hr f)=
      ampNarrow ρ r hr (ampPhysicalMul ρ (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  funext i j
  exact haarGeneralMul_narrow ρ r hr M hM hC (f i j)

theorem ampPhysicalMul_rescaled_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)(r:ℕ→ℝ)(hr:Tendsto r atTop (𝓝 0))(f:AmpPhysicalHaar ρ K):
    Tendsto (fun n=>ampPhysicalMul ρ (rescaledSymbol (r n) M) (hM.comp (scaleProduct_measurable (r n))) (fun z=>hC _) f)
      atTop (𝓝 (ampPhysicalMul ρ (fun z=>M (0,z.2)) ((measurable_of_countable (fun g=>M (0,g))).comp measurable_snd)
          (fun z=>hC (0,z.2)) f)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact haarGeneralMul_rescaled_limit ρ M hM hMc hC0 hC r hr (f i j)

variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset (Γ×K))
/-- Matrix amplification indicator test narrows entry by entry in the
genuine Haar space. The sparse labels stay unchanged. -/
theorem ampNarrow_indicator (r:ℝ)(hr:0<r)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(A:Matrix F F ℂ):
    ampNarrow ρ r hr (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A))=
      ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A):=by
  funext i j
  let q:=ampSimpleSlice D i j (indicatorMatrixCore D hD E hE hEf F A)
  let q':=ampSimpleSlice D i j (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A)
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  change haarNarrow ρ r hr f=actualHaarCoreVector ρ D hD e he hdis q'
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
  rw [ampSimpleSlice_apply,ampSimpleSlice_apply,indicatorMatrixCore_apply,indicatorMatrixCore_apply,narrowCell_mem hr E x]

variable (p:ℝ)[Fact (1≤p)]
theorem ampHaarAverage_indicatorMatrix (hE0:volume (D∩E)≠0)(A:Matrix F F ℂ):
    ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F
      (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A))=matrixToSchattenL p F A:=by
  change matrixToSchattenL p F (ampHaarAverageMatrix D hD ρ hDX hU hdis E hE hEf F
    (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A)))=_
  congr 1
  ext i j
  unfold ampHaarAverageMatrix
  change ((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf i.val.1 j.val.1⁻¹,
    actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis
      (ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)))⟫_ℂ=A i j
  rw [coreSimple_Haar_cell_inner D hD ρ hDX hU hdis e he]
  have hInt:(∫x in ((↑):D→RealMat d)⁻¹' E,(ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)).val x (i.val.1,j.val.1)∂orbitDomainMeasure D)=
      ∫x in ((↑):D→RealMat d)⁻¹' E,A i j ∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    have hx':x.val∈E:=hx
    change (ampSimpleSlice D i.val.2 j.val.2 (indicatorMatrixCore D hD E hE hEf F A)).val x (i.val.1,j.val.1)=A i j
    rw [ampSimpleSlice_apply,indicatorMatrixCore_apply,if_pos hx']
    exact matrixToCore_on F A i j
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  have hz:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hc:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hz.ne'
  rw [RCLike.real_smul_eq_coe_mul,←mul_assoc]
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*A i j=A i j
  rw [inv_mul_cancel₀ hc,one_mul]

end
end R407

end

/-! ## R407.ActualAmplifiedRestriction -/

@[expose] public section
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

variable (p:ℝ)[Fact (1≤p)]

/-- Actual true finite Schatten output estimate on the localized input
cell; the exact p-volume factors cancel, for any bounded physical
Fourier extension and any finite label set. -/
theorem amp_actual_fourier_cell_test (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hE0:volume (D∩E)≠0)
    (F:Finset (Γ×K))(A:Matrix F F ℂ):
    ‖ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F
        (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A)))‖
      ≤‖T‖*finiteSchatten p A:=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he q)
  let t:=T (actualTraceSimpleCompletionMap D hD p q)
  have hpair:(f,t)∈ampActualCommonGraph D hD ρ hdis e he p:=hT q
  change ‖ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F f‖≤_
  rw [ampCommonGraph_localAverage D hD ρ hDX hU hdis e he p E hE hEf F hE0 f t hpair]
  apply (localTraceAverageL_bound D hD p E hE hEf F hE0 t).trans
  have ht:‖t‖≤‖T‖*(finiteSchatten p A*(volume (D∩E)).toReal^(1/p)):=by
    have h:=T.le_opNorm (actualTraceSimpleCompletionMap D hD p q)
    have hn:‖actualTraceSimpleCompletionMap D hD p q‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
      change ‖((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ×K) D hD p)‖=_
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

/-- Exact cancellation of the Haar L² narrowing and enlarged receiver
volume. The constant on the right is independent of r>0. -/
lemma ampNarrowAverage_bound (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)
    (hE0:volume E≠0)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset (Γ×K))
    (r:ℝ)(hr:0<r)(f:AmpPhysicalHaar ρ K):
    ‖ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F
      (ampNarrow ρ r hr f)‖
    ≤(‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖f‖:=by
  have hED':narrowCell r E⊆D:=narrowCell_subset D hr hED hHom
  have hI:D∩narrowCell r E=narrowCell r E:=inter_eq_right.mpr hED'
  have hpos:volume (D∩narrowCell r E)≠0:=by rw [hI];exact narrowCell_positive hr hE0
  apply (ampHaarAverageL_bound D hD ρ hDX hU hdis p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F hpos (ampNarrow ρ r hr f)).trans
  rw [hI,narrowCell_measure hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),
    Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_inv]
  apply (mul_le_mul_of_nonneg_left (ampNarrow_norm_bound ρ r hr f) (by positivity)).trans
  have hv:0<Real.sqrt (volume E).toReal:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hE0 hEf.ne)
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  apply le_of_eq
  field_simp <;> ring

/-- Exact rescaled averaged finite matrix tests converge to the desired
quotient Schur matrix, using physical covariance and strong L²
dominated convergence with completely canceled volumes. -/
theorem amp_actual_restriction_cell_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)
    (hMc:∀g,Continuous fun x=>M (x,g)){C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)(hE0:volume E≠0)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (F:Finset (Γ×K))(A:Matrix F F ℂ)(r:ℕ→ℝ)(hr:∀n,0<r n)(hrlim:Tendsto r atTop (𝓝 0)):
    Tendsto (fun n=>ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F
      (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))))
      atTop (𝓝 (matrixToSchattenL p F (finiteLabelSchur (fun g:Γ×K=>M (0,g.1)) F A))):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=ampHaarCoreMap D hD ρ hdis e he q
  let m:Γ→ℂ:=fun g=>M (0,g)
  let hm:∀g,‖m g‖≤C:=fun g=>hC (0,g)
  let z:=matrixToSchattenL p F (finiteLabelSchur (fun g:Γ×K=>m g.1) F A)
  let V (n:ℕ):=ampPhysicalMul ρ (rescaledSymbol (r n) M)
    (hM.comp (scaleProduct_measurable (r n))) (fun x=>hC _) f
  let W:=ampPhysicalMul ρ (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) f
  let L (n:ℕ):=ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
    (narrowCell_finite (hr n) hEf) F
  have hvw:Tendsto V atTop (𝓝 W):=ampPhysicalMul_rescaled_limit ρ M hM hMc hC0 hC r hrlim f
  have hV (n:ℕ):L n (ampNarrow ρ (r n) (hr n) (V n))=
      L n (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))) :=by
    congr 1
    rw [←ampPhysicalMul_narrow ρ (r n) (hr n) M hM hC]
    congr 1
    exact ampNarrow_indicator D hD ρ hdis e he E hE hEf F (r n) (hr n) hHom A
  have hW(n:ℕ):L n (ampNarrow ρ (r n) (hr n) W)=z:=by
    have hn:ampNarrow ρ (r n) (hr n) W=ampPhysicalMul ρ (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) (ampNarrow ρ (r n) (hr n) f):=by
      funext i j
      exact (haarLabelMul_narrow ρ (r n) (hr n) m hm (f i j)).symm
    rw [hn]
    unfold f q
    rw [ampNarrow_indicator D hD ρ hdis e he E hE hEf F (r n) (hr n) hHom A]
    have hs (q:FiniteCoreSimple (Γ:=Γ×K) D):ampPhysicalMul ρ (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) (ampHaarCoreMap D hD ρ hdis e he q)=
        ampHaarCoreMap D hD ρ hdis e he (sparseSchurSimple D (fun g:Γ×K=>m g.1) q):=by
      funext i j
      change haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q))=
        actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j (sparseSchurSimple D (fun g:Γ×K=>m g.1) q))
      rw [ampSimpleSlice_schur,actualHaarCoreMap_schur]
    rw [hs,sparseSchur_indicatorMatrixCore]
    have hED':narrowCell (r n) E⊆D:=narrowCell_subset D (hr n) hED hHom
    have hpos:volume (D∩narrowCell (r n) E)≠0:=by rw [inter_eq_right.mpr hED'];exact narrowCell_positive (hr n) hE0
    exact ampHaarAverage_indicatorMatrix D hD ρ hDX hU hdis e he (narrowCell (r n) E)
      (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEf) F p hpos _
  have herror(n:ℕ):‖L n (ampNarrow ρ (r n) (hr n) (V n))-z‖≤
      (‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖V n-W‖:=by
    rw [←hW n,←map_sub,←map_sub]
    exact ampNarrowAverage_bound D hD ρ hDX hU hdis p E hE hEf hED hE0 hHom F (r n) (hr n) (V n-W)
  have hlimit:Tendsto (fun n=>L n (ampNarrow ρ (r n) (hr n) (V n))) atTop (𝓝 z):=by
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
theorem amp_actual_restriction_finiteLabelSchurBound (hDpos:0<volume D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T):
    finiteLabelSchurBound (fun g:Γ×K=>M (0,g.1)) p ‖T‖:=by
  intro F A
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  let r (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr (n:ℕ):0<r n:=by unfold r;positivity
  have hrlim:Tendsto r atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim:=amp_actual_restriction_cell_limit D hD ρ hDX hU hdis e he p M hM hMc hC0 hC
    E hE hEfin hED hEpos.ne' hHom F A r hr hrlim
  have hnorm:=continuous_norm.continuousAt.tendsto.comp hlim
  have hbound:=le_of_tendsto hnorm (Filter.Eventually.of_forall (fun n=>by
    have hEn:D∩narrowCell (r n) E=narrowCell (r n) E:=inter_eq_right.mpr (narrowCell_subset D (hr n) hED hHom)
    have hEn0:volume (D∩narrowCell (r n) E)≠0:=by rw [hEn];exact narrowCell_positive (hr n) hEpos.ne'
    exact amp_actual_fourier_cell_test D hD ρ hDX hU hdis e he p M hM hC T hT
      (narrowCell (r n) E) (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEfin) hEn0 F A))
  rw [matrixToSchattenL_norm] at hbound
  exact hbound

end
end R407

end

/-! ## R407.ActualCbNorm -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]
local instance (k:ℕ):MeasurableSpace (AmpCyclic k):=⊤
local instance (k:ℕ):MeasurableSingletonClass (AmpCyclic k):=⟨fun _=>trivial⟩
local instance (k:ℕ):TopologicalSpace (AmpCyclic k):=⊥
local instance (k:ℕ):DiscreteTopology (AmpCyclic k):=⟨rfl⟩
local instance (k:ℕ):BorelSpace (AmpCyclic k):=⟨borel_eq_top_of_discrete.symm⟩

/-- The true all finite amplified Schatten operator bound. Including
the ordinary level explicitly avoids vacuity. -/
def actualSchurCbBudget (m:Γ→ℂ)(B:ℝ):Prop:=
  0≤B ∧ finiteLabelSchurBound m p B ∧
  ∀(k:ℕ)[NeZero k],finiteLabelSchurBound (fun z:Γ×AmpCyclic k=>m z.1) p B

/-- Actual cb ambient Fourier extension budget at every finite matrix
level, on the true trace completions. The multiplier acts on each real
Haar physical matrix entry, not on a proxy. -/
def actualFourierCbBudget (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)(B:ℝ):Prop:=
  0≤B ∧
  (∃ T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p,
    IsActualFourierExtension D hD ρ hdis e he p M hM hC T ∧ ‖T‖≤B) ∧
  ∀(k:ℕ)[NeZero k],∃ T:ActualTraceLpCompletion (Γ:=Γ×AmpCyclic k) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×AmpCyclic k) D hD p,
    IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T ∧ ‖T‖≤B

include hD in
lemma positive_orbitDomain_cell (hDpos:0<volume D):
    ∃ E:Set D,MeasurableSet E ∧ orbitDomainMeasure D E≠0 ∧ orbitDomainMeasure D E≠∞:=by
  obtain ⟨E,hE,hED,hpos,hfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  refine ⟨((↑):D→RealMat d)⁻¹' E,measurable_subtype_coe hE,?_,?_⟩
  · rw [orbitDomain_preimage_measure D hD E,inter_eq_right.mpr hED]
    exact hpos.ne'
  · rw [orbitDomain_preimage_measure D hD E,inter_eq_right.mpr hED]
    exact hfin.ne

/-- True ordinary constant-label ambient operator norm equality and
its genuine common Fourier action (all sparse inputs, then closure). -/
theorem actual_constant_extension_norm (hDpos:0<volume D)(m:Γ→ℂ){C C':ℝ}
    (hm:∀g,‖m g‖≤C')(h:finiteLabelSchurBound m p C):
    IsActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p m h) ∧
    ‖actualAmbientSchur D hD p m h‖=‖completedSchur m p h‖:=by
  refine ⟨constant_actualFourierExtension D hD ρ hdis e he p m hm h,?_⟩
  obtain ⟨E,hE,hE0,hEf⟩:=positive_orbitDomain_cell D hD hDpos
  exact actualAmbientSchur_norm_eq D hD p m h E hE hE0 hEf

theorem actualSchurCbBudget_ambient (hDpos:0<volume D)(m:Γ→ℂ){C B:ℝ}
    (hm:∀g,‖m g‖≤C)(h:actualSchurCbBudget p m B):
    actualFourierCbBudget D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) B:=by
  obtain ⟨E,hE,hE0,hEf⟩:=positive_orbitDomain_cell D hD hDpos
  refine ⟨h.1,⟨actualAmbientSchur D hD p m h.2.1,constant_actualFourierExtension D hD ρ hdis e he p m hm h.2.1,?_⟩,?_⟩
  · rw [actualAmbientSchur_norm_eq D hD p m h.2.1 E hE hE0 hEf]
    exact completedSchur_norm_le m p h.1 h.2.1
  · intro k hK
    letI:=hK
    let mK:Γ×AmpCyclic k→ℂ:=fun z=>m z.1
    have hb:=h.2.2 k
    refine ⟨actualAmbientSchur D hD p mK hb,amp_constant_actualFourierExtension D hD ρ hdis e he p m hm hb,?_⟩
    rw [actualAmbientSchur_norm_eq D hD p mK hb E hE hE0 hEf]
    exact completedSchur_norm_le mK p h.1 hb

include hDX hU in
theorem actualFourierCbBudget_restrict (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g)){C B:ℝ}
    (hC0:0≤C)(hC:∀z,‖M z‖≤C)(h:actualFourierCbBudget D hD ρ hdis e he p M hM hC B):
    actualSchurCbBudget p (fun g=>M (0,g)) B:=by
  refine ⟨h.1,?_,?_⟩
  · obtain ⟨T,hT,hB⟩:=h.2.1
    have hSchur:=actual_restriction_finiteLabelSchurBound D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC T hT
    intro F A
    exact (hSchur F A).trans (mul_le_mul_of_nonneg_right hB (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))
  · intro k hK
    letI:=hK
    obtain ⟨T,hT,hB⟩:=h.2.2 k
    have hSchur:=amp_actual_restriction_finiteLabelSchurBound D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC T hT
    intro F A
    exact (hSchur F A).trans (mul_le_mul_of_nonneg_right hB (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))

/-- Actual completely bounded quotient norm expressed as the infimum of
the exact uniform operator budget sets; their equality is proved below. -/
def actualSchurCbNorm (m:Γ→ℂ):ℝ:=sInf {B|actualSchurCbBudget p m B}
def actualQuotientBudgets (m:Γ→ℂ):Set ℝ:=
  {B|∃ (M:RealMat d×Γ→ℂ)(hM:Measurable M), (∀g,Continuous fun x=>M (x,g)) ∧
    (∀g,M (0,g)=m g) ∧ ∃(C:ℝ)(hC0:0≤C)(hC:∀z,‖M z‖≤C),
      actualFourierCbBudget D hD ρ hdis e he p M hM hC B}

include hDX hU in
/-- Literal exact completely bounded restriction image at every finite
operator budget, and the infimum of extension norms is attained by the
constant extension. This is stronger than just an equality of infima. -/
theorem actual_quotient_budget_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C):
    actualQuotientBudgets D hD ρ hdis e he p m={B|actualSchurCbBudget p m B}:=by
  ext B
  constructor
  · rintro ⟨M,hM,hMc,hMm,C',hC'0,hC',h⟩
    have hh:=actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC'0 hC' h
    have heq:(fun g=>M (0,g))=m:=funext hMm
    rwa [heq] at hh
  · intro h
    refine ⟨fun z=>m z.2,(measurable_of_countable m).comp measurable_snd,fun g=>by change Continuous (fun _:RealMat d=>m g);exact continuous_const,fun g=>rfl,C,hC0,fun z=>hm z.2,?_⟩
    exact actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm h

include hDX hU in
theorem actual_quotient_norm_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C):
    sInf (actualQuotientBudgets D hD ρ hdis e he p m)=actualSchurCbNorm p m:=by
  rw [actual_quotient_budget_eq D hD ρ hDX hU hdis e he p hDpos hHom m hC0 hm]
  rfl

end
end R407

end

/-! ## R407.ActualCbLabelEquiv -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ]

lemma finiteSchatten_decEq_canonical {I:Type*}[Fintype I](dec:DecidableEq I)(p:ℝ)(A:Matrix I I ℂ):
    @finiteSchatten I _ dec p A=@finiteSchatten I _ (Classical.decEq I) p A:=by
  rw [Subsingleton.elim dec (Classical.decEq I)]

/-- Zero-extension preserves the true Schur action provided the finite
label map intertwines the scalar matrix-entry symbol. -/
lemma schur_zero_extend {I J:Type*}[Fintype I][Fintype J](e:J↪I)(w:I→I→ℂ)(v:J→J→ℂ)
    (h:∀i j,v i j=w (e i) (e j))(A:Matrix J J ℂ):
    (fun i j=>w i j*matrixZeroExtend e A i j:Matrix I I ℂ)=
      matrixZeroExtend e (fun i j=>v i j*A i j:Matrix J J ℂ):=by
  ext i j
  by_cases hi:i∈Set.range e
  · obtain ⟨i',rfl⟩:=hi
    by_cases hj:j∈Set.range e
    · obtain ⟨j',rfl⟩:=hj
      rw [matrixZeroExtend_on,matrixZeroExtend_on,h]
    · rw [matrixZeroExtend_off_col _ _ _ _ hj,matrixZeroExtend_off_col _ _ _ _ hj,mul_zero]
  · rw [matrixZeroExtend_off_row _ _ _ _ hi,matrixZeroExtend_off_row _ _ _ _ hi,mul_zero]

/-- All finite matrix tests with repeated first group labels are exactly
controlled by the original rectangular-index paper amplification bound. -/
theorem rectangular_cb_to_product_labels (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A)
    (K:Type*)[Group K][Fintype K]:
    finiteLabelSchurBound (fun z:Γ×K=>m z.1) p B:=by
  intro F A
  let L:Finset Γ:=F.image Prod.fst
  let eL:=Fintype.equivFin L
  let eK:=Fintype.equivFin K
  let ι:Fin (Fintype.card L)↪Γ:=eL.symm.toEmbedding.trans (Function.Embedding.subtype (fun g=>g∈L))
  let w:F→Fin (Fintype.card L)×Fin (Fintype.card K):=fun i=>(eL ⟨i.val.1,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩,eK i.val.2)
  have hw:Function.Injective w:=by
    intro i j hh
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (eL.injective (congrArg Prod.fst hh))
    · exact eK.injective (congrArg Prod.snd hh)
  let e:F↪Fin (Fintype.card L)×Fin (Fintype.card K):=⟨w,hw⟩
  have he (i:F):ι (e i).1=i.val.1:=by change (eL.symm (eL _)).val=_;rw [eL.symm_apply_apply]
  have hE:schurAmplify m ι (matrixZeroExtend e A)=matrixZeroExtend e (finiteLabelSchur (fun z:Γ×K=>m z.1) F A):=by
    apply schur_zero_extend
    intro i j
    change m (i.val.1*j.val.1⁻¹)=m (ι (e i).1*(ι (e j).1)⁻¹)
    rw [he,he]
  have hb:=h _ _ ι (matrixZeroExtend e A)
  rw [hE] at hb
  simp only [finiteSchatten_decEq_canonical] at hb ⊢
  rw [finiteSchatten_zero_extend e _ hp,finiteSchatten_zero_extend e _ hp] at hb
  exact hb

/-- Reverse zero-extension: all product-label tests at the cyclic
matrix index of size k>0 imply every ordinary rectangular k-amplified
test of the original paper. -/
theorem product_labels_to_rectangular_cb (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:∀(k:ℕ)[NeZero k],finiteLabelSchurBound (fun z:Γ×AmpCyclic k=>m z.1) p B):
    ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A:=by
  intro n k ι A
  by_cases hk:k=0
  · subst k
    have hA:A=0:=Subsingleton.elim _ _
    have hB:schurAmplify m ι A=0:=Subsingleton.elim _ _
    rw [hB,hA,finiteSchatten_zero hp,mul_zero]
  · letI:NeZero k:=⟨hk⟩
    let j:Fin n×Fin k↪Γ×AmpCyclic k:=ι.prodMap (ampCyclicEquiv (l:=k)).toEmbedding
    let F:Finset (Γ×AmpCyclic k):=Finset.univ.map j
    let e:Fin n×Fin k↪F:={
      toFun:=fun i=>⟨j i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      inj':=fun i j' heq=>j.injective (congrArg Subtype.val heq)}
    have hE:finiteLabelSchur (fun z:Γ×AmpCyclic k=>m z.1) F (matrixZeroExtend e A)=
      matrixZeroExtend e (schurAmplify m ι A):=by
      apply schur_zero_extend
      intro i j'
      rfl
    have hb:=h k F (matrixZeroExtend e A)
    rw [hE] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend e _ hp,finiteSchatten_zero_extend e _ hp] at hb
    exact hb

theorem finiteLabelSchurBound_symbol (m:Γ→ℂ){p B:ℝ}(hp:0<p)
    (h:finiteLabelSchurBound m p B):∀g,‖m g‖≤B:=by
  intro g
  let F:Finset Γ:={g,1}
  let t:F:=⟨g,by simp [F]⟩
  let s:F:=⟨1,by simp [F]⟩
  let A:Matrix F F ℂ:=fun i j=>if i=t∧j=s then 1 else 0
  have hA:A≠0:=by
    intro hzero
    have h1:=congrArg (fun X:Matrix F F ℂ=>X t s) hzero
    simp [A] at h1
  have hpos:0<finiteSchatten p A:=lt_of_le_of_ne (finiteSchatten_nonneg p A)
    (fun hzero=>hA ((finiteSchatten_definite A hp).mp hzero.symm))
  have he:finiteLabelSchur m F A=m g•A:=by
    ext i j
    by_cases hij:i=t∧j=s
    · rcases hij with ⟨rfl,rfl⟩
      simp [finiteLabelSchur,A,t,s]
    · simp [finiteLabelSchur,A,hij]
  have hb:=h F A
  rw [he,finiteSchatten_smul _ _ hp] at hb
  exact le_of_mul_le_mul_right hb hpos

end
end R407

end

/-! ## R407.ActualAverageSeparation -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

/-- Identity of the actual local averaged matrix on a cell where the
simple operator has constant matrix coefficients. -/
lemma localTraceAverageMatrix_simple_cell (q:FiniteCoreSimple (Γ:=Γ) D)
    (a:q.val.range)(hpos:volume (coreSimpleCell D q.val a)≠0)(F:Finset Γ):
    localTraceAverageMatrix D hD p (coreSimpleCell D q.val a) (coreSimpleCell_measurable D hD q.val a)
      (coreSimpleCell_finite D hD q.val q.property a) F (coreSimpleTraceMap D hD p q)=matrixOnLabels a.val F:=by
  let E:=coreSimpleCell D q.val a
  let hE:=coreSimpleCell_measurable D hD q.val a
  let hEf:=coreSimpleCell_finite D hD q.val q.property a
  let T:=coreSimpleOp D hD q.val
  have hI:D∩E=E:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
  ext i j
  change ⟪normalizedOrbitLocalBasis D hD E hE hEf i.val,T (normalizedOrbitLocalBasis D hD E hE hEf j.val)⟫_ℂ=a.val (i.val,j.val)
  unfold normalizedOrbitLocalBasis
  rw [ContinuousLinearMap.map_smul,inner_smul_left,inner_smul_right,coreSimple_row_inner]
  have hInt:(∫x in ((↑):D→RealMat d)⁻¹' E,q.val x (i.val,j.val)∂orbitDomainMeasure D)=
    ∫x in ((↑):D→RealMat d)⁻¹' E,a.val (i.val,j.val)∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    change q.val x (i.val,j.val)=a.val (i.val,j.val)
    rw [(coreSimpleCell_mem D q.val a x).mp hx |>.1]
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  let v:=Real.sqrt (volume (D∩E)).toReal
  have hpos':volume (D∩E)≠0:=by rwa [hI]
  have hv0:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hpos' ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<v:=Real.sqrt_pos.mpr hv0
  have hv2:v^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv0.le
  change (starRingEnd ℂ ((v:ℂ)⁻¹))*((v:ℂ)⁻¹*((volume (D∩E)).toReal•a.val (i.val,j.val)))=_
  rw [show starRingEnd ℂ ((v:ℂ)⁻¹)=((v:ℂ)⁻¹) by simp [Complex.star_def],RCLike.real_smul_eq_coe_mul,←mul_assoc,←mul_assoc]
  have hc:(v:ℂ)⁻¹*(v:ℂ)⁻¹=((volume (D∩E)).toReal:ℂ)⁻¹:=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←hv2,pow_two,mul_inv]
  rw [hc]
  have hn:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv0.ne'
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*a.val (i.val,j.val)=_
  rw [inv_mul_cancel₀ hn,one_mul]

/-- Every simple-support partition has a continuous finite-cell average
operator, a true trace-p conditional averaging budget. Null cells are
set to zero and never invoke undefined inverse volume. -/
def partitionCellAvg (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)(a:q.val.range):
    ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualSchattenCompletion Γ p:=
  if h:volume (D∩coreSimpleCell D q.val a)≠0 then
    localTraceAverageL D hD p (coreSimpleCell D q.val a) (coreSimpleCell_measurable D hD q.val a)
      (coreSimpleCell_finite D hD q.val q.property a) F h else 0

def partitionAvgMoment (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD p):ℝ≥0∞:=
  ∑ a:q.val.range,volume (coreSimpleCell D q.val a)*ENNReal.ofReal (‖partitionCellAvg D hD p q F a X‖^p)

lemma partitionAvgMoment_continuous (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ):
    Continuous (partitionAvgMoment D hD p q F):=by
  unfold partitionAvgMoment
  apply continuous_finsetSum
  intro a ha
  exact (ENNReal.continuous_const_mul (coreSimpleCell_finite D hD q.val q.property a).ne).comp (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith [(Fact.out:(1:ℝ)≤p)])).comp (partitionCellAvg D hD p q F a).continuous.norm))

theorem partitionAvgMoment_budget (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    partitionAvgMoment D hD p q F X≤ENNReal.ofReal (‖X‖^p):=by
  refine UniformSpace.Completion.induction_on X ?_ ?_
  · exact isClosed_le (partitionAvgMoment_continuous D hD p q F)
      (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith [(Fact.out:(1:ℝ)≤p)])).comp continuous_norm))
  · intro x
    let S (a:q.val.range):localizedE d:=⟨coreSimpleCell D q.val a,coreSimpleCell_measurable D hD q.val a,coreSimpleCell_finite D hD q.val q.property a⟩
    let A (a:q.val.range):Matrix F F ℂ:=localTraceAverageMatrix D hD p (S a).val (S a).property.1 (S a).property.2 F x
    have hb:=partitionAverage_trace_budget D hD (Function.Embedding.subtype (fun x=>x∈F)) Finset.univ S
      (coreSimpleCell_disjoint D q.val) (coreSimpleCell_sub D q.val) x.val x.property.1 A
      (fun a _ _=>rfl) (Fact.out:(1:ℝ)≤p)
    have hEq:partitionAvgMoment D hD p q F (x:ActualTraceLpCompletion (Γ:=Γ) D hD p)=
      ∑a:q.val.range,volume (S a).val*ENNReal.ofReal ((finiteSchatten p (A a))^p):=by
      unfold partitionAvgMoment
      apply Finset.sum_congr rfl
      intro a ha
      have hI:D∩(S a).val=(S a).val:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
      by_cases hz:volume (S a).val=0
      · simp [S] at hz
        simp [S,hz]
      · have hp':volume (D∩coreSimpleCell D q.val a)≠0:=by rw [hI];exact hz
        unfold partitionCellAvg
        rw [dif_pos hp',localTraceAverageL_on_core]
        change _*ENNReal.ofReal (‖matrixToSchattenL p F (A a)‖^p)=_
        rw [matrixToSchattenL_norm]
    rw [hEq,UniformSpace.Completion.norm_coe]
    change _≤ENNReal.ofReal ((actualTracePNorm D hD p x.val)^p)
    rw [actualTracePNorm_pow D hD (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)),ENNReal.ofReal_toReal x.property.2]
    exact hb

theorem partitionAvgMoment_recovers (q:FiniteCoreSimple (Γ:=Γ) D):
    partitionAvgMoment D hD p q (coreFieldLabels D q.val) (actualTraceSimpleCompletionMap D hD p q)=
      ENNReal.ofReal (‖actualTraceSimpleCompletionMap D hD p q‖^p):=by
  let F:=coreFieldLabels D q.val
  let x:=coreSimpleTraceMap D hD p q
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  change partitionAvgMoment D hD p q F (x:ActualTraceLpCompletion (Γ:=Γ) D hD p)=ENNReal.ofReal (‖(x:ActualTraceLpCompletion (Γ:=Γ) D hD p)‖^p)
  rw [UniformSpace.Completion.norm_coe]
  change _=ENNReal.ofReal ((actualTracePNorm D hD p x.val)^p)
  rw [actualTracePNorm_pow D hD hp,ENNReal.ofReal_toReal x.property.2]
  change _=actualTraceMoment D hD p (coreSimpleOp D hD q.val)
  rw [coreSimpleOp_as_blocks D hD q.val F (coreFieldLabels_mem D q.val)]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q.val) _ hp
    (coreSimpleCell_sub D q.val) (coreSimpleCell_finite D hD q.val q.property)]
  unfold partitionAvgMoment
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:volume (coreSimpleCell D q.val a)=0
  · simp [hz]
  · have hI:D∩coreSimpleCell D q.val a=coreSimpleCell D q.val a:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
    have hp':volume (D∩coreSimpleCell D q.val a)≠0:=by rwa [hI]
    unfold partitionCellAvg
    rw [dif_pos hp',localTraceAverageL_on_core]
    change _*ENNReal.ofReal (‖matrixToSchattenL p F (localTraceAverageMatrix D hD p _ _ _ F x)‖^p)=_
    rw [matrixToSchattenL_norm]
    exact congrArg (fun B:Matrix F F ℂ=>volume (coreSimpleCell D q.val a)*ENNReal.ofReal ((finiteSchatten p B)^p))
      (localTraceAverageMatrix_simple_cell D hD p q a hz F)



lemma actualTraceSimpleCompletionMap_denseRange :DenseRange (actualTraceSimpleCompletionMap (Γ:=Γ) D hD p):=by
  have h:DenseRange (coreSimpleTraceMap (Γ:=Γ) D hD p):=traceSimpleRange_dense D hD p
  exact UniformSpace.Completion.denseRange_coe.comp h (UniformSpace.Completion.continuous_coe _)

/-- All actual finite matrix average receivers separate points of the
true, completed trace Lp space. The proof is quantitative: for a nearby
simple y, the finite partition formed from y recovers its full norm and
has contractive budget, with no pointwise-field regularity hypothesis. -/
theorem localTraceAverage_separates (X:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hzero:∀(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)(hE0:volume (D∩E)≠0),
      localTraceAverageL D hD p E hE hEf F hE0 X=0):X=0:=by
  by_contra hn
  have hX:0<‖X‖:=norm_pos_iff.mpr hn
  obtain ⟨q,hq⟩:=(actualTraceSimpleCompletionMap_denseRange D hD p).exists_dist_lt X (show 0<‖X‖/3 by positivity)
  let Y:=actualTraceSimpleCompletionMap D hD p q
  let F:=coreFieldLabels D q.val
  change dist X Y<‖X‖/3 at hq
  rw [dist_eq_norm] at hq
  have hb:=partitionAvgMoment_budget D hD p q F (X-Y)
  have hEq:partitionAvgMoment D hD p q F (X-Y)=partitionAvgMoment D hD p q F Y:=by
    unfold partitionAvgMoment
    apply Finset.sum_congr rfl
    intro a ha
    have hZ:partitionCellAvg D hD p q F a X=0:=by
      unfold partitionCellAvg
      split
      · exact hzero _ _ _ _ _
      · exact zero_apply _
    rw [map_sub,hZ,zero_sub,norm_neg]
  rw [hEq,partitionAvgMoment_recovers] at hb
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  have hnY:‖Y‖≤‖X-Y‖:=by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp hb
  have hTri:‖X‖≤‖X-Y‖+‖Y‖:=by simpa only [sub_add_cancel] using norm_add_le (X-Y) Y
  linarith

section Graph
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

include hDX hU in
theorem actualCommonHaarTrace_functional (f:HaarHilbert (actualHaar ρ))
    (X Y:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hx:(f,X)∈actualCommonHaarTrace D hD ρ e he hdis p)
    (hy:(f,Y)∈actualCommonHaarTrace D hD ρ e he hdis p):X=Y:=by
  apply sub_eq_zero.mp
  have hxy:(0,X-Y)∈actualCommonHaarTrace D hD ρ e he hdis p:=by
    simpa only [Prod.mk_sub_mk,sub_self] using (actualCommonHaarTrace D hD ρ e he hdis p).sub_mem hx hy
  apply localTraceAverage_separates D hD p
  intro E hE hEf F hE0
  rw [←commonHaarTrace_localAverage D hD p E hE hEf F ρ hDX hU hdis e he hE0 0 (X-Y) hxy,map_zero]

include hDX hU in
theorem actualFourierExtension_unique (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T S:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (hS:IsActualFourierExtension D hD ρ hdis e he p M hM hC S):T=S:=by
  ext X
  refine (actualTraceSimpleCompletionMap_denseRange D hD p).induction_on X
    (isClosed_eq T.continuous S.continuous) ?_
  intro q
  exact actualCommonHaarTrace_functional D hD p ρ hDX hU hdis e he _ _ _ (hT q) (hS q)

variable {K:Type*}[Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
include hDX hU in
theorem ampCommonGraph_functional (f:AmpPhysicalHaar ρ K)(X Y:ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hx:(f,X)∈ampActualCommonGraph D hD ρ hdis e he p)
    (hy:(f,Y)∈ampActualCommonGraph D hD ρ hdis e he p):X=Y:=by
  apply sub_eq_zero.mp
  have hxy:(0,X-Y)∈ampActualCommonGraph D hD ρ hdis e he p:=by
    simpa only [Prod.mk_sub_mk,sub_self] using (ampActualCommonGraph D hD ρ hdis e he p).sub_mem hx hy
  apply localTraceAverage_separates D hD p
  intro E hE hEf F hE0
  rw [←ampCommonGraph_localAverage D hD ρ hDX hU hdis e he p E hE hEf F hE0 0 (X-Y) hxy,map_zero]

include hDX hU in
theorem ampActualFourierExtension_unique (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T S:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (hS:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC S):T=S:=by
  ext X
  refine (actualTraceSimpleCompletionMap_denseRange (Γ:=Γ×K) D hD p).induction_on X
    (isClosed_eq T.continuous S.continuous) ?_
  intro q
  exact ampCommonGraph_functional D hD p ρ hDX hU hdis e he _ _ _ (hT q) (hS q)

end Graph
end
end R407

end

/-! ## R407.ActualPaperImage -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- Exact equivalence with the paper's standard rectangular matrix
amplifications, not just the finite cyclic labeling implementation. -/
theorem actualSchurCbBudget_iff_rectangular (m:Γ→ℂ)(B:ℝ):
    actualSchurCbBudget p m B↔0≤B ∧ ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A:=by
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  constructor
  · intro h
    exact ⟨h.1,product_labels_to_rectangular_cb m hp h.2.2⟩
  · rintro ⟨hB,h⟩
    refine ⟨hB,?_,?_⟩
    · -- Ordinary label case is the k=1 rectangular test.
      intro F A
      let eF:=Fintype.equivFin F
      let ι:Fin (Fintype.card F)↪Γ:=eF.symm.toEmbedding.trans (Function.Embedding.subtype (fun g=>g∈F))
      let j:F↪Fin (Fintype.card F)×Fin 1:=⟨fun i=>(eF i,0),fun i j h=>eF.injective (congrArg Prod.fst h)⟩
      have heq:schurAmplify m ι (matrixZeroExtend j A)=matrixZeroExtend j (finiteLabelSchur m F A):=by
        apply schur_zero_extend
        intro i j'
        change m (i.val*j'.val⁻¹)=m ((eF.symm (eF i)).val*((eF.symm (eF j')).val)⁻¹)
        rw [eF.symm_apply_apply,eF.symm_apply_apply]
      have hh:=h _ _ ι (matrixZeroExtend j A)
      rw [heq] at hh
      simp only [finiteSchatten_decEq_canonical] at hh ⊢
      rw [finiteSchatten_zero_extend j _ hp,finiteSchatten_zero_extend j _ hp] at hh
      exact hh
    · intro k hk
      letI:=hk
      exact rectangular_cb_to_product_labels m hp h (AmpCyclic k)

theorem actualSchurCbBounded_iff_paper (m:Γ→ℂ):
    (∃B,actualSchurCbBudget p m B)↔SchurCoreCbBounded p m:=by
  unfold SchurCoreCbBounded
  exact exists_congr (actualSchurCbBudget_iff_rectangular p m)

include hDX hU in
/-- Exact equality of the ambient cb uniform bounds and Schur uniform
bounds for the constant extension. -/
theorem actual_constant_cb_budget_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C)(B:ℝ):
    actualFourierCbBudget D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B
      ↔actualSchurCbBudget p m B:=by
  constructor
  · intro H
    have hc:∀g:Γ,Continuous (fun _:RealMat d=>m g):=fun g=>continuous_const
    exact actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) hc hC0 (fun z=>hm z.2) H
  · exact actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm

include hDX hU in
/-- The exact all-symbol quotient image, without separately assuming
boundedness of the restricted symbol: finite Schur testing forces it. -/
theorem actual_quotient_budget_eq_all (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(m:Γ→ℂ):
    actualQuotientBudgets D hD ρ hdis e he p m={B|actualSchurCbBudget p m B}:=by
  ext B
  constructor
  · rintro ⟨M,hM,hMc,hMm,C,hC0,hC,h⟩
    have hF:=actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC h
    rwa [show (fun g=>M (0,g))=m from funext hMm] at hF
  · intro h
    have hh:actualSchurCbBudget p m B:=h
    have hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) hh.2.1
    refine ⟨fun z=>m z.2,(measurable_of_countable m).comp measurable_snd,fun g=>by change Continuous (fun _:RealMat d=>m g);exact continuous_const,
      fun g=>rfl,B,hh.1,fun z=>hm z.2,actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm hh⟩

include hDX hU in
theorem actual_quotient_norm_eq_all (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(m:Γ→ℂ):
    sInf (actualQuotientBudgets D hD ρ hdis e he p m)=actualSchurCbNorm p m:=by
  rw [actual_quotient_budget_eq_all D hD ρ hDX hU hdis e he p hDpos hHom m]
  rfl

/-- Construct the exact measurable homogeneous dual orbit identification
for any actual faithful closed-discrete matrix representation. -/
theorem homogeneous_dual_orbit_equiv (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃(D:Set (RealMat d))(e:D×Γ≃ᵐnonsingular d),
      MeasurableSet D ∧ D⊆nonsingular d ∧ 0<volume D ∧
      (∀x∈nonsingular d,∃! z:D×Γ,realDualAct ρ z.2 z.1.val=x) ∧
      (∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume) ∧
      (∀z:D×Γ,(e z).val=realDualAct ρ z.2 z.1.val) ∧ (∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):=by
  obtain ⟨D,hD,hDX,hpos,hU,hdis,hHom⟩:=homogeneous_dual_domain ρ hρ hd
  have hU':∀x∈nonsingular d,∃! z:D×Γ,orbitMap (dualRep ρ) D z=x:=by
    simpa only [orbitMap,dualRep_act_eq] using! hU
  let ee:=Equiv.ofBijective _ (orbitMap_bijective (dualRep ρ) D hDX hU')
  have hO:Measurable (fun z:D×Γ=>realDualAct ρ z.2 z.1.val):=
    measurable_from_prod_countable_left (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hm:Measurable ee:=by
    have hm':Measurable (fun z:D×Γ=> (⟨realDualAct ρ z.2 z.1.val,by
      have hEq:matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val:=dualRep_act_eq ρ z.2 z.1.val;rw [←hEq];exact orbitMap_mem (dualRep ρ) D hDX z⟩:nonsingular d)):=hO.subtype_mk
    convert hm' using 1
    funext z
    apply Subtype.ext
    change matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val
    exact dualRep_act_eq ρ z.2 z.1.val
  letI:SecondCountableTopology Γ:=DiscreteTopology.secondCountableTopology_of_countable
  letI:StandardBorelSpace D:=hD.standardBorel
  letI:StandardBorelSpace (nonsingular d):=(measurableSet_det_ne d).standardBorel
  have hEmb:=hm.measurableEmbedding ee.injective
  let E:D×Γ≃ᵐnonsingular d:=⟨ee,hm,by rw [←hEmb.measurable_comp_iff];convert measurable_id;funext x;exact ee.apply_symm_apply x⟩
  refine ⟨D,E,hD,hDX,hpos,hU,hdis,?_,hHom⟩
  intro z
  change matrixAction (dualRep ρ) z.2 z.1.val=realDualAct ρ z.2 z.1.val
  exact dualRep_act_eq ρ z.2 z.1.val

end
end R407

namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

/-- The geometric data are actual, independently constructed by the
determinant-normalized Borel transversal theorem; they are not an
assumption of the paper statements below. -/
structure PaperRealizationDomain where
  D:Set (RealMat d)
  e:D×Γ≃ᵐnonsingular d
  hD:MeasurableSet D
  hDX:D⊆nonsingular d
  hpos:0<volume D
  hU:∀x∈nonsingular d,∃! z:D×Γ,realDualAct ρ z.2 z.1.val=x
  hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume
  he:∀z:D×Γ,(e z).val=realDualAct ρ z.2 z.1.val
  hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D

def paperRealizationDomain (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:0<d):PaperRealizationDomain ρ:=by
  apply Classical.choice
  obtain ⟨D,e,hD,hDX,hpos,hU,hdis,he,hHom⟩:=homogeneous_dual_orbit_equiv ρ hρ hd
  exact ⟨⟨D,e,hD,hDX,hpos,hU,hdis,he,hHom⟩⟩

variable (hρ:Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:2≤d)
variable (p:ℝ)[Fact (1≤p)]

/-- R407 V6 Theorem 1.1, ordinary equality: for every bounded actual
Schur multiplier, the literal continuous constant extension has the
same true trace-Lp operator norm and is the unique actual physical
Fourier extension of this symbol. No CdS/GPPW premise. -/
theorem paperR407_ordinary (m:Γ→ℂ){C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    let hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h
    let T:=actualAmbientSchur Q.D Q.hD p m h
    IsActualFourierExtension Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) T
      ∧ ‖T‖=‖completedSchur m p h‖:=by
  intro Q hm T
  exact actual_constant_extension_norm Q.D Q.hD ρ Q.hdis Q.e Q.he p Q.hpos m hm h

/-- R407 V6 Theorem 1.1, exact completely bounded image and quotient.
The full operator-budget sets are equal; thus the exact infimum is
attained by the constant-in-vector symbol whenever finite. -/
theorem paperR407_quotient (m:Γ→ℂ):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m={B|actualSchurCbBudget p m B}
      ∧ sInf (actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m)=actualSchurCbNorm p m
      ∧ ((actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m).Nonempty↔SchurCoreCbBounded p m):=by
  intro Q
  have hq:=actual_quotient_budget_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m
  refine ⟨hq,actual_quotient_norm_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m,?_⟩
  rw [hq]
  exact actualSchurCbBounded_iff_paper p m

/-- R407 V6 Theorem 1.1 completely bounded norm identity at every
uniform cap, for the specific constant extension (hence not merely
some optimizing extension). -/
theorem paperR407_constant_cb (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C)(B:ℝ):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B↔actualSchurCbBudget p m B:=by
  intro Q
  exact actual_constant_cb_budget_eq Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m hC0 hm B

end
end R407

end
