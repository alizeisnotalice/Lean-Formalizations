module

public import R407.ActualBlockCoefficient
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import R407.ActualFiniteBlock
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Hadamard
public import R407.ActualOverlapFinal
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Lex
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! ## R407.ActualLocalFieldExtraction -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

def extractedLocalField (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):ℂ :=
  orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1 x

lemma extractedLocalField_measurable (T:OrbitOp (Γ:=Γ) D)(t s:Γ):
    Measurable (extractedLocalField D hD E hE hEf T t s):=orbitSlice_measurable D _ t 1

include hD in
lemma orbitSlice_ae_eq {f g:((D×Γ)×Γ)→ℂ} (hf:Measurable f)(hg:Measurable g)
    (he:f=ᵐ[orbitProductMeasure (Γ:=Γ) D] g) (t r:Γ):
    (fun x:D=>f ((x,t),r))=ᵐ[orbitDomainMeasure D] fun x=>g ((x,t),r) := by
  letI:=orbitDomain_sigmaFinite D hD
  have h: (fun p:D×Γ=>f (p,r))=ᵐ[(orbitDomainMeasure D).prod (Measure.count:Measure Γ)] fun p=>g (p,r):=
    (counted_ae_eq _ hf hg).mp he r
  exact (counted_ae_eq _ (hf.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)).mp h t

lemma extractedLocalField_restrict (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (W:Set (RealMat d))(hW:MeasurableSet W)(t s:Γ):
    extractedLocalField D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) T t s
      =ᵐ[orbitDomainMeasure D] fun x:D=>if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0 := by
  let v:=orbitLocalBasis D hD E hE hEf s
  have hc:=congrArg (fun A:OrbitOp (Γ:=Γ) D=>A v) (xProjection_commutes_VN D hD T hT W hW)
  change xProjection D W hW (T v)=T (xProjection D W hW v) at hc
  change xProjection D W hW (T v)=T (xProjection D W hW (orbitLocalBasis D hD E hE hEf s)) at hc
  rw [xProjection_localBasis D hD W E hW hE hEf s] at hc
  let f:=T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)
  have he:=xProjection_ae D W hW (T v)
  rw [hc] at he
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.1.1.val∈W then T v p else 0):=
    Measurable.ite (hW.preimage (measurable_subtype_coe.comp ((measurable_fst).comp measurable_fst)))
      (Lp.stronglyMeasurable (T v)).measurable measurable_const
  exact orbitSlice_ae_eq D hD (Lp.stronglyMeasurable f).measurable hm he t 1

lemma extractedLocalField_zero_outside (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∀ᵐ x∂orbitDomainMeasure D,x.val∉E→extractedLocalField D hD E hE hEf T t s x=0 := by
  let f:=T (orbitLocalBasis D hD E hE hEf s)
  have hp:=tensor_localBasis_support D hD T hT E hE hEf s
  have he:(fun p:((D×Γ)×Γ)=>f p)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>if p.1.1.val∈E then f p else 0:=by
    filter_upwards [hp] with p h
    by_cases hE':p.1.1.val∈E
    · simp [hE']
    · rw [if_neg hE'];exact h (Or.inl hE')
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.1.1.val∈E then f p else 0):=
    Measurable.ite (hE.preimage (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
      (Lp.stronglyMeasurable f).measurable measurable_const
  filter_upwards [orbitSlice_ae_eq D hD (Lp.stronglyMeasurable f).measurable hm he t 1] with x hx hx'
  exact hx.trans (if_neg hx')

lemma orbitLocalBasis_norm_sq (s:Γ):
    ‖orbitLocalBasis D hD E hE hEf s‖^2=(volume (D∩E)).toReal := by
  have hh:=orbitLocalBasis_pairing D hD E hE hEf s s
  rw [if_pos rfl] at hh
  have he:=congrArg Complex.re hh
  rw [show Complex.re ⟪orbitLocalBasis D hD E hE hEf s,orbitLocalBasis D hD E hE hEf s⟫_ℂ=
      ‖orbitLocalBasis D hD E hE hEf s‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,Complex.ofReal_re] at he
  exact he

/-- An actual local operator matrix entry is essentially bounded by the
true operator norm. This follows by testing every measurable finite cell,
not by postulating a decomposable operator representation. -/
theorem extractedLocalField_ae_bound (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∀ᵐ x∂orbitDomainMeasure D,‖extractedLocalField D hD E hE hEf T t s x‖≤‖T‖ := by
  letI:=orbitDomain_sigmaFinite D hD
  let a:=extractedLocalField D hD E hE hEf T t s
  have ha:=extractedLocalField_measurable D hD E hE hEf T t s
  have hh: (fun x:D=>‖a x‖ₑ^2)≤ᵐ[orbitDomainMeasure D] fun _=>ENNReal.ofReal (‖T‖^2) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ha.enorm.pow_const 2)
    intro w hw hwf
    let W: Set (RealMat d):=((↑):D→RealMat d) '' w
    have hW:MeasurableSet W:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hw
    have hpre:((↑):D→RealMat d)⁻¹' W=w:=preimage_image_eq _ Subtype.coe_injective
    have hvol:volume W=orbitDomainMeasure D w:=by
      unfold orbitDomainMeasure
      rw [(MeasurableEmbedding.subtype_coe hD).comap_apply volume w]
    let X:=E∩W
    let hX:=hE.inter hW
    let hXf:volume X<∞:=(measure_mono inter_subset_left).trans_lt hEf
    let f:=T (orbitLocalBasis D hD X hX hXf s)
    let aX:=extractedLocalField D hD X hX hXf T t s
    have he:=extractedLocalField_restrict D hD E hE hEf T hT W hW t s
    have hz:=extractedLocalField_zero_outside D hD E hE hEf T hT t s
    have hAeq:(fun x:D=>w.indicator (fun x=>‖a x‖ₑ^2) x)=ᵐ[orbitDomainMeasure D]
        fun x=>(((↑):D→RealMat d)⁻¹' X).indicator (fun x=>‖aX x‖ₑ^2) x:=by
      filter_upwards [he,hz] with x hx hz'
      change aX x=if x.val∈W then a x else 0 at hx
      change (x.val∉E→a x=0) at hz'
      have hxw:x∈w↔x.val∈W:=by rw [←hpre];rfl
      by_cases h1:x.val∈W
      · by_cases h2:x.val∈E
        · simp [X,hx,hxw,h1,h2]
        · simp [X,hx,hxw,h1,h2,hz' h2]
      · simp [X,hx,hxw,h1]
    rw [←lintegral_indicator hw,lintegral_congr_ae hAeq,
      lintegral_indicator (measurable_subtype_coe hX),lintegral_const]
    have h1:(∫⁻x:D in (((↑):D→RealMat d)⁻¹' X),‖aX x‖ₑ^2 ∂orbitDomainMeasure D)≤
        ENNReal.ofReal (‖f‖^2):=by
      rw [orbitLocal_output_energy D hD T hT X hX hXf s]
      apply lintegral_mono
      intro x
      exact le_tsum (fun u:Γ => ‖orbitSlice D (T (orbitLocalBasis D hD X hX hXf s)) u 1 x‖ₑ^2) t
    apply h1.trans
    have hnorm:‖f‖≤‖T‖*‖orbitLocalBasis D hD X hX hXf s‖:=T.le_opNorm _
    have hsq:‖f‖^2≤‖T‖^2*(volume (D∩X)).toReal:=by
      calc
        _≤(‖T‖*‖orbitLocalBasis D hD X hX hXf s‖)^2:=by
          exact pow_le_pow_left₀ (norm_nonneg f) hnorm 2
        _=_:=by rw [mul_pow,orbitLocalBasis_norm_sq D hD X hX hXf s]
    apply (ENNReal.ofReal_le_ofReal hsq).trans
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal ((measure_mono inter_subset_right).trans_lt hXf).ne]
    rw [Measure.restrict_apply_univ,←hvol]
    exact mul_le_mul_right (measure_mono (show D∩X⊆W from fun _ h=>h.2.2)) _
  filter_upwards [hh] with x hx
  change ‖a x‖ₑ^(2:ℕ)≤ENNReal.ofReal (‖T‖^2) at hx
  rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hx
  nlinarith [norm_nonneg (a x),norm_nonneg T]
end
end R407

end

/-! ## R407.ActualIntegratedTrace -/

@[expose] public section
namespace R407
open MeasureTheory Set Filter Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (Y:OrbitOp (Γ:=Γ) D)
  (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))

include hY in
/-- The actual diagonal matrix entry extracted on a finite measure cell
is globally integrable (its support is in that cell). -/
lemma actual_local_diagonal_integrable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    Integrable (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)) (orbitDomainMeasure D) := by
  have hi:= (orbitSlice_integrableOn D hD E hE hEf t (Y (orbitLocalBasis D hD E hE hEf t))).re
  change IntegrableOn (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x))
      (((↑):D→RealMat d)⁻¹' E) (orbitDomainMeasure D) at hi
  apply ((integrable_indicator_iff (measurable_subtype_coe hE)).2 hi).congr
  filter_upwards [extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx
  by_cases he:x.val∈E
  · exact indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from he) _
  · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from he), hx he]
    simp

include hY in
lemma actual_local_diagonal_inner (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    Complex.re ⟪orbitLocalBasis D hD E hE hEf t,Y (orbitLocalBasis D hD E hE hEf t)⟫_ℂ=
      ∫x:D,Complex.re (extractedLocalField D hD E hE hEf Y t t x) ∂orbitDomainMeasure D := by
  rw [orbitLocalBasis_inner D hD E hE hEf t]
  have hi:=orbitSlice_integrableOn D hD E hE hEf t (Y (orbitLocalBasis D hD E hE hEf t))
  rw [← RCLike.re_eq_complex_re, ← integral_re hi]
  change (∫x in (((↑):D→RealMat d)⁻¹' E),Complex.re (extractedLocalField D hD E hE hEf Y t t x) ∂orbitDomainMeasure D)=_
  rw [← integral_indicator (measurable_subtype_coe hE)]
  apply integral_congr_ae
  filter_upwards [extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx
  by_cases he:x.val∈E
  · exact indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from he) _
  · change (((↑):D→RealMat d)⁻¹' E).indicator
        (fun x=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)) x=_
    rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from he),hx he]
    simp

include hY in
lemma actual_local_diagonal_nonnegative (hpos:orbitNonnegative D Y)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    0≤ᵐ[orbitDomainMeasure D] fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x) := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (actual_local_diagonal_integrable D hD Y hY E hE hEf t)
  intro w hw hwf
  let W:Set (RealMat d):=((↑):D→RealMat d) '' w
  have hW:MeasurableSet W:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hw
  have hpre:((↑):D→RealMat d)⁻¹' W=w:=preimage_image_eq _ Subtype.coe_injective
  have hXf:volume (E∩W)<∞:=(measure_mono inter_subset_left).trans_lt hEf
  rw [← integral_indicator hw]
  have he:(w.indicator (fun x:D=>Complex.re (extractedLocalField D hD E hE hEf Y t t x)))
      =ᵐ[orbitDomainMeasure D] fun x:D=>Complex.re (extractedLocalField D hD (E∩W) (hE.inter hW) hXf Y t t x) := by
    filter_upwards [extractedLocalField_restrict D hD E hE hEf Y hY W hW t t] with x hx
    rw [hx,←hpre]
    by_cases h:x.val∈W
    · rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' W) from h),if_pos h]
    · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' W) from h),if_neg h,Complex.zero_re]
  rw [integral_congr_ae he,←actual_local_diagonal_inner D hD Y hY _ _ _]
  exact hpos _

def actualPositiveDiagonal (t:Γ)(x:D):ℝ≥0∞ :=
  ⨆ n:ℕ, ENNReal.ofReal (Complex.re (extractedLocalField D hD
    (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y t t x))

lemma actualPositiveDiagonal_measurable (t:Γ):Measurable (actualPositiveDiagonal D hD Y t) :=
  Measurable.iSup (fun n=>ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp
    (extractedLocalField_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) Y t t)))

include hY in
/-- The global positive diagonal, obtained by increasing finite-cell
extraction, agrees with every actual local diagonal entry on its cell. -/
lemma actualPositiveDiagonal_local (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t:Γ):
    (fun x:D=>(((↑):D→RealMat d)⁻¹' E).indicator (actualPositiveDiagonal D hD Y t) x)
      =ᵐ[orbitDomainMeasure D] fun x:D=>ENNReal.ofReal (Complex.re (extractedLocalField D hD E hE hEf Y t t x)) := by
  let T:=orbitExhaustionSet D
  let a:=extractedLocalField D hD E hE hEf Y t t
  let b:=fun n=>extractedLocalField D hD (T n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y t t
  have he (n:ℕ): (fun x:D=>if x.val∈E then b n x else 0)=ᵐ[orbitDomainMeasure D]
      fun x=>if x.val∈T n then a x else 0 := by
    have h1:=extractedLocalField_restrict D hD (T n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionSet_finite D n) Y hY E hE t t
    have h2:=extractedLocalField_restrict D hD E hE hEf Y hY (T n) (orbitExhaustionSet_measurable D hD n) t t
    have aux (U V:Set (RealMat d))(hU:MeasurableSet U)(hV:MeasurableSet V)(hUf:volume U<∞)(hVf:volume V<∞)(hUV:U=V):
        extractedLocalField D hD U hU hUf Y t t=extractedLocalField D hD V hV hVf Y t t := by
      subst V
      rfl
    have h3:extractedLocalField D hD (T n∩E) ((orbitExhaustionSet_measurable D hD n).inter hE)
          ((measure_mono inter_subset_left).trans_lt (orbitExhaustionSet_finite D n)) Y t t =
        extractedLocalField D hD (E∩T n) (hE.inter (orbitExhaustionSet_measurable D hD n))
          ((measure_mono inter_subset_left).trans_lt hEf) Y t t := by
      exact aux _ _ _ _ _ _ (inter_comm _ _)
    rw [h3] at h1
    exact h1.symm.trans h2
  filter_upwards [ae_all_iff.mpr he,extractedLocalField_zero_outside D hD E hE hEf Y hY t t] with x hx hz
  by_cases h:x.val∈E
  · rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' E) from h)]
    change (⨆ n,ENNReal.ofReal (Complex.re (b n x)))=ENNReal.ofReal (Complex.re (a x))
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh:=hx n
      rw [if_pos h] at hh
      rw [hh]
      by_cases hh':x.val∈T n <;> simp [hh']
    · have hu:x.val∈⋃n,spanningSets (volume:Measure (RealMat d)) n := by rw [iUnion_spanningSets];simp
      obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      have hh:=hx n
      rw [if_pos h,if_pos (show x.val∈T n from ⟨x.property,hn⟩)] at hh
      exact le_iSup_of_le n (by rw [hh])
  · rw [indicator_of_notMem (show x∉(((↑):D→RealMat d)⁻¹' E) from h),hz h,Complex.zero_re,ENNReal.ofReal_zero]

include hY in
/-- Proposition 3.1, actual integrated diagonal trace formula, on all
positive bounded operators of the genuine orbit von Neumann algebra. -/
theorem actual_integrated_diagonal_trace (hpos:orbitNonnegative D Y):
    localizedTraceWeight D hD Y=
    ∫⁻x:D,∑'t:Γ,actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
  have hlocal (E:localizedE d)(t:Γ):
      ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD E.val E.property.1 E.property.2 t,
      Y (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)⟫_ℂ)
      =∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
    rw [actual_local_diagonal_inner D hD Y hY,ofReal_integral_eq_lintegral_ofReal
      (actual_local_diagonal_integrable D hD Y hY E.val E.property.1 E.property.2 t)
      (actual_local_diagonal_nonnegative D hD Y hY hpos E.val E.property.1 E.property.2 t),
      ←lintegral_indicator (measurable_subtype_coe E.property.1)]
    exact lintegral_congr_ae ((actualPositiveDiagonal_local D hD Y hY E.val E.property.1 E.property.2 t).symm)
  unfold localizedTraceWeight
  simp_rw [hlocal]
  rw [iSup_comm]
  have hsup (f:D→ℝ≥0∞)(hf:Measurable f):
      (⨆ E:localizedE d,∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),f x ∂orbitDomainMeasure D)=
       ∫⁻x:D,f x ∂orbitDomainMeasure D := by
    apply le_antisymm
    · apply iSup_le
      intro E
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ:=orbitDomainMeasure D) (f:=f) (subset_univ (((↑):D→RealMat d)⁻¹' E.val)))
    · let T:ℕ→Set (RealMat d):=spanningSets volume
      have hTm:∀n,MeasurableSet (((↑):D→RealMat d)⁻¹' T n):=
        fun n=>measurable_subtype_coe (measurableSet_spanningSets volume n)
      have hF:(fun x=>⨆n,(((↑):D→RealMat d)⁻¹' T n).indicator f x)=f := by
        funext x
        apply le_antisymm
        · exact iSup_le (fun n=>by by_cases h:x.val∈T n <;> simp [h])
        · have hx:x.val∈⋃n,T n := by rw [iUnion_spanningSets];simp
          obtain ⟨n,hn⟩:=mem_iUnion.mp hx
          exact le_iSup_of_le n (by rw [indicator_of_mem (show x∈(((↑):D→RealMat d)⁻¹' T n) from hn)])
      have hm:Monotone (fun n=>(((↑):D→RealMat d)⁻¹' T n).indicator f) := by
        intro n m hnm x
        exact indicator_le_indicator_of_subset (preimage_mono (monotone_spanningSets volume hnm)) (fun _=>zero_le) x
      have hI:(∫⁻x:D,f x ∂orbitDomainMeasure D)=
          ⨆n,∫⁻x in (((↑):D→RealMat d)⁻¹' T n), f x ∂orbitDomainMeasure D := by
        conv_lhs=>rw [←hF]
        rw [lintegral_iSup (fun n=>hf.indicator (hTm n)) hm]
        congr 1
        funext n
        rw [lintegral_indicator (hTm n)]
      rw [hI]
      exact iSup_le (fun n=>le_iSup_of_le (⟨T n,measurableSet_spanningSets volume n,measure_spanningSets_lt_top volume n⟩:localizedE d) le_rfl)
  have h (F:Finset Γ):
      (⨆ E:localizedE d,∑t∈F,∫⁻x in (((↑):D→RealMat d)⁻¹' E.val),actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D)=
       ∑t∈F,∫⁻x:D,actualPositiveDiagonal D hD Y t x ∂orbitDomainMeasure D := by
    simp_rw [←lintegral_finsetSum F (fun t _=>actualPositiveDiagonal_measurable D hD Y t)]
    exact hsup _ (Finset.measurable_sum F (fun t _=>actualPositiveDiagonal_measurable D hD Y t))
  simp_rw [h,← ENNReal.tsum_eq_iSup_sum,←lintegral_tsum (fun t=>(actualPositiveDiagonal_measurable D hD Y t).aemeasurable)]

end
end R407

end

/-! ## R407.GPPWSchattenProduct -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _
local instance gppwMatrixCStarAll {J:Type*} [Fintype J] : CStarAlgebra (Matrix J J ℂ) where

lemma gppw_schatten_hermitian (A:Matrix I I ℂ) (hA:A.IsHermitian) {p:ℝ} (hp:0<p):
    finiteSchatten p A=hermitianPNorm p A hA:=by
  have h1:=finiteSchatten_pow_trace A hp
  rw [show star A=A from hA,←pow_two] at h1
  have hpow (t:ℝ):(t^2)^(p/2)=|t|^p:=by
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  have hC:cfc (fun t:ℝ=>|t|^p) A=cfc (fun t:ℝ=>t^(p/2)) (A^2):=by
    simp_rw [←hpow]
    exact cfc_comp_pow (fun t:ℝ=>t^(p/2)) 2 A (Real.continuous_rpow_const (by linarith)).continuousOn hA
  rw [←hC,←hermitianPNorm_pow_trace A hA hp] at h1
  exact (Real.rpow_left_inj (finiteSchatten_nonneg p A) (by unfold hermitianPNorm finiteRealPNorm;positivity) hp.ne').mp h1

lemma gppw_schatten_square (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (star A*A)=(finiteSchatten (2*p) A)^2:=by
  let hB: (star A*A).IsHermitian:=(Matrix.posSemidef_conjTranspose_mul_self A).1
  rw [gppw_schatten_hermitian _ hB hp]
  unfold hermitianPNorm finiteRealPNorm finiteSchatten
  have hnon (i:I):0≤hB.eigenvalues i:=(Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  simp_rw [abs_of_nonneg (hnon _),show 2*p/2=p by ring]
  let v:ℝ:=∑ i:I,(hB.eigenvalues i)^p
  have hv:0≤v:=Finset.sum_nonneg fun i _=>Real.rpow_nonneg (hnon i) _
  change v^(1/p)=(v^(1/(2*p)))^2
  rw [←Real.rpow_natCast,←Real.rpow_mul hv]
  congr 1
  push_cast
  field_simp

lemma gppw_schatten_reverse_square (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (A*star A)=(finiteSchatten (2*p) A)^2:=by
  have h:=gppw_schatten_square (star A) hp
  simpa only [star_star,finiteSchatten_star_eq A (by positivity:0<2*p)] using h

lemma gppw_schatten_block_pow (A B:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    (finiteSchatten p (Matrix.fromBlocks A 0 0 B))^p=
      (finiteSchatten p A)^p+(finiteSchatten p B)^p:=by
  rw [finiteSchatten_pow_trace (I:=I⊕I) _ hp,finiteSchatten_pow_trace A hp,finiteSchatten_pow_trace B hp]
  have h1:star (Matrix.fromBlocks A 0 0 B)*Matrix.fromBlocks A 0 0 B=
      Matrix.fromBlocks (star A*A) 0 0 (star B*B):=by
    rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  rw [h1,pairBlock_cfc _ _ (IsSelfAdjoint.star_mul_self A) (IsSelfAdjoint.star_mul_self B) _ (Real.continuous_rpow_const (by positivity)),
    trace_pairBlock,Complex.add_re]

lemma gppw_schatten_block_zero (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (Matrix.fromBlocks A 0 0 (0:Matrix I I ℂ))=finiteSchatten p A:=by
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p _) (finiteSchatten_nonneg p _) hp.ne').mp
  rw [gppw_schatten_block_pow _ _ hp,finiteSchatten_zero hp,Real.zero_rpow hp.ne',add_zero]

lemma gppw_dilation_schatten (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p (hermitianDilation A)=(2:ℝ)^(1/p)*finiteSchatten p A:=by
  rw [gppw_schatten_hermitian (I:=I⊕I) _ (hermitianDilation_self A) hp,hermitianDilation_norm A hp]

lemma gppw_dilation_norm_ge (A:Matrix I I ℂ) {p:ℝ} (hp:0<p):
    finiteSchatten p A≤finiteSchatten p (hermitianDilation A):=by
  rw [gppw_dilation_schatten A hp]
  exact le_mul_of_one_le_left (finiteSchatten_nonneg p A) (Real.one_le_rpow (by norm_num) (by positivity))

def gppwBlockSign (I:Type*) [Fintype I]:Matrix (I⊕I) (I⊕I) ℂ:=Matrix.fromBlocks 1 0 0 (-1)

lemma gppwBlockSign_unitary : star (gppwBlockSign I)*gppwBlockSign I=1:=by
  unfold gppwBlockSign
  rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks,Matrix.one_apply]

lemma gppwBlockSign_unitary' : gppwBlockSign I*star (gppwBlockSign I)=1:=by
  have h:star (gppwBlockSign I)=gppwBlockSign I:=by
    unfold gppwBlockSign
    rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
    simp
  simpa only [h] using (gppwBlockSign_unitary (I:=I))

/-- Off-diagonal pinching on a positive block is contractive, using exact
diagonal unitary conjugation and the established genuine Schatten triangle. -/
lemma gppw_offdiag (A B C:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (hermitianDilation B)≤finiteSchatten p (Matrix.fromBlocks A B (star B) C):=by
  let Z:=Matrix.fromBlocks A B (star B) C
  let U:=gppwBlockSign I
  have hZ:U*Z*star U=Matrix.fromBlocks A (-B) (-star B) C:=by
    unfold U Z gppwBlockSign
    change Matrix.fromBlocks 1 0 0 (-1)*Matrix.fromBlocks A B Bᴴ C*(Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (-1))ᴴ=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  have hOff:hermitianDilation B=(1/2:ℂ)•(Z+(-1:ℂ)•(U*Z*star U)):=by
    rw [hZ]
    unfold Z hermitianDilation
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks] <;> ring
  have hp0:0<p:=zero_lt_one.trans_le hp
  rw [hOff,finiteSchatten_smul (I:=I⊕I) _ _ hp0]
  have hn:‖(1/2:ℂ)‖=1/2:=by norm_num [Complex.norm_div]
  rw [hn]
  have htri:=finiteSchatten_triangle (I:=I⊕I) Z ((-1:ℂ)•(U*Z*star U)) hp
  rw [finiteSchatten_smul (I:=I⊕I) _ _ hp0,finiteSchatten_unitary_right (I:=I⊕I) _ _ (by rw [star_star];exact gppwBlockSign_unitary (I:=I)) hp0,
    finiteSchatten_unitary_left (I:=I⊕I) _ _ (gppwBlockSign_unitary (I:=I)) hp0] at htri
  simp at htri
  simp only [neg_one_smul]
  change 1/2*finiteSchatten p (Z+ -(U*Z*star U))≤finiteSchatten p Z
  linarith

lemma gppw_product_sum_sq (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (A*B)≤(finiteSchatten (2*p) A)^2+(finiteSchatten (2*p) B)^2:=by
  let Z:=Matrix.fromBlocks A 0 (star B) (0:Matrix I I ℂ)
  have hZZ:Z*star Z=Matrix.fromBlocks (A*star A) (A*B) (star (A*B)) (star B*B):=by
    unfold Z
    change Matrix.fromBlocks A 0 Bᴴ 0*(Matrix.fromBlocks A 0 Bᴴ 0)ᴴ=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose,StarMul.star_mul]
  have hZZ':star Z*Z=Matrix.fromBlocks (star A*A+B*star B) 0 0 (0:Matrix I I ℂ):=by
    unfold Z
    change (Matrix.fromBlocks A 0 Bᴴ 0)ᴴ*Matrix.fromBlocks A 0 Bᴴ 0=_
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp [←Matrix.star_eq_conjTranspose]
  have hp0:0<p:=zero_lt_one.trans_le hp
  calc
    _≤finiteSchatten p (hermitianDilation (A*B)):=gppw_dilation_norm_ge _ hp0
    _≤finiteSchatten p (Z*star Z):=by rw [hZZ];exact gppw_offdiag _ _ _ hp
    _=finiteSchatten p (star Z*Z):=by rw [gppw_schatten_reverse_square (I:=I⊕I) Z hp0,gppw_schatten_square (I:=I⊕I) Z hp0]
    _=finiteSchatten p (star A*A+B*star B):=by rw [hZZ',gppw_schatten_block_zero _ hp0]
    _≤finiteSchatten p (star A*A)+finiteSchatten p (B*star B):=finiteSchatten_triangle _ _ hp
    _=_:=by rw [gppw_schatten_square A hp0,gppw_schatten_reverse_square B hp0]

/-- Dimension-free product bound with constant 2; this is enough for the
Cotlar recursion and avoids relying on an unformalized Schatten Hölder. -/
theorem gppw_product_holder (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (A*B)≤2*finiteSchatten (2*p) A*finiteSchatten (2*p) B:=by
  let a:=finiteSchatten (2*p) A
  let b:=finiteSchatten (2*p) B
  have hp0:0<p:=zero_lt_one.trans_le hp
  have h2p:0<2*p:=by positivity
  have ha:0≤a:=finiteSchatten_nonneg _ _
  have hb:0≤b:=finiteSchatten_nonneg _ _
  by_cases ha0:a=0
  · have hA:A=0:=(finiteSchatten_definite A h2p).mp ha0
    simp [hA,finiteSchatten_zero hp0,finiteSchatten_zero h2p]
  by_cases hb0:b=0
  · have hB:B=0:=(finiteSchatten_definite B h2p).mp hb0
    simp [hB,finiteSchatten_zero hp0,finiteSchatten_zero h2p]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm ha0)
  have hb':0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
  let X:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  let Y:Matrix I I ℂ:=((b:ℂ)⁻¹)•B
  have hX:finiteSchatten (2*p) X=1:=by
    dsimp[X]
    rw [finiteSchatten_smul _ _ h2p,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ ha0
  have hY:finiteSchatten (2*p) Y=1:=by
    dsimp[Y]
    rw [finiteSchatten_smul _ _ h2p,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb']
    exact inv_mul_cancel₀ hb0
  have hh:=gppw_product_sum_sq X Y hp
  rw [hX,hY] at hh
  have hAB:A*B=((a*b:ℝ):ℂ)•(X*Y):=by
    unfold X Y
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
    congr 1
    push_cast
    have haC:(a:ℂ)≠0:=by exact_mod_cast ha0
    have hbC:(b:ℂ)≠0:=by exact_mod_cast hb0
    field_simp
    exact (one_smul ℂ (A*B)).symm
  rw [hAB,finiteSchatten_smul _ _ hp0,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hb)]
  nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg ha hb)]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWTraceDual -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _

lemma gppw_trace_hermitian_holder (A B:Matrix I I ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    {p q:ℝ} (hpq:p.HolderConjugate q):
    |Complex.re (Matrix.trace (A*B))|≤hermitianPNorm p A hA*hermitianPNorm q B hB:=by
  let U:Matrix I I ℂ:=hA.eigenvectorUnitary
  have hU:star U*U=1:=Unitary.star_mul_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hU':U*star U=1:=Unitary.mul_star_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  let x:I→ℝ:=hA.eigenvalues
  let y:I→ℝ:=fun i=>Complex.re ((star U*B*U) i i)
  have htrace:Complex.re (Matrix.trace (A*B))=∑ i,x i*y i:=by
    nth_rw 1 [hA.spectral_theorem]
    change Complex.re (Matrix.trace ((U*Matrix.diagonal (fun i=>(x i:ℂ))*star U)*B))=_
    rw [mul_assoc,mul_assoc,Matrix.trace_mul_comm]
    simp only [mul_assoc]
    unfold Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diagonal_mul]
    simp [y,Complex.mul_re,mul_assoc]
  have hdiag:finiteRealPNorm q y≤hermitianPNorm q B hB:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _=>Real.rpow_nonneg (abs_nonneg _) _)
      (hermitian_diag_p_budget B hB U hU hU' hpq.symm.lt.le) (div_nonneg zero_le_one hpq.symm.pos.le)
  rw [htrace]
  calc
    _≤∑ i,|x i| *|y i|:=by simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i:I=>x i*y i) Finset.univ
    _≤finiteRealPNorm p x*finiteRealPNorm q y:=by
      unfold finiteRealPNorm
      let ep:=ENNReal.ofReal p
      let eq:=ENNReal.ofReal q
      have hep:ep.toReal=p:=ENNReal.toReal_ofReal hpq.pos.le
      have heq:eq.toReal=q:=ENNReal.toReal_ofReal hpq.symm.pos.le
      let X:lp (fun _ : I=>ℝ) ep:=⟨x,memℓp_gen ((hasSum_fintype _).summable)⟩
      let Y:lp (fun _ : I=>ℝ) eq:=⟨y,memℓp_gen ((hasSum_fintype _).summable)⟩
      have hh:=lp.tsum_mul_le_mul_norm' (show ep.toReal.HolderConjugate eq.toReal by rwa [hep,heq]) X Y
      simp only [lp.norm_eq_tsum_rpow (by rw [hep];exact hpq.pos),lp.norm_eq_tsum_rpow (by rw [heq];exact hpq.symm.pos),hep,heq,tsum_fintype,Real.norm_eq_abs] at hh
      exact hh
    _≤_:=mul_le_mul_of_nonneg_left hdiag (by unfold finiteRealPNorm;positivity)

lemma gppw_trace_dilation_pair (A B:Matrix I I ℂ):
    Complex.re (Matrix.trace (hermitianDilation A*hermitianDilation B))=
      2*Complex.re (Matrix.trace (star A*B)):=by
  rw [hermitianDilation,hermitianDilation,Matrix.fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,add_zero,trace_pairBlock,Complex.add_re]
  have h:Matrix.trace (A*star B)=star (Matrix.trace (star A*B)):=by
    change Matrix.trace (A*Bᴴ)=star (Matrix.trace (Aᴴ*B))
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  rw [h]
  simp [Complex.star_def]
  ring

lemma gppw_trace_pair_real_bound (A B:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    |Complex.re (Matrix.trace (star A*B))|≤finiteSchatten p A*finiteSchatten q B:=by
  have hh:=gppw_trace_hermitian_holder (I:=I⊕I) (hermitianDilation A) (hermitianDilation B)
    (hermitianDilation_self A) (hermitianDilation_self B) hpq
  rw [gppw_trace_dilation_pair,hermitianDilation_norm A hpq.pos,hermitianDilation_norm B hpq.symm.pos,
    abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hh
  have hsum:1/p+1/q=1:=by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hf:(2:ℝ)^(1/p)*(2:ℝ)^(1/q)=2:=by rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),hsum,Real.rpow_one]
  nlinarith [show (2:ℝ)^(1/p)*finiteSchatten p A*(2^(1/q)*finiteSchatten q B)=2*(finiteSchatten p A*finiteSchatten q B) by
    calc
      _=(2^(1/p)*2^(1/q))*(finiteSchatten p A*finiteSchatten q B):=by ring
      _=_:=by rw [hf]]

theorem gppw_trace_pair_bound (A B:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    ‖Matrix.trace (star A*B)‖≤2*finiteSchatten p A*finiteSchatten q B:=by
  have hr:=gppw_trace_pair_real_bound A B hpq
  have hi:=gppw_trace_pair_real_bound (Complex.I•A) B hpq
  rw [finiteSchatten_smul _ _ hpq.pos,Complex.norm_I,one_mul,star_smul,Matrix.smul_mul,Matrix.trace_smul] at hi
  have he:Complex.re (star Complex.I • Matrix.trace (star A*B))=Complex.im (Matrix.trace (star A*B)):=by
    simp [Complex.star_def,smul_eq_mul,Complex.mul_re]
  rw [he] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWPolar -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

/-- Diagonal embedding of the actual finite product C*-algebra. -/
def gppwDiagHom : (I→ℂ)→⋆ₐ[ℂ] Matrix I I ℂ where
  toFun:=Matrix.diagonal
  map_one':=Matrix.diagonal_one
  map_mul':=by intro a b;rw [Matrix.diagonal_mul_diagonal];rfl
  map_zero':=Matrix.diagonal_zero
  map_add':=by intro a b;exact (Matrix.diagonal_add a b).symm
  commutes':=by intro r;ext i j;by_cases hij:i=j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.diagonal_apply,hij,Matrix.one_apply]
  map_star':=by
    intro a;ext i j
    by_cases hij:i=j
    · subst j;simp [Matrix.diagonal_apply,Matrix.star_eq_conjTranspose]
    · simp [Matrix.diagonal_apply,Matrix.star_eq_conjTranspose,hij,Ne.symm hij]

lemma gppw_cfc_diagonal (x:I→ℝ) (f:ℝ→ℝ) (hf:Continuous f):
    cfc f (Matrix.diagonal (fun i=>(x i:ℂ)))=Matrix.diagonal (fun i=>(f (x i):ℂ)):=by
  let φ:=gppwDiagHom (I:=I)
  let a:I→ℂ:=fun i=>(x i:ℂ)
  have hφ:Continuous φ:=φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have ha:IsSelfAdjoint a:=by
    ext i
    simp [a]
  have ha' (i:I):IsSelfAdjoint (a i):=by change star (a i)=a i;simp [a]
  have hh:=φ.map_cfc f a hf.continuousOn hφ ha (ha.map φ)
  rw [cfc_map_pi (S:=ℂ) f a hf.continuousOn ha ha'] at hh
  change Matrix.diagonal (fun i=>cfc f (a i))=cfc f (Matrix.diagonal a) at hh
  rw [←hh]
  apply congrArg Matrix.diagonal
  funext i
  change cfc f (algebraMap ℝ ℂ (x i))=algebraMap ℝ ℂ (f (x i))
  exact cfc_algebraMap _ _

def gppwEigen (A:Matrix I I ℂ):I→ℝ:=(Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues
def gppwEigenU (A:Matrix I I ℂ):Matrix I I ℂ:=(Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary

lemma gppwEigen_nonneg (A:Matrix I I ℂ) (i:I):0≤gppwEigen A i:=(Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
lemma gppwEigenU_unitary (A:Matrix I I ℂ):star (gppwEigenU A)*gppwEigenU A=1:=
  Unitary.star_mul_self_of_mem (SetLike.coe_mem (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary)
lemma gppwEigenU_unitary' (A:Matrix I I ℂ):gppwEigenU A*star (gppwEigenU A)=1:=
  Unitary.mul_star_self_of_mem (SetLike.coe_mem (Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvectorUnitary)
lemma gppwEigen_diag (A:Matrix I I ℂ):
    star (A*gppwEigenU A)*(A*gppwEigenU A)=Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)):=by
  rw [StarMul.star_mul,mul_assoc (star (gppwEigenU A)),←mul_assoc (star A)]
  have hh:star A*A=gppwEigenU A*Matrix.diagonal (fun i=>(gppwEigen A i:ℂ))*star (gppwEigenU A):=
    (Matrix.posSemidef_conjTranspose_mul_self A).1.spectral_theorem
  rw [hh]
  calc
    _=(star (gppwEigenU A)*gppwEigenU A)*Matrix.diagonal (fun i=>(gppwEigen A i:ℂ))*(star (gppwEigenU A)*gppwEigenU A):=by noncomm_ring
    _=_:=by rw [gppwEigenU_unitary,one_mul,mul_one]

/-- Entire scalar family for nonzero singular values; zero spectral
columns are identically zero, including at complex exponents. -/
def gppwPolarFactor (t:ℝ) (z:ℂ):ℂ:=if t=0 then 0 else Complex.exp (((z-1)/2)*(Real.log t:ℂ))

lemma gppwPolarFactor_star (t:ℝ) (z:ℂ):
    star (gppwPolarFactor t (star z))=gppwPolarFactor t z:=by
  by_cases ht:t=0
  · simp [gppwPolarFactor,ht]
  · rw [gppwPolarFactor,if_neg ht,gppwPolarFactor,if_neg ht]
    change (starRingEnd ℂ) (Complex.exp (((starRingEnd ℂ z-1)/2)*(Real.log t:ℂ)))=_
    rw [←Complex.exp_conj]
    congr 1
    have h2:(starRingEnd ℂ) (2:ℂ)=2:=by
      rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    simp [map_div₀,Complex.conj_ofReal,h2]

lemma gppwPolarFactor_diff (t:ℝ):Differentiable ℂ (gppwPolarFactor t):=by
  by_cases ht:t=0
  · have he:gppwPolarFactor t=fun _=>0:=by funext w;simp [gppwPolarFactor,ht]
    rw [he];exact differentiable_const _
  · have he:gppwPolarFactor t=fun w=>Complex.exp (((w-1)/2)*(Real.log t:ℂ)):=by funext w;simp [gppwPolarFactor,ht]
    rw [he]
    fun_prop

lemma gppwPolarFactor_norm (t:ℝ) (ht:0<t) (z:ℂ):
    ‖gppwPolarFactor t z‖=t^((z.re-1)/2):=by
  rw [gppwPolarFactor,if_neg ht.ne',Complex.norm_exp,Real.rpow_def_of_pos ht]
  congr 1
  simp [Complex.mul_re,Complex.div_re,Complex.normSq_apply]
  ring

def gppwPolarPower (A:Matrix I I ℂ) (z:ℂ):Matrix I I ℂ:=
  A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)*star (gppwEigenU A)

def gppwPolarStar (A:Matrix I I ℂ) (z:ℂ):Matrix I I ℂ:=
  gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)*star (gppwEigenU A)*star A

lemma gppwPolarStar_eq (A:Matrix I I ℂ) (z:ℂ):gppwPolarStar A z=star (gppwPolarPower A (star z)):=by
  unfold gppwPolarStar gppwPolarPower
  simp only [StarMul.star_mul,star_star,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  have he:star (fun i=>gppwPolarFactor (gppwEigen A i) (star z))=(fun i=>gppwPolarFactor (gppwEigen A i) z):=by
    funext i;exact gppwPolarFactor_star _ _
  rw [he]
  simp only [mul_assoc,Matrix.conjTranspose_conjTranspose]

lemma gppwEigen_zero_column (A:Matrix I I ℂ) (j:I) (hj:gppwEigen A j=0) (i:I):
    (A*gppwEigenU A) i j=0:=by
  have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M j j)) (gppwEigen_diag A)
  let M:=A*gppwEigenU A
  change Complex.re ((star M*M) j j)=(Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)) j j).re at he
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re,hj,Matrix.mul_apply,Complex.re_sum] at he
  have hsum:∑ k:I,‖M k j‖^2=0:=by
    simp only [Matrix.star_apply,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
    exact he
  have hi:‖(A*gppwEigenU A) i j‖^2=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp hsum i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

lemma gppwPolarPower_one (A:Matrix I I ℂ):gppwPolarPower A 1=A:=by
  unfold gppwPolarPower
  have h:A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) 1)=A*gppwEigenU A:=by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hz:gppwEigen A j=0
    · rw [gppwEigen_zero_column A j hz i]
      simp
    · simp [gppwPolarFactor,hz]
  rw [h,mul_assoc,gppwEigenU_unitary',mul_one]

/-- Exact Schatten powers of the analytic family. -/
theorem gppwPolarPower_norm (A:Matrix I I ℂ) (z:ℂ) {q:ℝ} (hq:0<q) (hz:0<z.re):
    (finiteSchatten q (gppwPolarPower A z))^q=(finiteSchatten (q*z.re) A)^(q*z.re):=by
  let C:=A*gppwEigenU A*Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) z)
  have hC:star C*C=Matrix.diagonal (fun i=>(((gppwEigen A i)^z.re:ℝ):ℂ)):=by
    unfold C
    rw [StarMul.star_mul,mul_assoc,←mul_assoc (star (A*gppwEigenU A)),gppwEigen_diag]
    rw [←mul_assoc]
    simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hz0:gppwEigen A i=0
    · simp [hz0,gppwPolarFactor,Real.zero_rpow hz.ne']
    · have hpos:0<gppwEigen A i:=lt_of_le_of_ne (gppwEigen_nonneg A i) (Ne.symm hz0)
      let d:=gppwPolarFactor (gppwEigen A i) z
      change star d*(gppwEigen A i:ℂ)*d=(_ :ℂ)
      rw [mul_comm (star d) (gppwEigen A i:ℂ),mul_assoc,Complex.star_def,
        ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,gppwPolarFactor_norm _ hpos z]
      rw [←Complex.ofReal_mul]
      congr 1
      have hd:(gppwEigen A i^((z.re-1)/2))^2=gppwEigen A i^(z.re-1):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hpos.le]
        congr 1
        push_cast
        ring
      rw [hd]
      calc
        _=gppwEigen A i^(1:ℝ)*gppwEigen A i^(z.re-1):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hpos,show 1+(z.re-1)=z.re by ring]
  change (finiteSchatten q (C*star (gppwEigenU A)))^q=_
  rw [finiteSchatten_unitary_right _ _ (by rw [star_star];exact gppwEigenU_unitary A) hq]
  rw [finiteSchatten_pow_trace _ hq,hC,gppw_cfc_diagonal _ _ (Real.continuous_rpow_const (by positivity))]
  rw [Matrix.trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]
  unfold finiteSchatten
  let v:=∑ i:I, (gppwEigen A i)^(q*z.re/2)
  have hv:0≤v:=Finset.sum_nonneg fun i _=>Real.rpow_nonneg (gppwEigen_nonneg A i) _
  change (∑ i:I, ((gppwEigen A i)^z.re)^(q/2))=(v^(1/(q*z.re)))^(q*z.re)
  rw [←Real.rpow_mul hv,show 1/(q*z.re)*(q*z.re)=1 by field_simp,Real.rpow_one]
  dsimp[v]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Real.rpow_mul (gppwEigen_nonneg A i)]
  congr 1
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWPinching -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {I J:Type*} [Fintype I]

def gppwCutSign (s:I→Bool):I→ℂ:=fun i=>if s i then 1 else -1

def gppwCutMatrix (s:I→Bool):Matrix I I ℂ:=diagonal (gppwCutSign s)

lemma gppwCutSign_sq (s:I→Bool) (i:I):star (gppwCutSign s i)*gppwCutSign s i=1:=by
  cases h:s i <;> simp [gppwCutSign,h]

lemma gppwCutMatrix_star (s:I→Bool):star (gppwCutMatrix s)=gppwCutMatrix s:=by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h:i=j
  · subst j;cases hs:s i <;> simp [gppwCutMatrix,gppwCutSign,hs]
  · simp [gppwCutMatrix,Matrix.diagonal_apply,h,Ne.symm h]

lemma gppwCutMatrix_unitary (s:I→Bool):star (gppwCutMatrix s)*gppwCutMatrix s=1:=by
  rw [gppwCutMatrix_star,gppwCutMatrix,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    cases hs:s i <;> simp [gppwCutSign,hs]
  · simp [Matrix.diagonal_apply,h,Matrix.one_apply_ne h]

lemma gppwCutMatrix_unitary' (s:I→Bool):gppwCutMatrix s*star (gppwCutMatrix s)=1:=by
  rw [gppwCutMatrix_star]
  simpa only [gppwCutMatrix_star] using gppwCutMatrix_unitary s

def gppwCutPinch (s:I→Bool) (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>if s i=s j then A i j else 0

lemma gppwCutPinch_avg (s:I→Bool) (A:Matrix I I ℂ):
    gppwCutPinch s A=(1/2:ℂ)•(A+gppwCutMatrix s*A*star (gppwCutMatrix s)):=by
  rw [gppwCutMatrix_star]
  ext i j
  simp only [gppwCutPinch,Matrix.smul_apply,Matrix.add_apply,gppwCutMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi:s i <;> cases hj:s j <;> simp [gppwCutSign,hi,hj] <;> ring

theorem gppwCutPinch_contract (s:I→Bool) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwCutPinch s A)≤finiteSchatten p A:=by
  have hp':0<p:=zero_lt_one.trans_le hp
  rw [gppwCutPinch_avg,finiteSchatten_smul _ _ hp']
  have htri:=finiteSchatten_triangle A (gppwCutMatrix s*A*star (gppwCutMatrix s)) hp
  rw [finiteSchatten_unitary_right _ _ (by rw [star_star];exact gppwCutMatrix_unitary s) hp',
    finiteSchatten_unitary_left _ _ (gppwCutMatrix_unitary s) hp'] at htri
  rw [show ‖(1/2:ℂ)‖=1/2 by norm_num [Complex.norm_div]]
  linarith

def gppwPartialPinch (g:I→J) (S:Finset J) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>if ∀ k∈S,(g i=k ↔ g j=k) then A i j else 0

lemma gppwPartialPinch_insert (g:I→J) (S:Finset J) (k:J) (A:Matrix I I ℂ):
    gppwPartialPinch g (insert k S) A=
      gppwCutPinch (fun i=>decide (g i=k)) (gppwPartialPinch g S A):=by
  ext i j
  simp only [gppwPartialPinch,gppwCutPinch,Finset.forall_mem_insert,decide_eq_decide]
  by_cases h:(g i=k ↔ g j=k) <;> simp [h]

theorem gppwPartialPinch_contract (g:I→J) (S:Finset J) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwPartialPinch g S A)≤finiteSchatten p A:=by
  induction S using Finset.induction_on with
  | empty =>
    have he:gppwPartialPinch g ∅ A=A:=by ext i j;simp [gppwPartialPinch]
    rw [he]
  | insert k S hk ih=>
    rw [gppwPartialPinch_insert]
    exact (gppwCutPinch_contract _ _ hp).trans ih

def gppwBlockPinch (g:I→J) (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>if g i=g j then A i j else 0

lemma gppwBlockPinch_partial (g:I→J) (A:Matrix I I ℂ):
    gppwBlockPinch g A=gppwPartialPinch g (Finset.univ.image g) A:=by
  ext i j
  simp only [gppwBlockPinch,gppwPartialPinch]
  by_cases h:g i=g j
  · simp [h]
  · have hn:¬∀ k∈Finset.univ.image g,g i=k↔g j=k:=by
      intro he
      exact h ((he (g i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).mp rfl).symm
    rw [if_neg h,if_neg hn]

theorem gppwBlockPinch_contract (g:I→J) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwBlockPinch g A)≤finiteSchatten p A:=by
  rw [gppwBlockPinch_partial]
  exact gppwPartialPinch_contract g _ A hp

def gppwDiag (A:Matrix I I ℂ):Matrix I I ℂ:=gppwBlockPinch id A

theorem gppwDiag_contract (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwDiag A)≤finiteSchatten p A:=gppwBlockPinch_contract id A hp

lemma gppwDiag_star (A:Matrix I I ℂ):gppwDiag (star A)=star (gppwDiag A):=by
  ext i j
  simp only [gppwDiag,gppwBlockPinch,id_eq,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  by_cases h:i=j <;> simp [h,eq_comm]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWTriangular -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {I:Type*} [LinearOrder I]
local instance : DecidableEq I := Classical.decEq _

def gppwOrderSign (i j:I):ℂ:=if i < j then 1 else if j < i then -1 else 0

lemma gppwOrderSign_lt {i j:I} (h : i < j):gppwOrderSign i j=1:=by simp [gppwOrderSign,h]

lemma gppwOrderSign_gt {i j:I} (h : j < i):gppwOrderSign i j=(-1:ℂ):=by simp [gppwOrderSign,h,not_lt_of_ge h.le]

@[simp] lemma gppwOrderSign_self (i:I):gppwOrderSign i i=0:=by simp [gppwOrderSign]

lemma gppwOrderSign_swap (i j:I):gppwOrderSign j i= -gppwOrderSign i j:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_gt h,gppwOrderSign_lt h]
  · simp
  · rw [gppwOrderSign_lt h,gppwOrderSign_gt h];ring

lemma gppwOrderSign_star (i j:I):star (gppwOrderSign i j)=gppwOrderSign i j:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_lt h];simp
  · simp
  · rw [gppwOrderSign_gt h];simp

lemma gppwOrderSign_norm (i j:I):‖gppwOrderSign i j‖≤1:=by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [gppwOrderSign_lt h];simp
  · simp
  · rw [gppwOrderSign_gt h];simp

lemma gppwOrderSign_sq (i j:I) (hne:i≠j):gppwOrderSign i j^2=1:=by
  rcases lt_trichotomy i j with h|h|h
  · simp [gppwOrderSign_lt h]
  · exact False.elim (hne h)
  · simp [gppwOrderSign_gt h]

lemma gppwOrderSign_cotlar (i k j:I):
    gppwOrderSign i k*gppwOrderSign k j=
      gppwOrderSign i j*(gppwOrderSign i k+gppwOrderSign k j)-1+
      (if i=k∧k=j then 1 else 0):=by
  rcases lt_trichotomy i k with hik|rfl|hik
  · rcases lt_trichotomy k j with hkj|rfl|hkj
    · simp [gppwOrderSign_lt hik,gppwOrderSign_lt hkj,gppwOrderSign_lt (hik.trans hkj),hik.ne]
      <;> ring
    · simp [gppwOrderSign_lt hik,hik.ne]
    · rw [gppwOrderSign_lt hik,gppwOrderSign_gt hkj]
      simp [hik.ne]
  · rcases eq_or_ne i j with rfl|h
    · simp
    · simp [h,←pow_two,gppwOrderSign_sq i j h]
  · rcases lt_trichotomy k j with hkj|rfl|hkj
    · rw [gppwOrderSign_gt hik,gppwOrderSign_lt hkj]
      simp [Ne.symm hik.ne]
    · simp [gppwOrderSign_gt hik,Ne.symm hik.ne]
    · simp [gppwOrderSign_gt hik,gppwOrderSign_gt hkj,gppwOrderSign_gt (hkj.trans hik),Ne.symm hik.ne]
      <;> ring

variable [Fintype I]

def gppwSignSchur (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>gppwOrderSign i j*A i j

lemma gppwSignSchur_star (A:Matrix I I ℂ):gppwSignSchur (star A)=-(star (gppwSignSchur A)):=by
  ext i j
  change gppwOrderSign i j*star (A j i)= -star (gppwOrderSign j i*A j i)
  rw [gppwOrderSign_swap j i,StarMul.star_mul,gppwOrderSign_star]
  ring

lemma gppwSignSchur_add (A B:Matrix I I ℂ):gppwSignSchur (A+B)=gppwSignSchur A+gppwSignSchur B:=by
  ext i j
  simp [gppwSignSchur,mul_add,Matrix.add_apply]

theorem gppwSignSchur_cotlar (A B:Matrix I I ℂ):
    gppwSignSchur A*gppwSignSchur B=
      gppwSignSchur (gppwSignSchur A*B+A*gppwSignSchur B)-A*B+gppwDiag A*gppwDiag B:=by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,gppwSignSchur,Matrix.mul_apply,gppwDiag,gppwBlockPinch,id_eq]
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he:=gppwOrderSign_cotlar i k j
  calc
    _=(gppwOrderSign i k*gppwOrderSign k j)*(A i k*B k j):=by ring
    _=_:=by
      rw [he]
      by_cases hik:i=k <;> by_cases hkj:k=j <;> simp [hik,hkj] <;> (try split_ifs) <;> ring

lemma gppw_schatten_two_entry (A:Matrix I I ℂ):
    (finiteSchatten 2 A)^2=∑ i: I,∑ j: I,‖A i j‖^2:=by
  have h:=finiteSchatten_pow_trace A (p:=2) (by norm_num)
  rw [show (2:ℝ)/2=1 by norm_num] at h
  simp only [Real.rpow_one] at h
  rw [cfc_id' ℝ (star A*A) (IsSelfAdjoint.star_mul_self A)] at h
  rw [Real.rpow_two] at h
  rw [h]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem gppwSignSchur_two (A:Matrix I I ℂ):
    finiteSchatten 2 (gppwSignSchur A)≤finiteSchatten 2 A:=by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (finiteSchatten_nonneg _ _)
  rw [gppw_schatten_two_entry,gppw_schatten_two_entry]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [gppwSignSchur,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_right (gppwOrderSign_norm i j) (norm_nonneg (A i j))) _

/-- The Schatten-p Cotlar recursion has a dimension-free constant. -/
theorem gppwSignSchur_double {p C:ℝ} (hp:1≤p) (hC:0≤C)
    (h:∀ A:Matrix I I ℂ,finiteSchatten p (gppwSignSchur A)≤C*finiteSchatten p A)
    (A:Matrix I I ℂ):
    finiteSchatten (2*p) (gppwSignSchur A)≤(4*C+2)*finiteSchatten (2*p) A:=by
  let H:=gppwSignSchur A
  let X:=finiteSchatten (2*p) H
  let Y:=finiteSchatten (2*p) A
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hp2:0<2*p:=by positivity
  have hX:0≤X:=finiteSchatten_nonneg _ _
  have hY:0≤Y:=finiteSchatten_nonneg _ _
  have hh:=gppwSignSchur_cotlar A (star A)
  rw [gppwSignSchur_star] at hh
  change H*(-star H)=gppwSignSchur (H*star A+A*(-star H))-A*star A+gppwDiag A*gppwDiag (star A) at hh
  have hhh:-(H*star H)=gppwSignSchur (H*star A+A*(-star H))+ (-(A*star A))+gppwDiag A*star (gppwDiag A):=by
    rw [←mul_neg,←gppwDiag_star]
    simpa [sub_eq_add_neg] using hh
  have hneg (B:Matrix I I ℂ) (q:ℝ) (hq:0<q):finiteSchatten q (-B)=finiteSchatten q B:=by
    rw [←neg_one_smul ℂ B,finiteSchatten_smul _ _ hq]
    simp
  have hhsq:finiteSchatten p (-(H*star H))=X^2:=by
    rw [hneg _ _ hp0,gppw_schatten_reverse_square _ hp0]
  have h1:finiteSchatten p (H*star A+A*(-star H))≤4*X*Y:=by
    have h1a:=gppw_product_holder H (star A) hp
    have h1b:=gppw_product_holder A (-star H) hp
    rw [finiteSchatten_star_eq A hp2] at h1a
    rw [hneg _ _ hp2,finiteSchatten_star_eq H hp2] at h1b
    have htri:=finiteSchatten_triangle (H*star A) (A*(-star H)) hp
    change finiteSchatten p (H*star A)≤2*X*Y at h1a
    change finiteSchatten p (A*(-star H))≤2*Y*X at h1b
    linarith
  have h2:finiteSchatten p (-(A*star A))=Y^2:=by
    rw [hneg _ _ hp0,gppw_schatten_reverse_square _ hp0]
  have h3:finiteSchatten p (gppwDiag A*star (gppwDiag A))≤Y^2:=by
    rw [gppw_schatten_reverse_square _ hp0]
    exact pow_le_pow_left₀ (finiteSchatten_nonneg _ _) (gppwDiag_contract A (by linarith)) _
  have hy:finiteSchatten p (gppwSignSchur (H*star A+A*(-star H)))≤4*C*X*Y:=
    (h _).trans (by have hh:=mul_le_mul_of_nonneg_left h1 hC; nlinarith)
  have htri1:=finiteSchatten_triangle (gppwSignSchur (H*star A+A*(-star H))) (-(A*star A)) hp
  have htri2:=finiteSchatten_triangle (gppwSignSchur (H*star A+A*(-star H))+ (-(A*star A))) (gppwDiag A*star (gppwDiag A)) hp
  rw [←hhh,hhsq] at htri2
  have hmain:X^2≤4*C*X*Y+2*Y^2:=by linarith
  change X≤(4*C+2)*Y
  by_contra! hn
  have hXY:0<X:=lt_of_le_of_lt (mul_nonneg (by linarith) hY) hn
  have hplus:2*Y<X:=by nlinarith [mul_nonneg hC hY]
  nlinarith [mul_pos hXY (sub_pos.mpr hn),mul_nonneg hY (sub_nonneg.mpr hplus.le)]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWFreeWords -/

@[expose] public section
namespace R407
open FreeGroup Finset
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Reduced words have no adjacent inverse letters. -/
def gppwClean (w:List Letter):Prop:=w.IsChain (fun a b=>b≠flipLetter a)

lemma gppw_reduce_clean (w:List Letter):gppwClean (FreeGroup.reduce w):=by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l₁ l₂ h hab
  subst b
  rcases a with ⟨a,e⟩
  exact FreeGroup.reduce.not (by simpa [flipLetter] using h)

lemma gppw_clean_reduce (w:List Letter) (hw:gppwClean w):FreeGroup.reduce w=w:=by
  induction w with
  | nil=>rfl
  | cons a as ih =>
    have ha:=show as.IsChain (fun a b=>b≠flipLetter a) from hw.tail
    rw [FreeGroup.reduce.cons,ih ha]
    cases as with
    | nil=>rfl
    | cons b bs =>
      have hn:b≠flipLetter a:=(List.isChain_cons_cons.mp hw).1
      rcases a with ⟨a,e⟩
      rcases b with ⟨b,f⟩
      cases e <;> cases f <;> by_cases h:a=b <;> simp_all [flipLetter]

lemma gppw_toWord_clean (g:FreeRankTwo):gppwClean g.toWord:=by
  rw [←FreeGroup.reduce_toWord g]
  exact gppw_reduce_clean _

lemma gppw_clean_invRev (w:List Letter) (hw:gppwClean w):gppwClean (FreeGroup.invRev w):=by
  have h:FreeGroup.reduce (FreeGroup.invRev w)=FreeGroup.invRev w:=by rw [FreeGroup.reduce_invRev,gppw_clean_reduce w hw]
  rw [←h]
  exact gppw_reduce_clean _

def gppwLcp : List Letter→List Letter→ℕ
  | a::as,b::bs=>if a=b then 1+gppwLcp as bs else 0
  | _,_=>0

lemma gppwLcp_le_left (a b:List Letter):gppwLcp a b≤a.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [gppwLcp]
  | cons a as ih =>
    cases b with
    | nil=>simp [gppwLcp]
    | cons b bs =>
      by_cases h:a=b
      · have hi:=ih bs
        simp [gppwLcp,h]
        omega
      · simp [gppwLcp,h]

lemma gppwLcp_le_right (a b:List Letter):gppwLcp a b≤b.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [gppwLcp]
  | cons a as ih =>
    cases b with
    | nil=>simp [gppwLcp]
    | cons b bs =>
      by_cases h:a=b
      · have hi:=ih bs
        simp [gppwLcp,h]
        omega
      · simp [gppwLcp,h]

lemma gppwLcp_self (w:List Letter):gppwLcp w w=w.length:=by
  induction w with
  | nil=>rfl
  | cons a as ih=>simp [gppwLcp,ih,Nat.add_comm]

/-- Exact cancellation length for two true reduced words: remove twice
their common initial length. -/
theorem gppw_reduce_length_lcp (a b:List Letter) (ha:gppwClean a) (hb:gppwClean b):
    (FreeGroup.reduce (FreeGroup.invRev a++b)).length=a.length+b.length-2*gppwLcp a b:=by
  induction a generalizing b with
  | nil =>
    simp [gppwLcp,gppw_clean_reduce b hb]
  | cons a as ih =>
    cases b with
    | nil =>
      rw [List.append_nil,gppw_clean_reduce _ (gppw_clean_invRev _ ha)]
      simp [gppwLcp]
    | cons b bs =>
      by_cases he:a=b
      · subst b
        have hstep:FreeGroup.Red.Step (FreeGroup.invRev (a::as)++a::bs) (FreeGroup.invRev as++bs):=by
          rw [FreeGroup.invRev_cons,List.append_assoc]
          rcases a with ⟨a,e⟩
          exact FreeGroup.Red.Step.cons_not_rev.append_left
        rw [FreeGroup.reduce.Step.eq hstep, ih bs ha.tail hb.tail]
        simp [gppwLcp]
        have h1:=gppwLcp_le_left as bs
        have h2:=gppwLcp_le_right as bs
        omega
      · have hclean:gppwClean (FreeGroup.invRev (a::as)++b::bs):=by
          apply List.IsChain.append (gppw_clean_invRev _ ha) hb
          intro x hx y hy
          rw [FreeGroup.invRev_cons] at hx
          have hx':x=flipLetter a:=by
            have hrev:FreeGroup.invRev [a]=[flipLetter a]:=by rcases a with ⟨a,e⟩;rfl
            rw [hrev,List.getLast?_append_cons] at hx
            exact (by simpa using hx : flipLetter a=x).symm
          have hy':y=b:=by exact (by simpa using hy : b=y).symm
          subst x;subst y
          rw [flipLetter_flip]
          exact Ne.symm he
        rw [gppw_clean_reduce _ hclean]
        simp [gppwLcp,he]

/-- The actual group distance |ts⁻¹| comes from the longest common prefix of
the inverse reduced words. -/
theorem gppw_norm_lcp (t s:FreeRankTwo):
    FreeGroup.norm (t*s⁻¹)=FreeGroup.norm t+FreeGroup.norm s-
      2*gppwLcp t⁻¹.toWord s⁻¹.toWord:=by
  have h:=gppw_reduce_length_lcp t⁻¹.toWord s⁻¹.toWord (gppw_toWord_clean t⁻¹) (gppw_toWord_clean s⁻¹)
  rw [←FreeGroup.toWord_inv,inv_inv,←FreeGroup.toWord_mul] at h
  simpa [FreeGroup.norm] using h

lemma gppw_i_phase (t s:FreeRankTwo):
    freePhaseSymbol Complex.I (t*s⁻¹)=
      Complex.I^(FreeGroup.norm t)*Complex.I^(FreeGroup.norm s)*(-1:ℂ)^gppwLcp t⁻¹.toWord s⁻¹.toWord:=by
  let n:=FreeGroup.norm t+FreeGroup.norm s
  let k:=gppwLcp t⁻¹.toWord s⁻¹.toWord
  have hk1:k≤FreeGroup.norm t:=by simpa [k,FreeGroup.norm] using gppwLcp_le_left t⁻¹.toWord s⁻¹.toWord
  have hk2:k≤FreeGroup.norm s:=by simpa [k,FreeGroup.norm] using gppwLcp_le_right t⁻¹.toWord s⁻¹.toWord
  have hk:2*k≤n:=by dsimp[n];omega
  rw [freePhaseSymbol,gppw_norm_lcp,←pow_add]
  change Complex.I^(n-2*k)=Complex.I^n*(-1:ℂ)^k
  have hpow:Complex.I^(2*k)=(-1:ℂ)^k:=by rw [pow_mul,Complex.I_sq]
  have hh:Complex.I^(n-2*k)*(-1:ℂ)^k=Complex.I^n:=by rw [←hpow,←pow_add,Nat.sub_add_cancel hk]
  have hs:(-1:ℂ)^k*(-1:ℂ)^k=1:=by rw [←mul_pow];norm_num
  calc
    _=Complex.I^(n-2*k)*((-1:ℂ)^k*(-1:ℂ)^k):=by rw [hs,mul_one]
    _=_:=by rw [←mul_assoc,hh]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWRadialCore -/

@[expose] public section
namespace R407
open scoped BigOperators InnerProductSpace
open Finset FreeGroup
noncomputable section
abbrev GPPWOp := GroupHilbert FreeRankTwo →L[ℂ] GroupHilbert FreeRankTwo
def gppwRadialOp (n:ℕ) : GPPWOp := ∑ g ∈ wordShell n, leftRegular g
def gppwAdjacency : GPPWOp := ∑ a:Letter, leftRegular (letter a)

lemma gppwRadial_zero : gppwRadialOp 0 = 1 := by simp [gppwRadialOp,wordShell,leftRegular_one]
lemma gppwLetter_injective : Function.Injective letter := by
  intro a b hab
  have := congrArg FreeGroup.toWord hab
  simpa [toWord_letter] using this
lemma gppwRadial_one : gppwRadialOp 1 = gppwAdjacency := by
  have hh : wordShell 1 = (Finset.univ : Finset Letter).image letter := by
    ext w
    rw [mem_wordShell,Finset.mem_image]
    constructor
    · intro hw
      rcases (wordBall_one_mem w).mp ((mem_wordBall _ _).mpr hw.le) with rfl | ⟨a,rfl⟩
      · simp at hw
      · simp
    · rintro ⟨a,ha,rfl⟩
      exact norm_letter a
  rw [gppwRadialOp,hh,Finset.sum_image]
  · rfl
  · exact fun a ha b hb h => gppwLetter_injective h

lemma gppw_good_sum (u:FreeRankTwo) :
    (∑ a ∈ Finset.univ.filter (fun a:Letter => goodLetter a u), leftRegular (letter a*u)) =
      ∑ w ∈ children u,leftRegular w := by
  unfold children
  rw [Finset.sum_image]
  exact fun a ha b hb h => gppwLetter_injective (mul_right_cancel h)

lemma gppw_bad_filter {u w:FreeRankTwo} (hw:w∈children u) :
    ∃ a:Letter, (Finset.univ.filter (fun b:Letter => ¬goodLetter b w))={a} ∧ letter a*w=u := by
  obtain ⟨b,hb,rfl⟩ := mem_children.mp hw
  refine ⟨flipLetter b,?_,?_⟩
  · ext a
    simp [goodLetter,(goodLetter_iff _ _).mp hb]
    constructor
    · intro h
      rw [h,flipLetter_flip]
    · intro h
      rw [h,flipLetter_flip]
  · rw [← letter_inv,← mul_assoc,inv_mul_cancel,one_mul]

lemma gppw_bad_sum {u w:FreeRankTwo} (hw:w∈children u) :
    (∑ a ∈ Finset.univ.filter (fun a:Letter => ¬ goodLetter a w),leftRegular (letter a*w)) =
      leftRegular u := by
  obtain ⟨a,ha,h⟩ := gppw_bad_filter hw
  simp [ha,h]

lemma gppw_children_sum (U:Finset FreeRankTwo) (f:FreeRankTwo→GPPWOp) :
    ∑ u ∈ allChildren U,f u = ∑ v ∈ U,∑ u ∈ children v,f u := by
  unfold allChildren
  rw [Finset.sum_biUnion]
  intro u hu v hv huv
  exact Finset.disjoint_left.mpr (fun w h1 h2 => huv (child_parent_unique h1 h2))

lemma gppw_radial_recurrence (n:ℕ) :
    gppwAdjacency*gppwRadialOp (n+1) =
      gppwRadialOp (n+2)+(if n=0 then (4:ℕ) else 3) • gppwRadialOp n := by
  unfold gppwAdjacency gppwRadialOp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,← leftRegular_mul]
  rw [Finset.sum_comm]
  have hsplit (u:FreeRankTwo) :
      (∑ a:Letter,leftRegular (letter a*u)) =
      (∑ a∈Finset.univ.filter (fun a:Letter => goodLetter a u),leftRegular (letter a*u))+
      (∑ a∈Finset.univ.filter (fun a:Letter => ¬ goodLetter a u),leftRegular (letter a*u)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit,gppw_good_sum]
  rw [Finset.sum_add_distrib,← gppw_children_sum]
  change (∑ g∈wordShell (n+2),leftRegular g)+_ = _
  congr 1
  change ∑ u∈allChildren (wordShell n),∑ a∈Finset.univ.filter (fun a:Letter => ¬goodLetter a u),leftRegular (letter a*u) = _
  rw [gppw_children_sum]
  calc
    _ = ∑ v∈wordShell n, (children v).card • leftRegular v := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_congr rfl (fun w hw => gppw_bad_sum hw),Finset.sum_const]
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [children_card]
      congr 1
      have h := (mem_wordShell n v).mp hv
      have hvn : v=1 ↔ n=0 := by
        rw [← h,FreeGroup.norm_eq_zero]
      split_ifs <;> tauto

lemma gppw_adjacency_star : star gppwAdjacency = gppwAdjacency := by
  unfold gppwAdjacency
  rw [star_sum]
  simp_rw [leftRegular_star,letter_inv]
  let e : Letter ≃ Letter := ⟨flipLetter,flipLetter,flipLetter_flip,flipLetter_flip⟩
  exact e.sum_comp (fun a => leftRegular (letter a))
lemma gppw_adj_norm_le : ‖gppwAdjacency‖≤4 := by
  unfold gppwAdjacency
  calc
    ‖∑ a:Letter,leftRegular (letter a)‖ ≤ ∑ a:Letter,‖leftRegular (letter a)‖ := norm_sum_le _ _
    _ ≤ ∑ a:Letter,(1:ℝ) := Finset.sum_le_sum (fun a ha => (shiftIso (letter a)).norm_toContinuousLinearMap_le)
    _ = 4 := by norm_num [Letter,Fintype.card_prod]

def gppwRadialCoeffs (n:ℕ) : FreeRankTwo →₀ ℂ :=
  ∑ g∈wordShell n,Finsupp.single g 1
@[simp] lemma gppwRadialCoeffs_apply (n:ℕ) (t:FreeRankTwo) :
    gppwRadialCoeffs n t = if t∈wordShell n then 1 else 0 := by
  classical
  unfold gppwRadialCoeffs
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply,Finset.sum_ite_eq']

lemma gppw_groupAlgebraOp_linear : ∃ T : (FreeRankTwo→₀ℂ)→ₗ[ℂ] GPPWOp, ∀ f,T f=groupAlgebraOp f := by
  refine ⟨Finsupp.lsum ℂ (fun g:FreeRankTwo => LinearMap.smulRight (LinearMap.id) (leftRegular g)),?_⟩
  intro f
  rfl

lemma gppwGroupOp_sum {I:Type*} (S:Finset I) (f:I→FreeRankTwo→₀ℂ) :
    groupAlgebraOp (∑ i∈S,f i) = ∑ i∈S,groupAlgebraOp (f i) := by
  obtain ⟨T,hT⟩ := gppw_groupAlgebraOp_linear
  simp_rw [← hT,map_sum]
lemma gppwGroupOp_smul (z:ℂ) (f:FreeRankTwo→₀ℂ) :
    groupAlgebraOp (z•f) = z•groupAlgebraOp f := by
  obtain ⟨T,hT⟩ := gppw_groupAlgebraOp_linear
  simp_rw [← hT,map_smul]

lemma gppwRadialCoeffs_op (n:ℕ) : groupAlgebraOp (gppwRadialCoeffs n)=gppwRadialOp n := by
  unfold gppwRadialCoeffs gppwRadialOp
  rw [gppwGroupOp_sum]
  apply Finset.sum_congr rfl
  intro g hg
  simp [groupAlgebraOp,Finsupp.sum_single_index]

lemma gppwRadialCoeffs_phase (n:ℕ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (gppwRadialCoeffs n) =
      Complex.I^n • gppwRadialCoeffs n := by
  ext t
  rw [fourierCoefficients_apply,Finsupp.smul_apply]
  simp only [gppwRadialCoeffs_apply,smul_eq_mul]
  by_cases ht:t∈wordShell n
  · simp [ht,freePhaseSymbol,(mem_wordShell _ _).mp ht]
  · simp [ht]

lemma gppwRadial_trace (n:ℕ) : groupVectorTrace (gppwRadialOp n) = if n=0 then 1 else 0 := by
  rw [← gppwRadialCoeffs_op,groupVectorTrace_groupAlgebra,gppwRadialCoeffs_apply]
  simp [mem_wordShell,eq_comm]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWRadialPolynomial -/

@[expose] public section
namespace R407
open scoped BigOperators InnerProductSpace
open Polynomial
noncomputable section

/-- Monic polynomial recurrence for the actual radial words. -/
def gppwQ : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2-4
  | n+3 => X*gppwQ (n+2)-3*gppwQ (n+1)

lemma gppwQ_recurrence (n:ℕ) :
    X*gppwQ (n+1)=gppwQ (n+2)+(if n=0 then 4 else 3)*gppwQ n := by
  cases n with
  | zero => simp [gppwQ]; ring
  | succ n =>
    change X*gppwQ (n+2)=X*gppwQ (n+2)-3*gppwQ (n+1)+3*gppwQ (n+1)
    ring

lemma gppwQ_mul_X_span (n:ℕ) :
    X*gppwQ n ∈ Submodule.span ℝ (Set.range gppwQ) := by
  let S := Submodule.span ℝ (Set.range gppwQ)
  have hQ (k:ℕ):gppwQ k ∈ S := Submodule.subset_span ⟨k,rfl⟩
  cases n with
  | zero => simpa [gppwQ] using hQ 1
  | succ n =>
    rw [gppwQ_recurrence]
    apply S.add_mem (hQ (n+2))
    have h : (if n=0 then 4 else 3 : ℝ[X]) = C (if n=0 then 4 else 3 : ℝ) := by
      split_ifs <;> symm <;> exact map_ofNat _ _
    rw [h,← Polynomial.smul_eq_C_mul]
    exact S.smul_mem _ (hQ n)

lemma gppwQ_span : Submodule.span ℝ (Set.range gppwQ) = ⊤ := by
  let S := Submodule.span ℝ (Set.range gppwQ)
  have hmul (p:ℝ[X]) (hp:p∈S) : X*p∈S := by
    apply Submodule.span_induction (p:=fun a _=> X*a∈S) ?_ ?_ ?_ ?_ hp
    · rintro a ⟨n,rfl⟩
      exact gppwQ_mul_X_span n
    · simp
    · intro a b ha hb hA hB
      rw [mul_add]
      exact S.add_mem hA hB
    · intro c a ha hA
      rw [mul_smul_comm]
      exact S.smul_mem c hA
  have hpw (n:ℕ): (X:ℝ[X])^n∈S := by
    induction n with
    | zero => exact Submodule.subset_span ⟨0,by simp [gppwQ]⟩
    | succ n ih => rw [pow_succ']; exact hmul _ ih
  apply top_unique
  intro p hp
  clear hp
  induction p using Polynomial.induction_on' with
  | add a b ha hb => exact S.add_mem ha hb
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul]
    exact S.smul_mem c (hpw n)

lemma gppwQ_aeval (n:ℕ) : (aeval gppwAdjacency) (gppwQ n) = gppwRadialOp n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [gppwQ,gppwRadial_zero]
    | succ n =>
      cases n with
      | zero => simp [gppwQ,gppwRadial_one]
      | succ n =>
        have h := gppw_radial_recurrence n
        have h1 := ih (n+1) (by omega)
        have h0 := ih n (by omega)
        rw [show gppwQ (n+2)=X*gppwQ (n+1)-(if n=0 then (4:ℝ[X]) else 3)*gppwQ n by
          rw [gppwQ_recurrence]; abel]
        rw [map_sub,map_mul,aeval_X,h1,map_mul,h0]
        have hcast : (aeval gppwAdjacency) (if n=0 then (4:ℝ[X]) else 3) =
          (if n=0 then (4:ℕ) else 3) • (1:GPPWOp) := by
          split_ifs <;> simp [nsmul_eq_mul,map_ofNat]
        rw [hcast,smul_mul_assoc,one_mul, h]
        abel

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWKestenPoly -/

@[expose] public section
namespace R407
open Polynomial
noncomputable section

def gppwSqrt : ℝ := Real.sqrt 3
lemma gppwSqrt_pos : 0<gppwSqrt := Real.sqrt_pos.2 (by norm_num)
lemma gppwSqrt_sq : gppwSqrt^2=3 := Real.sq_sqrt (by norm_num)
lemma gppwSqrt_le_two : gppwSqrt≤2 := by nlinarith [gppwSqrt_sq,gppwSqrt_pos]

def gppwP (n:ℕ) (x:ℝ) : ℝ :=
  (gppwQ n).eval (2*gppwSqrt*x)/gppwSqrt^n

@[simp] lemma gppwP_zero (x:ℝ) : gppwP 0 x=1 := by simp [gppwP,gppwQ]
@[simp] lemma gppwP_one (x:ℝ) : gppwP 1 x=2*x := by
  simp [gppwP,gppwQ]
  field_simp [gppwSqrt_pos.ne'] <;> ring
@[simp] lemma gppwP_two (x:ℝ) : gppwP 2 x=4*x^2-4/3 := by
  simp [gppwP,gppwQ,gppwSqrt_sq]
  nlinarith [gppwSqrt_sq, show (2*gppwSqrt*x)^2=12*x^2 by
    rw [mul_pow,mul_pow,gppwSqrt_sq]; ring]
lemma gppwP_rec (n:ℕ) (x:ℝ) :
    gppwP (n+3) x = 2*x*gppwP (n+2) x - gppwP (n+1) x := by
  unfold gppwP
  simp only [gppwQ,eval_sub,eval_mul,eval_X,eval_ofNat]
  rw [show gppwSqrt^(n+3) = gppwSqrt^(n+1)*3 by
    rw [show n+3=(n+1)+2 by omega,pow_add,gppwSqrt_sq],
    show gppwSqrt^(n+2)=gppwSqrt^(n+1)*gppwSqrt by
      rw [show n+2=(n+1)+1 by omega,pow_succ]]
  field_simp [gppwSqrt_pos.ne']
  ring_nf
  rw [gppwSqrt_sq]
  ring

lemma gppwP_continuous (n:ℕ) : Continuous (gppwP n) := by
  unfold gppwP
  fun_prop

lemma gppw_sin_rec (k θ:ℝ) :
    Real.sin ((k+1)*θ) = 2*Real.cos θ*Real.sin (k*θ)-Real.sin ((k-1)*θ) := by
  rw [add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
  ring
lemma gppwP_trig (n:ℕ) (θ:ℝ) :
    gppwP (n+2) (Real.cos θ)*Real.sin θ =
      Real.sin (((n:ℝ)+3)*θ)-1/3*Real.sin (((n:ℝ)+1)*θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      norm_num
      rw [Real.sin_three_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ,show Real.sin θ^2*Real.sin θ+Real.cos θ^2*Real.sin θ=Real.sin θ by
        linear_combination Real.sin θ * (Real.sin_sq_add_cos_sq θ)]
    | succ n =>
      cases n with
      | zero =>
        simp only [Nat.cast_one,show 1+2=3 by norm_num,show (1:ℝ)+3=4 by norm_num,show (1:ℝ)+1=2 by norm_num]
        have h0 := ih 0 (by omega)
        simp only [Nat.cast_zero,zero_add] at h0
        rw [show (3:ℕ)=0+3 by omega,gppwP_rec]
        simp only [Nat.zero_add,gppwP_one]
        rw [sub_mul, mul_assoc,h0]
        have h := gppw_sin_rec 3 θ
        have h2 := gppw_sin_rec 1 θ
        norm_num at h h2 ⊢
        nlinarith [Real.sin_two_mul θ]
      | succ n =>
        simp only [Nat.cast_succ]
        rw [show n+1+1+2=(n+1)+3 by omega,gppwP_rec]
        have h1 := ih (n+1) (by omega)
        have h0 := ih n (by omega)
        rw [sub_mul,mul_assoc,h1]
        rw [show n+1+1=n+2 by omega,h0]
        have hA := gppw_sin_rec ((n:ℝ)+4) θ
        have hB := gppw_sin_rec ((n:ℝ)+2) θ
        push_cast at h1 ⊢
        ring_nf at h1 h0 hA hB ⊢
        nlinarith [h1,h0,hA,hB]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWKestenMoments -/

@[expose] public section
namespace R407
open scoped BigOperators
open MeasureTheory intervalIntegral
noncomputable section

def gppwD (θ:ℝ) : ℝ := 4-3*Real.cos θ^2
lemma gppwD_ge (θ:ℝ) : 1≤gppwD θ := by
  unfold gppwD
  nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
lemma gppwD_pos (θ:ℝ) : 0<gppwD θ := lt_of_lt_of_le zero_lt_one (gppwD_ge θ)
lemma gppwD_cont : Continuous gppwD := by unfold gppwD; fun_prop

def gppwWeight (θ:ℝ) : ℝ := Real.sin θ^2/gppwD θ
lemma gppwWeight_cont : Continuous gppwWeight := by
  unfold gppwWeight
  exact (Real.continuous_sin.pow _).div gppwD_cont (fun θ=>(gppwD_pos θ).ne')
lemma gppwWeight_nonneg (θ:ℝ) : 0≤gppwWeight θ :=
  div_nonneg (sq_nonneg _) (gppwD_pos _).le
lemma gppwWeight_le_one (θ:ℝ) : gppwWeight θ≤1 := by
  unfold gppwWeight
  rw [div_le_one (gppwD_pos θ)]
  nlinarith [gppwD_ge θ,Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)]

def gppwJ (n:ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*θ)/gppwD θ
lemma gppwJcont (n:ℕ) : Continuous (fun θ:ℝ=>Real.cos ((n:ℝ)*θ)/gppwD θ) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div gppwD_cont
    (fun θ=>(gppwD_pos θ).ne')
lemma gppwJ_integrable (n:ℕ) : IntervalIntegrable (fun θ:ℝ=>Real.cos ((n:ℝ)*θ)/gppwD θ)
    volume 0 Real.pi := (gppwJcont n).intervalIntegrable _ _
lemma gppwJ_bounded (n:ℕ) : |gppwJ n|≤Real.pi := by
  unfold gppwJ
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi) (f:=fun θ=>Real.cos ((n:ℝ)*θ)/gppwD θ) (C:=1) (by
    intro θ hθ
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (gppwD_pos θ),div_le_one (gppwD_pos θ)]
    exact (Real.abs_cos_le_one _).trans (gppwD_ge θ))
  simpa [abs_of_pos Real.pi_pos] using h

lemma gppw_cos_integral_zero (n:ℕ) (hn:0<n) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*θ))=0 := by
  have hne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have h := intervalIntegral.integral_comp_mul_right (f:=Real.cos) (a:=0) (b:=Real.pi) hne
  -- scaled antiderivative
  rw [integral_cos,zero_mul,Real.sin_zero,sub_zero,mul_comm Real.pi,Real.sin_nat_mul_pi,smul_zero] at h
  simpa only [mul_comm] using h

lemma gppwD_double (θ:ℝ) : gppwD θ = 5/2 - 3/2*Real.cos (2*θ) := by
  unfold gppwD
  rw [Real.cos_two_mul]
  ring
lemma gppw_cos_prod (a b:ℝ) :
    2*Real.cos a*Real.cos b=Real.cos (a+b)+Real.cos (a-b) := by
  rw [Real.cos_add,Real.cos_sub]
  ring

lemma gppwJ_rec (n:ℕ) :
    10*gppwJ (n+2)=3*(gppwJ n+gppwJ (n+4)) := by
  have h (θ:ℝ) :
      10*(Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ) =
        4*Real.cos ((↑(n+2):ℝ)*θ)+
        3*(Real.cos ((n:ℝ)*θ)/gppwD θ+Real.cos ((↑(n+4):ℝ)*θ)/gppwD θ) := by
    have hc := gppw_cos_prod ((↑(n+2):ℝ)*θ) (2*θ)
    push_cast at hc ⊢
    rw [show ((n:ℝ)+2)*θ+2*θ=((n:ℝ)+4)*θ by ring,
      show ((n:ℝ)+2)*θ-2*θ=(n:ℝ)*θ by ring] at hc
    field_simp [(gppwD_pos θ).ne']
    rw [gppwD_double]
    have hcomm : Real.cos (θ*((n:ℝ)+4)) = Real.cos (((n:ℝ)+4)*θ) := by rw [mul_comm θ]
    nlinarith [hc,hcomm]
  have hi := congrArg (fun f:ℝ→ℝ => ∫ x in (0:ℝ)..Real.pi,f x) (funext h)
  rw [intervalIntegral.integral_const_mul] at hi
  have hc : IntervalIntegrable (fun θ:ℝ=>Real.cos ((↑(n+2):ℝ)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add (hc.const_mul 4)
    (((gppwJ_integrable n).add (gppwJ_integrable (n+4))).const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    gppw_cos_integral_zero _ (by omega),
    intervalIntegral.integral_add (gppwJ_integrable n) (gppwJ_integrable (n+4))] at hi
  simpa [gppwJ] using hi

lemma gppwJ_boundary :
    7*gppwJ 1=3*gppwJ 3 := by
  have h (θ:ℝ) :
      7*(Real.cos θ/gppwD θ) =
      4*Real.cos θ+3*(Real.cos (3*θ)/gppwD θ) := by
    have hc:=gppw_cos_prod θ (2*θ)
    rw [show θ+2*θ=3*θ by ring,show θ-2*θ= -θ by ring,Real.cos_neg] at hc
    field_simp [(gppwD_pos θ).ne']
    rw [gppwD_double]
    nlinarith
  have hi:=congrArg (fun f:ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,f θ) (funext h)
  have hi3 : IntervalIntegrable (fun θ:ℝ=>Real.cos (3*θ)/gppwD θ) volume 0 Real.pi := by
    simpa using gppwJ_integrable 3
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((Real.continuous_cos.intervalIntegrable 0 Real.pi).const_mul 4)
    (hi3.const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,Real.sin_pi,Real.sin_zero] at hi
  simpa [gppwJ] using hi

lemma gppwJ_geometric (n:ℕ) : gppwJ (n+2) = gppwJ n/3 := by
  let D (k:ℕ) := gppwJ (n+2*k+2)-gppwJ (n+2*k)/3
  have hrec (k:ℕ) : D (k+1)=3*D k := by
    unfold D
    rw [show n+2*(k+1)+2=n+2*k+4 by omega,show n+2*(k+1)=n+2*k+2 by omega]
    linarith [gppwJ_rec (n+2*k)]
  have hp (k:ℕ): D k=(3:ℝ)^k*D 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hrec,ih,pow_succ]; ring
  have hb (k:ℕ): |D k|≤ Real.pi+Real.pi/3 := by
    unfold D
    calc |gppwJ (n+2*k+2)-gppwJ (n+2*k)/3| ≤ |gppwJ (n+2*k+2)|+|gppwJ (n+2*k)/3| := abs_sub _ _
      _ ≤ _ := by rw [abs_div,abs_of_pos (by norm_num:0<(3:ℝ))]; linarith [gppwJ_bounded (n+2*k+2),gppwJ_bounded (n+2*k)]
  have hz : D 0=0 := by
    by_contra hne
    have hpos : 0 < |D 0| := abs_pos.mpr hne
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((Real.pi+Real.pi/3) / |D 0|) (by norm_num:1<(3:ℝ))
    have hbound := hb k
    rw [hp,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤3^k)] at hbound
    have hbig := (div_lt_iff₀ hpos).mp hk
    linarith
  simpa [D] using sub_eq_zero.mp hz
lemma gppwJ_one_zero : gppwJ 1=0 := by
  linarith [gppwJ_boundary,gppwJ_geometric 1]

def gppwWeightMass : ℝ := ∫ θ in (0:ℝ)..Real.pi,gppwWeight θ

lemma gppwWeightMass_pos : 0<gppwWeightMass := by
  unfold gppwWeightMass
  apply intervalIntegral.integral_pos Real.pi_pos gppwWeight_cont.continuousOn
  · intro x hx
    exact gppwWeight_nonneg x
  · refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    unfold gppwWeight
    rw [Real.sin_pi_div_two]
    exact div_pos (by norm_num) (gppwD_pos _)

lemma gppw_sinprod (a b:ℝ) :
    Real.sin a*Real.sin b=(Real.cos (a-b)-Real.cos (a+b))/2 := by
  rw [Real.cos_sub,Real.cos_add]
  ring

lemma gppwP_weight_moment (n:ℕ):
    (∫ θ in (0:ℝ)..Real.pi,gppwP n (Real.cos θ)*gppwWeight θ) =
      if n=0 then gppwWeightMass else 0 := by
  cases n with
  | zero => simp [gppwWeightMass]
  | succ n =>
    cases n with
    | zero =>
      change (∫ θ in (0:ℝ)..Real.pi,gppwP 1 (Real.cos θ)*gppwWeight θ)=0
      simp only [gppwP_one]
      have h (θ:ℝ): 2*Real.cos θ*gppwWeight θ =
        (Real.cos θ/gppwD θ-Real.cos (3*θ)/gppwD θ)/2 := by
        unfold gppwWeight
        rw [show (Real.cos θ/gppwD θ-Real.cos (3*θ)/gppwD θ)/2 =
            ((Real.cos θ-Real.cos (3*θ))/2)/gppwD θ by ring,← mul_div_assoc]
        congr 1
        rw [Real.cos_three_mul]
        nlinarith [show Real.cos θ * (Real.sin θ^2+Real.cos θ^2)=Real.cos θ by
          rw [Real.sin_sq_add_cos_sq]; ring]
      simp_rw [h]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (by simpa using gppwJ_integrable 1)
        (by simpa using gppwJ_integrable 3)]
      have hz1 : (∫ θ in (0:ℝ)..Real.pi, Real.cos θ/gppwD θ)=gppwJ 1 := by simp [gppwJ]
      have hz3 : (∫ θ in (0:ℝ)..Real.pi, Real.cos (3*θ)/gppwD θ)=gppwJ 3 := by simp [gppwJ]
      rw [hz1,hz3]
      linarith [gppwJ_geometric 1,gppwJ_one_zero]
    | succ n =>
      rw [show n+1+1=n+2 by omega,if_neg (by omega)]
      have h (θ:ℝ) :
        gppwP (n+2) (Real.cos θ)*gppwWeight θ =
        ((Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ-Real.cos ((↑(n+4):ℝ)*θ)/gppwD θ)-
        1/3*(Real.cos ((n:ℝ)*θ)/gppwD θ-Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ))/2 := by
        unfold gppwWeight
        rw [show gppwP (n+2) (Real.cos θ)*(Real.sin θ^2/gppwD θ) =
          (gppwP (n+2) (Real.cos θ)*Real.sin θ)*Real.sin θ/gppwD θ by ring]
        rw [gppwP_trig,sub_mul,mul_assoc,gppw_sinprod,gppw_sinprod]
        push_cast
        ring_nf
      simp_rw [h]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
        ((gppwJ_integrable (n+2)).sub (gppwJ_integrable (n+4)))
        (((gppwJ_integrable n).sub (gppwJ_integrable (n+2))).const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
        (gppwJ_integrable (n+2)) (gppwJ_integrable (n+4)),
        intervalIntegral.integral_sub (gppwJ_integrable n) (gppwJ_integrable (n+2))]
      change ((gppwJ (n+2)-gppwJ (n+4))-1/3*(gppwJ n-gppwJ (n+2)))/2=0
      linarith [gppwJ_geometric n,gppwJ_geometric (n+2)]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWResolventSeries -/

@[expose] public section
namespace R407
open scoped BigOperators
open Finset Filter Topology
noncomputable section

lemma gppw_sin_nat_bound (n:ℕ) (θ:ℝ) : |Real.sin ((n:ℝ)*θ)| ≤ n*|Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      |Real.sin ((n:ℝ)*θ)*Real.cos θ+Real.cos ((n:ℝ)*θ)*Real.sin θ| ≤
        |Real.sin ((n:ℝ)*θ)*Real.cos θ|+|Real.cos ((n:ℝ)*θ)*Real.sin θ| := abs_add_le _ _
      _ ≤ (n:ℝ)*|Real.sin θ|+|Real.sin θ| := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans (by simpa using ih))
          (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*θ)) (abs_nonneg (Real.sin θ)))
      _ = _ := by ring

lemma gppwP_bound (n:ℕ) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    |gppwP n (Real.cos θ)|≤2*((n:ℝ)+1) := by
  have hi (θ:ℝ) (hθ:θ∈Set.Ioo 0 Real.pi) :
    |gppwP n (Real.cos θ)|≤2*((n:ℝ)+1) := by
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero =>
        simp [gppwP_one,abs_mul]
        linarith [Real.abs_cos_le_one θ]
      | succ n =>
        have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have h := congrArg abs (gppwP_trig n θ)
        rw [abs_mul,abs_of_pos hs] at h
        have h1:=gppw_sin_nat_bound (n+3) θ
        have h0:=gppw_sin_nat_bound (n+1) θ
        push_cast at h1 h0
        rw [abs_of_pos hs] at h1 h0
        have hb := (abs_sub (Real.sin (((n:ℝ)+3)*θ)) (1/3*Real.sin (((n:ℝ)+1)*θ)))
        rw [abs_mul,abs_of_nonneg (by norm_num:0≤(1/3:ℝ))] at hb
        have hle : |gppwP (n+2) (Real.cos θ)| *Real.sin θ ≤
            (2*((↑(n+2):ℝ)+1))*Real.sin θ := by
          rw [h]
          push_cast
          nlinarith only [hb,h1,h0,mul_nonneg (by positivity:0≤(n:ℝ)+1) hs.le]
        exact le_of_mul_le_mul_right hle hs
  have hc : IsClosed {x:ℝ | |gppwP n (Real.cos x)|≤2*((n:ℝ)+1)} :=
    isClosed_le ((gppwP_continuous n).comp Real.continuous_cos).abs continuous_const
  have hsub : Set.Ioo 0 Real.pi ⊆ {x:ℝ | |gppwP n (Real.cos x)|≤2*((n:ℝ)+1)} := hi
  exact (closure_minimal hsub hc) (by rwa [closure_Ioo Real.pi_pos.ne])

def gppwPSum (N:ℕ) (z:ℂ) (θ:ℝ) : ℂ :=
  ∑ n∈Finset.range N,z^n*(gppwP n (Real.cos θ):ℂ)
def gppwDen (z:ℂ) (θ:ℝ) : ℂ := 1-2*z*(Real.cos θ:ℂ)+z^2
def gppwResolvent (z:ℂ) (θ:ℝ) : ℂ := (1-z^2/3)/gppwDen z θ

lemma gppwDen_factor (z:ℂ) (θ:ℝ) :
    gppwDen z θ = (1-z*Complex.exp ((θ:ℂ)*Complex.I))*(1-z*Complex.exp (-(θ:ℂ)*Complex.I)) := by
  have hcos : Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (-(θ:ℂ)*Complex.I) =
      2*(Real.cos θ:ℂ) := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp
    ring
  have hprod : Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (-(θ:ℂ)*Complex.I)=1 := by
    rw [← Complex.exp_add,show (θ:ℂ)*Complex.I+ -(θ:ℂ)*Complex.I=0 by ring,Complex.exp_zero]
  unfold gppwDen
  calc
    _ = 1-z*(Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (-(θ:ℂ)*Complex.I))+
        z^2*(Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (-(θ:ℂ)*Complex.I)) := by rw [hcos,hprod]; ring
    _ = _ := by ring

lemma gppwDen_lower {z:ℂ} (hz:‖z‖<1) (θ:ℝ) :
    (1-‖z‖)^2 ≤ ‖gppwDen z θ‖ := by
  rw [gppwDen_factor,norm_mul,pow_two]
  have h (x:ℝ) : 1-‖z‖≤‖1-z*Complex.exp ((x:ℂ)*Complex.I)‖ := by
    have h:=norm_sub_norm_le (1:ℂ) (z*Complex.exp ((x:ℂ)*Complex.I))
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_one] at h
    exact h
  apply mul_le_mul (h θ) _ (sub_nonneg.mpr hz.le) (norm_nonneg _)
  simpa using h (-θ)
lemma gppwDen_ne {z:ℂ} (hz:‖z‖<1) (θ:ℝ) : gppwDen z θ≠0 := by
  have h:=gppwDen_lower hz θ
  intro he
  rw [he,norm_zero] at h
  nlinarith

lemma gppwPSum_remainder (N:ℕ) (z:ℂ) (θ:ℝ) :
    gppwDen z θ * gppwPSum (N+3) z θ =
      1-z^2/3-z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ)+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ) := by
  induction N with
  | zero =>
    unfold gppwDen gppwPSum
    rw [show (0:ℕ)+3=3 by omega,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    simp [gppwP_rec 0,gppwP_two,gppwP_one,gppwP_zero]
    push_cast
    ring
  | succ N ih =>
    rw [show N+1+3=(N+3)+1 by omega,show N+1+4=(N+4)+1 by omega,
      show N+1+2=N+3 by omega]
    have hsum : gppwPSum (N+3+1) z θ = gppwPSum (N+3) z θ+
      z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ) := by simp [gppwPSum,Finset.sum_range_succ]
    rw [hsum,mul_add,ih]
    have hrec := congrArg (fun x:ℝ=>(x:ℂ)) (gppwP_rec (N+1) (Real.cos θ))
    push_cast at hrec
    rw [← Complex.ofReal_cos] at hrec
    rw [show N+1+3=(N+3)+1 by omega,show N+1+2=N+3 by omega,
      show N+1+1=N+2 by omega] at hrec
    rw [hrec]
    unfold gppwDen
    rw [pow_succ,pow_succ,show N+4=N+3+1 by omega,pow_succ]
    ring

lemma gppwPSum_error {z:ℂ} (hz:‖z‖<1) (N:ℕ) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwPSum (N+3) z θ-gppwResolvent z θ‖ ≤
      (‖z‖^(N+3)* (2*((↑(N+3):ℝ)+1))+
       ‖z‖^(N+4)*(2*((↑(N+2):ℝ)+1)))/(1-‖z‖)^2 := by
  have hne:=gppwDen_ne hz θ
  have he : gppwPSum (N+3) z θ-gppwResolvent z θ =
      (-(z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ))+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ))/gppwDen z θ := by
    unfold gppwResolvent
    apply (eq_div_iff hne).mpr
    rw [sub_mul,div_mul_cancel₀ _ hne,mul_comm (gppwPSum _ _ _),gppwPSum_remainder]
    ring
  rw [he,norm_div]
  have hn : ‖-(z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ))+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ)‖ ≤
      ‖z‖^(N+3)* (2*((↑(N+3):ℝ)+1))+
       ‖z‖^(N+4)*(2*((↑(N+2):ℝ)+1)) := by
    apply (norm_add_le _ _).trans
    simp only [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (gppwP_bound (N+3) hθ) (by positivity))
      (mul_le_mul_of_nonneg_left (gppwP_bound (N+2) hθ) (by positivity))
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos (sub_pos.mpr hz)) (gppwDen_lower hz θ) |>.trans
    (div_le_div_of_nonneg_right hn (by positivity))

end
end R407

end

/-! ## R407.GPPWResolventBounds -/

@[expose] public section
namespace R407
open MeasureTheory intervalIntegral
noncomputable section

lemma gppwD_le_four (θ:ℝ) : gppwD θ≤4 := by unfold gppwD; nlinarith
lemma gppwWeight_le_sq (θ:ℝ) : gppwWeight θ≤θ^2 := by
  unfold gppwWeight
  rw [div_le_iff₀ (gppwD_pos θ)]
  exact (Real.sin_sq_le_sq).trans (by nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (gppwD_ge θ))])
lemma gppw_sin_lower_half {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2) : θ/2≤Real.sin θ := by
  have h:=Real.mul_le_sin h0 hπ
  have hpi : (1/2:ℝ)≤2/Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  exact (by nlinarith [mul_le_mul_of_nonneg_right hpi h0] : θ/2≤2/Real.pi*θ).trans h
lemma gppwWeight_lower_sq {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2):
    θ^2/16 ≤gppwWeight θ := by
  unfold gppwWeight
  rw [le_div_iff₀ (gppwD_pos θ)]
  have h:=gppw_sin_lower_half h0 hπ
  have hs:=sq_le_sq₀ (by positivity : 0≤θ/2) ((show 0≤θ/2 by positivity).trans h) |>.mpr h
  nlinarith [mul_le_mul_of_nonneg_left (gppwD_le_four θ) (show 0≤θ^2/16 by positivity)]

lemma gppw_realDen (ρ θ:ℝ) :
    gppwDen (ρ:ℂ) θ = ((1-ρ)^2+2*ρ*(1-Real.cos θ):ℝ) := by
  unfold gppwDen
  push_cast
  ring
lemma gppw_realDen_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    (ε+θ)^2/16 ≤ ‖gppwDen ((1-ε:ℝ):ℂ) θ‖ ∧
      ‖gppwDen ((1-ε:ℝ):ℂ) θ‖ ≤ ε^2+θ^2 := by
  rw [gppw_realDen,Complex.norm_real,Real.norm_eq_abs]
  have hn : 0≤(1-(1-ε))^2+2*(1-ε)*(1-Real.cos θ) := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one θ)))
  rw [abs_of_nonneg hn]
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x:=θ) (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  have hpi : (1/8:ℝ)≤2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity : 0<Real.pi^2)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hc : θ^2/8≤1-Real.cos θ := by
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg θ)]
  have hlow : θ^2/8≤2*(1-ε)*(1-Real.cos θ) := by
    have h := mul_nonneg (show 0≤2*(1-ε)-1 by linarith) (sub_nonneg.mpr (Real.cos_le_one θ))
    nlinarith
  constructor
  · nlinarith [sq_nonneg (ε-θ)]
  · have h:=Real.one_sub_sq_div_two_le_cos (x:=θ)
    have hmul:=mul_nonneg (by linarith : 0≤2*(1-ε)) (show 0≤θ^2/2-(1-Real.cos θ) by linarith)
    nlinarith [mul_nonneg he.le (sq_nonneg θ)]

lemma gppw_realNum_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2):
    2/3≤ ‖(1:ℂ)-((1-ε:ℝ):ℂ)^2/3‖ ∧ ‖(1:ℂ)-((1-ε:ℝ):ℂ)^2/3‖≤1 := by
  have h : 0≤(1-ε)^2 ∧ (1-ε)^2≤1 := ⟨sq_nonneg _,by nlinarith⟩
  have hcast : (1:ℂ)-((1-ε:ℝ):ℂ)^2/3 = ((1-(1-ε)^2/3:ℝ):ℂ) := by push_cast; ring
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.2])]
  constructor <;> linarith [h.1,h.2]
lemma gppw_realResolvent_upper {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖≤16/(ε+θ)^2 := by
  unfold gppwResolvent
  rw [norm_div]
  have hb:=gppw_realDen_bounds he he2 hθ
  have hn:=gppw_realNum_bounds he he2
  have hθ0 := hθ.1
  have hpos : 0<(ε+θ)^2/16 := by positivity
  calc
    _ ≤ 1/((ε+θ)^2/16) := (div_le_div_of_nonneg_right hn.2 (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by norm_num) hpos hb.1)
    _ = _ := by field_simp <;> norm_num

lemma gppw_realResolvent_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (ε/2) ε) : 1/(3*ε^2)≤‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖ := by
  have hθ' : θ∈Set.Icc 0 Real.pi := ⟨by linarith [hθ.1],by linarith [hθ.2,Real.pi_gt_three]⟩
  have hb:=gppw_realDen_bounds he he2 hθ'
  have hn:=gppw_realNum_bounds he he2
  have hθ0:=hθ'.1
  have hpos : 0<‖gppwDen ((1-ε:ℝ):ℂ) θ‖ := lt_of_lt_of_le (by positivity) hb.1
  have hD : ‖gppwDen ((1-ε:ℝ):ℂ) θ‖≤2*ε^2 := by
    have hsq:=sq_le_sq₀ hθ'.1 he.le |>.mpr hθ.2
    linarith [hb.2]
  unfold gppwResolvent
  rw [norm_div]
  calc
    _ = (2/3)/(2*ε^2) := by ring
    _ ≤ (2/3)/‖gppwDen ((1-ε:ℝ):ℂ) θ‖ :=
      div_le_div_of_nonneg_left (by norm_num) hpos hD
    _ ≤ _ := div_le_div_of_nonneg_right hn.1 hpos.le

lemma gppw_imagDen (ρ θ:ℝ) :
    gppwDen (Complex.I*(ρ:ℂ)) θ =
      ((1-ρ^2:ℝ):ℂ)-Complex.I*((2*ρ*Real.cos θ:ℝ):ℂ) := by
  unfold gppwDen
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring
lemma gppw_center_cos (θ:ℝ) :
    Real.cos θ = -Real.sin (θ-Real.pi/2) := by
  rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring
lemma gppw_abs_cos_bounds {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    |θ-Real.pi/2|/2≤|Real.cos θ| ∧ |Real.cos θ|≤|θ-Real.pi/2| := by
  rw [gppw_center_cos,abs_neg]
  have ht : |θ-Real.pi/2|≤Real.pi/2 := by
    rw [abs_le]; constructor <;> linarith [hθ.1,hθ.2]
  have he : |Real.sin (θ-Real.pi/2)| = Real.sin |θ-Real.pi/2| := by
    by_cases h:0≤θ-Real.pi/2
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hθ.2]))]
    · have h' : 0≤-(θ-Real.pi/2) := by linarith
      rw [abs_of_neg (lt_of_not_ge h),Real.sin_neg,abs_of_nonpos]
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h' (by linarith [hθ.1,Real.pi_pos])
      rw [Real.sin_neg] at hsin
      linarith
  exact ⟨by rw [he]; exact gppw_sin_lower_half (abs_nonneg _) ht,Real.abs_sin_le_abs⟩

lemma gppw_imagDen_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi):
    (ε+|θ-Real.pi/2|)/4≤‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖ ∧
    ‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤2*(ε+|θ-Real.pi/2|) := by
  rw [gppw_imagDen]
  let z : ℂ := ((1-(1-ε)^2:ℝ):ℂ)-Complex.I*((2*(1-ε)*Real.cos θ:ℝ):ℂ)
  have hre : z.re=1-(1-ε)^2 := by simp only [z,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]; ring
  have him : z.im=-(2*(1-ε)*Real.cos θ) := by simp only [z,Complex.sub_im,Complex.ofReal_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]; ring
  change _≤‖z‖ ∧ ‖z‖≤_
  have h1 := Complex.abs_re_le_norm z
  rw [hre,abs_of_nonneg (by nlinarith:0≤1-(1-ε)^2)] at h1
  have h2 := Complex.abs_im_le_norm z
  rw [him,abs_neg,abs_mul,abs_of_nonneg (by linarith:0≤2*(1-ε))] at h2
  have hcos:=gppw_abs_cos_bounds hθ
  constructor
  · have heD : ε≤‖z‖ := by nlinarith
    have ha : |Real.cos θ| ≤ 2*(1-ε)*|Real.cos θ| := by
      nlinarith [mul_nonneg (by linarith:0≤2*(1-ε)-1) (abs_nonneg (Real.cos θ))]
    have htD : |θ-Real.pi/2|/2≤‖z‖ := hcos.1.trans (ha.trans h2)
    linarith
  · unfold z
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith:0≤1-(1-ε)^2),abs_mul,abs_of_nonneg (by linarith:0≤2*(1-ε))]
    nlinarith [mul_le_mul_of_nonneg_left hcos.2 (by linarith:0≤2*(1-ε)),
      mul_nonneg he.le (abs_nonneg (θ-Real.pi/2))]

lemma gppw_imagNum_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2):
    1≤ ‖(1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3‖ ∧
    ‖(1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3‖ ≤ 2 := by
  have h : (1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3 = ((1+(1-ε)^2/3:ℝ):ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  constructor <;> nlinarith [sq_nonneg (1-ε)]

lemma gppw_imagResolvent_upper {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤8/(ε+|θ-Real.pi/2|) := by
  unfold gppwResolvent
  rw [norm_div]
  have hb:=gppw_imagDen_bounds he he2 hθ
  have hn:=gppw_imagNum_bounds he he2
  have hpos : 0<(ε+|θ-Real.pi/2|)/4 := by positivity
  calc
    _ ≤ 2/((ε+|θ-Real.pi/2|)/4) := (div_le_div_of_nonneg_right hn.2 (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by norm_num) hpos hb.1)
    _ = _ := by field_simp <;> norm_num

lemma gppw_imagResolvent_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (Real.pi/2) (Real.pi/2+ε)) :
    1/(4*ε)≤‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖ := by
  have hθ' : θ∈Set.Icc 0 Real.pi := ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_gt_three]⟩
  have hb:=gppw_imagDen_bounds he he2 hθ'
  have hn:=gppw_imagNum_bounds he he2
  have hpos : 0<‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖ :=
    lt_of_lt_of_le (by positivity) hb.1
  have hD : ‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤4*ε := by
    have h:=hb.2
    rw [abs_of_nonneg (by linarith [hθ.1])] at h
    linarith [hθ.2]
  unfold gppwResolvent
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (by norm_num) hpos hD).trans (div_le_div_of_nonneg_right hn.1 hpos.le)

lemma gppwWeight_center_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (Real.pi/2) (Real.pi/2+ε)) : 1/16≤gppwWeight θ := by
  have hsin : Real.sin θ=Real.cos (θ-Real.pi/2) := by
    rw [Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hc:=Real.one_sub_sq_div_two_le_cos (x:=θ-Real.pi/2)
  have hsq : (θ-Real.pi/2)^2≤ε^2 := (sq_le_sq₀ (by linarith [hθ.1]) he.le).mpr (by linarith [hθ.2])
  have h : 1/2≤Real.sin θ := by rw [hsin]; nlinarith
  have hs : 1/4≤Real.sin θ^2 := by nlinarith [sq_nonneg (Real.sin θ-1/2)]
  unfold gppwWeight
  rw [le_div_iff₀ (gppwD_pos θ)]
  linarith [gppwD_le_four θ]

end
end R407

end
