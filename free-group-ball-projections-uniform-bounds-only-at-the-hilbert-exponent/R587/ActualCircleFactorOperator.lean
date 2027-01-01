module
public import R587.ActualCircleVarianceBounds
public import R587.ActualGroupSupport
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace ContinuousFunctionalCalculus

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def actualCircleFactor (u:unitary A)(δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):A:=
  unitaryCircleCFC u (circleNormalizedWave δ s hδ hδ1)

theorem unitaryCircleCFC_norm_le (u:unitary A)(f:C(Circle,ℂ)):
    ‖unitaryCircleCFC u f‖≤‖f‖:=by
  let j:C(spectrum ℂ (u:A),Circle):=⟨fun z=>⟨z.1,spectrum.subset_circle_of_unitary u.property z.2⟩,
    continuous_subtypeVal.subtype_mk _⟩
  change ‖cfcHom (isStarNormal_of_mem_unitary u.property) (f.comp j)‖≤_
  rw [norm_cfcHom (u:A) (f.comp j) (isStarNormal_of_mem_unitary u.property)]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro z
  change ‖f (j z)‖≤‖f‖
  exact ContinuousMap.norm_coe_le_norm _ _

theorem actualCircleFactor_bound (u:unitary A)(δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    actualCircleFactor u δ s hδ hδ1*star (actualCircleFactor u δ s hδ hδ1)≤(25:ℝ)•1:=by
  let V:=actualCircleFactor u δ s hδ hδ1
  have hV:‖V‖≤5:= (unitaryCircleCFC_norm_le u _).trans
    ((ContinuousMap.norm_le _ (by norm_num:0≤(5:ℝ))).mpr (circleNormalizedWave_bound δ s hδ hδ1))
  have h:= (mul_star_self_nonneg V).isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  apply smul_le_smul_of_nonneg_right _ (show 0≤(1:A) from zero_le_one)
  calc
    ‖V*star V‖≤‖V‖*‖star V‖:=norm_mul_le _ _
    _≤25:=by rw [norm_star];nlinarith [norm_nonneg V]

theorem actualCircleFactor_mean (τ:ComplexTracialState A)(u:unitary A)(hu:TracialHaarUnitary τ u)
    (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    τ.realTrace (actualCircleFactor u δ s hδ hδ1*star (actualCircleFactor u δ s hδ hδ1))=1:=by
  let V:=circleNormalizedWave δ s hδ hδ1
  change τ.realTrace (unitaryCircleCFC u V*star (unitaryCircleCFC u V))=1
  rw [←τ.re_eq,←map_star,←map_mul,unitaryCircleCFC_trace τ u hu]
  have he:∀z:Circle,(V*star V) z=(‖V z‖^2:ℝ):=by
    intro z
    change V z*star (V z)=((‖V z‖^2:ℝ):ℂ)
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]
  exact circleNormalizedWave_mass δ s hδ hδ1

theorem actualCircleFactor_variance (τ:ComplexTracialState A)(u:unitary A)(hu:TracialHaarUnitary τ u)
    (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    τ.realTrace ((actualCircleFactor u δ s hδ hδ1*star (actualCircleFactor u δ s hδ hδ1)-1)^2)=
      circleWaveVariance δ s hδ hδ1:=by
  let V:=circleNormalizedWave δ s hδ hδ1
  change τ.realTrace ((unitaryCircleCFC u V*star (unitaryCircleCFC u V)-1)^2)=_
  rw [←τ.re_eq,←map_star,←map_mul,←map_one (unitaryCircleCFC u),←map_sub,←map_pow,unitaryCircleCFC_trace τ u hu]
  have he:∀z:Circle,((V*star V-1)^(2:ℕ)) z=(((‖V z‖^2-1)^2:ℝ):ℂ):=by
    intro z
    change (V z*star (V z)-1)^2=_
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]
  rfl

variable {Γ:Type*}[Group Γ][DecidableEq Γ]

theorem groupVN_coeff_continuous (g:Γ):Continuous (fun A:GroupVNType Γ=>((A:GroupOp Γ) deltaIdentity) g):=by
  have H:Continuous (fun A:GroupVNType Γ=> ⟪deltaAt g,(A:GroupOp Γ) deltaIdentity⟫_ℂ):=
    (innerSL ℂ (deltaAt g)).continuous.comp ((ContinuousLinearMap.apply ℂ _ (deltaIdentity:GroupHilbert Γ)).continuous.comp continuous_subtypeVal)
  convert H using 1
  funext A
  simp [deltaAt,lp.inner_single_left,RCLike.inner_apply]

theorem groupSupportedAlgebra_closed (H:Subgroup Γ):
    IsClosed (groupSupportedAlgebra H:Set (GroupVNType Γ)):=by
  have he:(groupSupportedAlgebra H:Set (GroupVNType Γ))=
      ⋂ g:{g:Γ//g∉H}, {A:GroupVNType Γ|((A:GroupOp Γ) deltaIdentity) g=0}:=by
    ext A
    change groupColumnSupported A (H:Set Γ)↔_
    simp only [groupColumnSupported,mem_iInter,mem_setOf_eq,Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter (fun g=>isClosed_eq (groupVN_coeff_continuous (Γ:=Γ) g.1) continuous_const)

theorem groupLeftUnitary_mem_supported {H:Subgroup Γ}{g:Γ}(hg:g∈H):
    (groupLeftUnitary g:GroupVNType Γ)∈groupSupportedAlgebra H:=by
  intro t ht
  change (deltaIdentity:GroupHilbert Γ) (g⁻¹*t)=0
  apply lp.single_apply_ne
  intro he
  have ht':t=g:=(inv_mul_eq_one.mp he).symm
  exact ht (ht'.symm ▸ hg)

theorem unitaryCircleCFC_mem_supported (H:Subgroup Γ)(u:unitary (GroupVNType Γ))
    (hu:(u:GroupVNType Γ)∈groupSupportedAlgebra H)(f:C(Circle,ℂ)):
    unitaryCircleCFC u f∈groupSupportedAlgebra H:=by
  have hsub:StarAlgebra.elemental ℂ (u:GroupVNType Γ)≤groupSupportedAlgebra H:=by
    unfold StarAlgebra.elemental
    apply StarSubalgebra.topologicalClosure_minimal _ (groupSupportedAlgebra_closed H)
    exact StarAlgebra.adjoin_le (singleton_subset_iff.mpr hu)
  let j:C(spectrum ℂ (u:GroupVNType Γ),Circle):=⟨fun z=>⟨z.1,spectrum.subset_circle_of_unitary u.property z.2⟩,
    continuous_subtypeVal.subtype_mk _⟩
  change cfcHom (isStarNormal_of_mem_unitary u.property) (f.comp j)∈_
  apply hsub
  exact cfcHom_mem_elemental (isStarNormal_of_mem_unitary u.property) _

end R587
