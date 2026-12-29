module
public import R532.ActualDiagonalLinearKernel
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def diagonalAdjointKernel (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(x y:ℝ):ℂ:=
  ∫ξ, linePhase ξ y*conj (diagonalPhysicalK α N T χ univ x ξ)

theorem diagonalAdjointKernel_measurable (α N:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ):
    Measurable (fun q:ℝ×ℝ=>diagonalAdjointKernel α N T χ q.1 q.2):=by
  unfold diagonalAdjointKernel
  apply StronglyMeasurable.measurable
  apply Measurable.stronglyMeasurable
  -- measurability of the parameterized integral, by joint measurability
  apply StronglyMeasurable.measurable
  apply Measurable.stronglyMeasurable
  have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>linePhase z.2 z.1.2*conj (diagonalPhysicalK α N T χ univ z.1.1 z.2)):=by
    apply Measurable.mul
    · unfold linePhase;fun_prop
    · exact Complex.continuous_conj.measurable.comp ((diagonalPhysicalK_measurable α N T hT χ hχ univ MeasurableSet.univ).comp
        (measurable_fst.fst.prodMk measurable_snd))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem diagonalAdjointKernel_norm {α N:ℝ}(hN:0<N)(T:ℝ→ℝ)(χ:ℝ→ℂ){x y:ℝ}(hxy:x≠y):
    ‖diagonalAdjointKernel α N T χ x y‖=
      Real.sqrt N*‖diagonalLinearPhaseKernel α N χ (fun z=>if z=x then T x else 0) x y‖:=by
  let a:=2*Real.pi/N
  have ha:0<a:=by dsimp[a];positivity
  let F:=diagonalLinearPhaseIntegrand α χ (N*(x-y)) (N^α*T x)
  have hEq:(fun ξ=>linePhase ξ y*conj (diagonalPhysicalK α N T χ univ x ξ))=fun ξ=>conj (F (a*ξ)):=by
    funext ξ
    unfold F diagonalLinearPhaseIntegrand linePhase diagonalPhysicalK actualPhaseExp
    rw[indicator_of_mem (mem_univ x),map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw[map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    have h1:2*Real.pi*ξ/N=a*ξ:=by dsimp[a];ring
    have h2:2*Real.pi*ξ=N*(a*ξ):=by dsimp[a];field_simp
    have h3:|2*Real.pi*ξ|^α=N^α*|a*ξ|^α:=by rw[h2,abs_mul,abs_of_pos hN,Real.mul_rpow hN.le (abs_nonneg _)]
    dsimp only
    rw[h1,h3,h2]
    rw[mul_left_comm,←Complex.exp_add]
    congr 2
    push_cast
    dsimp[a]
    field_simp
    ring
  unfold diagonalAdjointKernel diagonalLinearPhaseKernel
  rw[hEq]
  let G:=fun ξ=>conj (F ξ)
  change ‖∫ξ,G (a*ξ)‖=_
  rw[Measure.integral_comp_mul_left G a,abs_of_pos (inv_pos.mpr ha),norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)]
  have hConj:(∫ξ,G ξ)=conj (∫ξ,F ξ):=by
    unfold G
    exact integral_conj
  rw[hConj,Complex.norm_conj]
  simp only[ite_eq_left rfl,ite_eq_right hxy.symm,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤Real.sqrt N/(2*Real.pi) by positivity)]
  change a⁻¹*‖∫ξ,F ξ‖=Real.sqrt N*(Real.sqrt N/(2*Real.pi)*‖∫ξ,F ξ‖)
  rw[←mul_assoc,←mul_div_assoc,Real.mul_self_sqrt hN.le]
  unfold a
  rw[inv_div]

theorem diagonalPhysical_adjoint_integral {α N:ℝ}(hN:0<N)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(S:Set ℝ)(hS:MeasurableSet S)(hSV:volume S≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest S h):
    let D:=diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB
    let u:=(actualSupportedTest_memLp hh hS hSV).toLp h
    (D.physicalOperator.adjoint u:ℝ→ℂ)=ᵐ[volume]fun y=>∫x in S∩E,diagonalAdjointKernel α N T χ x y*h x:=by
  intro D u
  let g:=D.adjointField S h
  have hg:=D.adjointField_memLp S hS hSV h hh
  have hI:Integrable g:=by
    have hSupp:support g⊆D.F:=by
      intro ξ hξ
      by_contra hn
      exact hξ (by simp[g,ActualCrossingFiniteKernel.adjointField,actualFiniteAdjoint,D.offF ξ hn])
    exact (integrableOn_iff_integrable_of_support_subset hSupp).mp
      ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact (show IsCompact D.F from isCompact_Icc))
  rw[D.physicalOperator_adjoint_eq S hS hSV h hh]
  filter_upwards [lineInv_toLp hg hI] with y hy
  rw[hy,lineFourierInv_function]
  let μ:=volume.restrict S
  let ν:=volume.restrict D.F
  have :IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hSV⟩
  have :IsFiniteMeasure ν:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr D.hFV⟩
  have hOff:∀ξ∉D.F,linePhase ξ y*g ξ=0:=by
    intro ξ hξ
    simp[g,ActualCrossingFiniteKernel.adjointField,actualFiniteAdjoint,D.offF ξ hξ]
  rw[←ActualCrossingFiniteKernel.integral_restrict_eq D.F D.hF _ hOff]
  let G:=fun ξ x=>linePhase ξ y*conj (D.k x ξ)*h x
  have hGbound:∀z:ℝ×ℝ,‖G z.1 z.2‖≤B:=by
    intro z
    unfold G
    rw[norm_mul,norm_mul,linePhase_norm,one_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hh.2.1 _)).trans (D.bounded z.2 z.1)
  have hGmeas:Measurable (fun z:ℝ×ℝ=>G z.1 z.2):=by
    unfold G
    apply Measurable.mul
    · apply Measurable.mul
      · unfold linePhase;fun_prop
      · exact Complex.continuous_conj.measurable.comp (D.hk.comp (measurable_snd.prodMk measurable_fst))
    · exact hh.1.comp measurable_snd
  have hEq:(∫ξ in D.F,linePhase ξ y*g ξ)=∫ξ in D.F,∫x in S,G ξ x:=by
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      unfold G g ActualCrossingFiniteKernel.adjointField actualFiniteAdjoint
      dsimp only
      rw[←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _=>by ring
  rw[hEq]
  have H:=integral_integral_swap (f:=G) (actualFinite_integrable (ν.prod μ) _ hGmeas hGbound)
  change (∫ξ in D.F,∫x in S,G ξ x)=∫x in S,∫ξ in D.F,G ξ x at H
  rw[H,←integral_indicator (hS.inter hE),←integral_indicator hS]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    by_cases hx:x∈S
    · by_cases hy:x∈E
      · rw[indicator_of_mem hx,indicator_of_mem (show x∈S∩E from ⟨hx,hy⟩)]
        have hK:(fun ξ=>D.k x ξ)=fun ξ=>diagonalPhysicalK α N T χ univ x ξ:=by
          funext ξ
          change diagonalPhysicalK α N T χ E x ξ=_
          rw[diagonalPhysicalK,indicator_of_mem hy,diagonalPhysicalK,indicator_of_mem (mem_univ x)]
        have hO:∀ξ∉D.F,linePhase ξ y*conj (D.k x ξ)=0:=by
          intro ξ hξ;rw[D.offF ξ hξ,map_zero,mul_zero]
        unfold G
        rw[integral_mul_const,ActualCrossingFiniteKernel.integral_restrict_eq D.F D.hF _ hO]
        simp_rw[hK]
        rfl
      · rw[indicator_of_mem hx,indicator_of_notMem (fun z:x∈S∩E=>hy z.2)]
        unfold G
        simp_rw[D.offE x hy,map_zero,mul_zero,zero_mul,integral_zero]
    · rw[indicator_of_notMem hx,indicator_of_notMem (fun z:x∈S∩E=>hx z.1)]

end
end R532
