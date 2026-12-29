module
public import R532.ActualLorentzWeakCrosswalk

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

abbrev ActualInputSpace (I:Finset ℕ):=I×ℝ

def actualInputWeight (c:ℝ)(j:ℕ):ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^((j:ℝ)*c))

def actualInputMeasure (I:Finset ℕ)(c:ℝ):Measure (ActualInputSpace I):=
  Measure.sum fun j:I=>actualInputWeight c j.val • Measure.map (fun x:ℝ=>(j,x)) volume

abbrev ActualWeightedL2 (I:Finset ℕ)(c:ℝ):=Lp ℂ 2 (actualInputMeasure I c)

theorem actualInputWeight_pos (c:ℝ)(j:ℕ):0<actualInputWeight c j:=ENNReal.ofReal_pos.mpr (by positivity)

theorem actualInputWeight_fin (c:ℝ)(j:ℕ):actualInputWeight c j≠⊤:=ENNReal.ofReal_ne_top

theorem actualInputMap_le (I:Finset ℕ)(c:ℝ)(j:I):
    actualInputWeight c j.val • Measure.map (fun x:ℝ=>(j,x)) volume≤actualInputMeasure I c:=
  Measure.le_sum (fun j:I=>actualInputWeight c j.val • Measure.map (fun x:ℝ=>(j,x)) volume) j

theorem actualInputMap_ae (I:Finset ℕ)(c:ℝ)(j:I){P:ActualInputSpace I→Prop}
    (h:∀ᵐy∂actualInputMeasure I c,P y):∀ᵐx∂volume,P (j,x):=by
  have H:=ae_mono (actualInputMap_le I c j) h
  rw [Measure.ae_ennreal_smul_measure_eq (actualInputWeight_pos c j.val).ne'] at H
  exact ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable H

theorem actualInputRow_memLp {I:Finset ℕ}{c:ℝ}{p:ℝ≥0∞}{u:ActualInputSpace I→ℂ}
    (hu:MemLp u p (actualInputMeasure I c))(j:I):
    MemLp (fun x:ℝ=>u (j,x)) p volume:=by
  have H:=hu.mono_measure (actualInputMap_le I c j)
  have H':MemLp u p ((actualInputWeight c j.val)⁻¹ •
      (actualInputWeight c j.val • Measure.map (fun x:ℝ=>(j,x)) volume)):=
    H.smul_measure (ENNReal.inv_ne_top.mpr (actualInputWeight_pos c j.val).ne')
  rw [smul_smul,ENNReal.inv_mul_cancel (actualInputWeight_pos c j.val).ne' (actualInputWeight_fin c j.val),one_smul] at H'
  exact H'.comp_of_map (measurable_const.prodMk measurable_id).aemeasurable

def actualInputRow {I:Finset ℕ}{c:ℝ}(j:I)(u:ActualWeightedL2 I c):ActualL2:=
  (actualInputRow_memLp (Lp.memLp u) j).toLp (fun x:ℝ=>u (j,x))

theorem actualInputRow_ae {I:Finset ℕ}{c:ℝ}(j:I)(u:ActualWeightedL2 I c):
    (actualInputRow j u:ℝ→ℂ)=ᵐ[volume]fun x=>u (j,x):=
  MemLp.coeFn_toLp (actualInputRow_memLp (Lp.memLp u) j)

def actualInputRowLinear {I:Finset ℕ}{c:ℝ}(j:I):ActualWeightedL2 I c→ₗ[ℂ]ActualL2 where
  toFun:=actualInputRow j
  map_add' u v:=by
    apply Lp.ext
    filter_upwards [actualInputRow_ae j (u+v),actualInputRow_ae j u,actualInputRow_ae j v,
      Lp.coeFn_add (actualInputRow j u) (actualInputRow j v),
      actualInputMap_ae I c j (Lp.coeFn_add u v)] with x hUV hU hV hA hB
    change actualInputRow j (u+v) x=(actualInputRow j u+actualInputRow j v) x
    rw [hUV,hA,hB,Pi.add_apply,Pi.add_apply,hU,hV]
  map_smul' z u:=by
    apply Lp.ext
    filter_upwards [actualInputRow_ae j (z•u),actualInputRow_ae j u,Lp.coeFn_smul z (actualInputRow j u),
      actualInputMap_ae I c j (Lp.coeFn_smul z u)] with x hZU hU hA hB
    change actualInputRow j (z•u) x=(z•actualInputRow j u) x
    rw [hZU,hA,hB,Pi.smul_apply,Pi.smul_apply,hU]

theorem actualInput_lintegral (I:Finset ℕ)(c:ℝ)
    (F:ActualInputSpace I→ℝ≥0∞)(hF:Measurable F):
    ∫⁻x,F x∂actualInputMeasure I c=
      ∑j:I,actualInputWeight c j.val*(∫⁻x:ℝ,F (j,x)):=by
  unfold actualInputMeasure
  rw [lintegral_sum_measure,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (g:=fun x:ℝ=>(j,x)) hF (measurable_const.prodMk measurable_id)]

def actualInputScaledRow {I:Finset ℕ}{c:ℝ}(p:ℝ)(j:I)(u:ActualWeightedL2 I c):ActualL2:=
  (2:ℝ)^((j.val:ℝ)*c/p)•actualInputRow j u

theorem actualInputScaledRow_memLp {I:Finset ℕ}{c p:ℝ}(hp:0<p)
    (u:ActualWeightedL2 I c)(hu:MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c))
    (j:I):
    MemLp (actualInputScaledRow p j u:ℝ→ℂ) (ENNReal.ofReal p) volume:=by
  have H:MemLp (actualInputRow j u:ℝ→ℂ) (ENNReal.ofReal p) volume:=
    (actualInputRow_memLp hu j).ae_eq (actualInputRow_ae j u).symm
  exact (H.const_smul ((2:ℝ)^((j.val:ℝ)*c/p))).ae_eq (Lp.coeFn_smul _ _).symm

theorem actualInputScaledRow_power {I:Finset ℕ}{c p:ℝ}(hp:0<p)
    (u:ActualWeightedL2 I c)(j:I):
    (eLpNorm' (actualInputScaledRow p j u:ℝ→ℂ) p volume)^p=
      actualInputWeight c j.val*(∫⁻x:ℝ,‖u (j,x)‖ₑ^p):=by
  have hAE:(actualInputScaledRow p j u:ℝ→ℂ)=ᵐ[volume]
      fun x=>((2:ℝ)^((j.val:ℝ)*c/p))•u (j,x):=by
    filter_upwards [Lp.coeFn_smul ((2:ℝ)^((j.val:ℝ)*c/p)) (actualInputRow j u),actualInputRow_ae j u] with x hx hy
    change ( ((2:ℝ)^((j.val:ℝ)*c/p))•actualInputRow j u) x=_
    rw [hx,Pi.smul_apply,hy]
  rw [eLpNorm'_congr_ae hAE,←lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
  have he(x:ℝ):‖((2:ℝ)^((j.val:ℝ)*c/p))•u (j,x)‖ₑ^p=
    actualInputWeight c j.val*‖u (j,x)‖ₑ^p:=by
    rw [enorm_smul,ENNReal.mul_rpow_of_nonneg _ _ hp.le,←ofReal_norm,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    unfold actualInputWeight
    rw [show ((j.val:ℝ)*c/p)*p=(j.val:ℝ)*c by field_simp]
  simp_rw [he]
  have hM:Measurable (fun x:ℝ=>‖u (j,x)‖ₑ^p):=by
    exact ((Lp.stronglyMeasurable u).measurable.comp (show Measurable (fun x:ℝ=>(j,x)) from measurable_const.prodMk measurable_id)).eNorm.pow_const _
  exact lintegral_const_mul _ hM

theorem actualInputScaledRow_real_power {I:Finset ℕ}{c p:ℝ}(hp:0<p)
    (u:ActualWeightedL2 I c)(hu:MemLp (u:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c)):
    ENNReal.ofReal ((∑j:I,(eLpNorm' (actualInputScaledRow p j u:ℝ→ℂ) p volume).toReal^p)^(1/p))=
      (∫⁻x,‖u x‖ₑ^p∂actualInputMeasure I c)^(1/p):=by
  rw [←ENNReal.ofReal_rpow_of_nonneg (show 0≤∑j:I,(eLpNorm' (actualInputScaledRow p j u:ℝ→ℂ) p volume).toReal^p from Finset.sum_nonneg fun j _=>Real.rpow_nonneg ENNReal.toReal_nonneg _) (one_div_nonneg.mpr hp.le)]
  congr 1
  rw [actualInput_lintegral I c _ ((Lp.stronglyMeasurable u).measurable.eNorm.pow_const _),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  apply Finset.sum_congr rfl
  intro j _
  have hM:=actualInputScaledRow_memLp hp u hu j
  have hN:(eLpNorm' (actualInputScaledRow p j u:ℝ→ℂ) p volume)≠⊤:=by
    rw [←actualNorm_finite volume hM.aestronglyMeasurable hp]
    exact hM.eLpNorm_lt_top.ne
  rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,ENNReal.ofReal_toReal hN]
  exact actualInputScaledRow_power hp u j

end
end R532
