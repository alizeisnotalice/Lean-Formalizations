module
public import R532.ActualCFJLZPhysicalScaling
public import R532.ActualCFJLZLogAbsorption

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Quantitative actual (2.18), uniformly in the selected dyadic
interval, after the true score bound and finite L² norm. -/
theorem dyadic_selected_power_budget (ε e C B:ℝ)
    (hε:0<ε)(hC:0<C)(hB:0<B)
    (hGap:20<100*(1/2-ε))(hGap':100*ε<e):
    ∀ᶠK:ℝ in atTop,∀w P a₁:ℝ,0<w → 0 ≤ P → K^(-20:ℝ) ≤ a₁  → 
      a₁ ≤ C*P/w^ε → P ≤ B*w^(1/2:ℝ)  → 
      K^(-100:ℝ) ≤ w∧a₁*K^(-e) ≤ P :=by
  have hα:0<1/2-ε:=by linarith
  have hBig:∀ᶠK:ℝ in atTop,C*B<K^(100*(1/2-ε)-20):=
    (tendsto_rpow_atTop (sub_pos.mpr hGap)).eventually (eventually_gt_atTop _)
  have hSmall:∀ᶠK:ℝ in atTop,C ≤ K^(e-100*ε):=
    (tendsto_rpow_atTop (sub_pos.mpr hGap')).eventually (eventually_ge_atTop _)
  filter_upwards [hBig,hSmall,eventually_ge_atTop (1:ℝ)] with K hBig hSmall hK w P a₁ hw hP ha hA hPB
  have hK0:0<K:=by linarith
  have hWpos:0<w^ε:=Real.rpow_pos_of_pos hw _
  have hA':a₁ ≤ C*B*w^(1/2-ε):=by
    apply hA.trans
    calc
      _ ≤ C*(B*w^(1/2:ℝ))/w^ε:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPB hC.le) hWpos.le
      _=C*B*(w^(1/2:ℝ)/w^ε):=by ring
      _=_:=by rw [←Real.rpow_sub hw]
  have hWidth:K^(-100:ℝ) ≤ w:=by
    by_contra! h
    have hlt:=Real.rpow_lt_rpow hw.le h hα
    rw [←Real.rpow_mul hK0.le] at hlt
    have hcontr: C*B*w^(1/2-ε)<K^(-20:ℝ):=by
      calc
        _ <C*B*K^((-100:ℝ)*(1/2-ε)):=mul_lt_mul_of_pos_left hlt (mul_pos hC hB)
        _<K^(100*(1/2-ε)-20)*K^((-100:ℝ)*(1/2-ε)):=mul_lt_mul_of_pos_right hBig (Real.rpow_pos_of_pos hK0 _)
        _=_:=by rw [←Real.rpow_add hK0];congr 1;ring
    exact (not_lt_of_ge (ha.trans hA')) hcontr
  refine ⟨hWidth,?_⟩
  have hApos:0<a₁:=(Real.rpow_pos_of_pos hK0 _).trans_le ha
  have H:a₁*w^ε ≤ C*P:=(le_div_iff₀ hWpos).mp hA
  have hWε:K^(-100*ε) ≤ w^ε:=by
    rw [Real.rpow_mul hK0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) hWidth hε.le
  have hCoef:C*K^(-e) ≤ K^(-100*ε):=by
    have H:=mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hK0.le (-e))
    rwa [←Real.rpow_add hK0,show e-100*ε+(-e)=-100*ε by ring] at H
  apply le_of_mul_le_mul_left _ hC
  calc
    _=(a₁*(C*K^(-e))):=by ring
    _ ≤ a₁*K^(-100*ε):=mul_le_mul_of_nonneg_left hCoef hApos.le
    _ ≤ a₁*w^ε:=mul_le_mul_of_nonneg_left hWε hApos.le
    _ ≤ _:=H

theorem dyadic_selected_scale_geometry {K A a b:ℝ}(hK:1 ≤ K)(hA:0<A)(hab:a<b)
    (hWidth:b-a ≤ 12/A)(hAK:A ≤ K):
    let ν:=(a+b)/2
    let S:=min (1/(b-a)) K
    0<S∧S ≤ K∧A/12 ≤ S∧S*(b-a) ≤ 1∧
      (∀ ξ ∈ Ico a b,|ξ-ν| ≤ (b-a)/2) :=by
  dsimp
  let S:=min (1/(b-a)) K
  have hw:0<b-a:=sub_pos.mpr hab
  have hK0:0<K:=by linarith
  have hS:0<S:=lt_min (div_pos (by norm_num) hw) hK0
  refine ⟨hS,min_le_right _ _,?_,?_,?_⟩
  · apply le_min
    · apply (le_div_iff₀ hw).mpr
      have H: (b-a)*A ≤ 12:=(le_div_iff₀ hA).mp hWidth
      nlinarith only [H]
    · linarith
  · have H:=mul_le_mul_of_nonneg_right (min_le_left (1/(b-a)) K) hw.le
    rw [one_div,inv_mul_cancel₀ hw.ne'] at H
    simpa only [one_div] using H
  · intro ξ hξ
    exact abs_le.mpr ⟨by linarith [hξ.1],by linarith [hξ.2.le]⟩

end R532.CFJLZSelection
