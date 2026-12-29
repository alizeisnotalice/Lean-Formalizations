module
public import R532.ActualFocusingSup

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFocusing_finite_sum_quantile (I:Finset ℕ)(F:ℕ→ℝ→ℂ)(hf:∀j,Measurable (F j))
    (U V:ℕ→ℝ)(hU:∀j,0≤U j)(hV:∀j,0≤V j)(hSup:∀j x,‖F j x‖≤U j)
    {q₁:ℝ}(hq₁:1<q₁)
    (hMass:∀j(E:Set ℝ),MeasurableSet E→volume E≠⊤→
      (∫x in E,‖F j x‖)≤V j*(volume.real E)^(1-1/q₁))
    (k:ℤ){a:ℝ}(ha:0<a):
    actualQuantile volume (fun x=>∑j∈I,F j x) a≤
      (∑j∈I.filter (fun j:ℕ=>(j:ℤ)≤k),U j)+
        (∑j∈I.filter (fun j:ℕ=>k<(j:ℤ)),V j)*a^(-1/q₁):=by
  let L:=I.filter (fun j:ℕ=>(j:ℤ)≤k)
  let H:=I.filter (fun j:ℕ=>k<(j:ℤ))
  let A:ℝ→ℂ:=fun x=>∑j∈L,F j x
  let B:ℝ→ℂ:=fun x=>∑j∈H,F j x
  let C:ℝ:=∑j∈L,U j
  let D:ℝ:=∑j∈H,V j
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>hU _)
  have hD:0≤D:=Finset.sum_nonneg (fun _ _=>hV _)
  have hF:∀x,(∑j∈I,F j x)=A x+B x:=by
    intro x
    unfold A B L H
    have he:(fun j:ℕ=>k<(j:ℤ))=(fun j:ℕ=>¬(j:ℤ)≤k):=by funext j;exact propext (lt_iff_not_ge)
    rw [show I.filter (fun j:ℕ=>k<(j:ℤ))=I.filter (fun j:ℕ=>¬(j:ℤ)≤k) by ext j;simp]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hA(x:ℝ):‖A x‖≤C:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>hSup j x))
  have hBB(x:ℝ):‖B x‖≤∑j∈H,U j:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>hSup j x))
  have hmB:Measurable B:=Finset.measurable_sum _ fun j _=>hf j
  have hInt (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(j:ℕ):
      IntegrableOn (fun x=>‖F j x‖) E:=by
    letI:IsFiniteMeasure (volume.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact hVol.lt_top⟩
    exact (integrable_const (U j)).mono' (hf j).norm.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)];exact hSup j x)
  have hIntB (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤):
      IntegrableOn (fun x=>‖B x‖) E:=by
    letI:IsFiniteMeasure (volume.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact hVol.lt_top⟩
    exact (integrable_const (∑j∈H,U j)).mono' hmB.norm.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)];exact hBB x)
  have hMB (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤):
      (∫x in E,‖B x‖)≤D*(volume.real E)^(1-1/q₁):=by
    calc
      _≤∫x in E,∑j∈H,‖F j x‖:=integral_mono_ae (hIntB _ hE hVol)
        (integrable_finsetSum _ (fun j _=>hInt _ hE hVol j)) (ae_of_all _ fun x=>norm_sum_le _ _)
      _=∑j∈H,∫x in E,‖F j x‖:=integral_finsetSum _ (fun j _=>hInt _ hE hVol j)
      _≤_:=by
        unfold D;rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j _=>hMass j E hE hVol)
  have hWeak(t:ℝ)(ht:0<t):actualTail volume B t≤ENNReal.ofReal ((D/t)^q₁):=by
    simpa only [univ_inter,actualTail] using annular_weak_of_mass (E:=Set.univ) MeasurableSet.univ B hmB
      (fun E _ hE hVol=>hIntB E hE hVol) q₁ D hq₁ hD
      (fun E _ hE hVol=>hMB E hE hVol) t ht
  have hPos:0≤D*a^(-1/q₁):=mul_nonneg hD (Real.rpow_nonneg ha.le _)
  change actualQuantile volume (fun x=>∑j∈I,F j x) a≤C+D*a^(-1/q₁)
  apply le_of_forall_pos_le_add
  intro ε hε
  let t:=D*a^(-1/q₁)+ε
  have ht:0<t:=add_pos_of_nonneg_of_pos hPos hε
  have hTa:(D/t)^q₁≤a:=by
    have hq0:0<q₁:=zero_lt_one.trans hq₁
    have hN:0≤D/t:=div_nonneg hD ht.le
    have H:D/t≤a^(1/q₁):=by
      have hP:a^(-1/q₁)*a^(1/q₁)=1:=by
        rw [←Real.rpow_add ha,show -1/q₁+1/q₁=0 by ring,Real.rpow_zero]
      apply (div_le_iff₀ ht).2
      unfold t
      calc
        D=(D*(a^(-1/q₁)*a^(1/q₁))) :=by rw [hP,mul_one]
        _≤_:=by rw [show a^(1/q₁)*(D*a^(-1/q₁)+ε)=D*(a^(-1/q₁)*a^(1/q₁))+ε*a^(1/q₁) by ring];exact le_add_of_nonneg_right (mul_nonneg hε.le (Real.rpow_nonneg ha.le _))
    refine (Real.rpow_le_rpow hN H hq0.le).trans_eq ?_
    rw [←Real.rpow_mul ha.le,show (1/q₁)*q₁=1 by field_simp [hq0.ne'],Real.rpow_one]
  have hTail:actualTail volume (fun x=>∑j∈I,F j x) (C+t)≤actualTail volume B t:=by
    apply measure_mono
    intro x hx
    change C+t<‖∑j∈I,F j x‖ at hx
    rw [hF x] at hx
    exact (lt_of_add_lt_add_left (by linarith [hx,(norm_add_le (A x) (B x)).trans (add_le_add (hA x) le_rfl)] : C+t<C+‖B x‖))
  have H:=actualQuantile_le (add_nonneg hC ht.le) (hTail.trans ((hWeak t ht).trans (ENNReal.ofReal_le_ofReal hTa)))
  simpa only [t,←add_assoc] using H

end
end R532
