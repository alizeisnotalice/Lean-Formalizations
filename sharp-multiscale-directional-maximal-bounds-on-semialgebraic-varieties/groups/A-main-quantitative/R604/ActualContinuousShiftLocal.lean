module
public import R604.ActualPlaneProductEmbedding
public import R604.ActualPlaneFrameComparison
@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
noncomputable section
theorem actual_continuous_shift_local_integrable {n s:ℕ} (v:Ambient s→Ambient n) (hv:Continuous v) (f:Ambient n→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    ∀ᵐx:Ambient n∂volume,∀r:Fin s→ℝ, (∀i,0<r i)→IntegrableOn ((fun t:Ambient s=>‖f (x-v t)‖)) (groupRadiusBox r):=by
  let G:Ambient s×Ambient n→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖f (p.2-v p.1)‖^2)
  have hG:Measurable G:=(((hf.comp (by fun_prop)).norm).pow_const 2).ennreal_ofReal
  have hEach(k:ℕ):∀ᵐx:Ambient n ∂volume,(∫⁻t in groupRadiusBox (fun _:Fin s=>(k:ℝ)),
      ENNReal.ofReal (((fun t:Ambient s=>‖f (x-v t)‖) t)^2) ∂volume)≠⊤ :=by
    let B:=groupRadiusBox (fun _:Fin s=>(k:ℝ))
    let ν:Measure (Ambient s):=volume.restrict B
    have hB:MeasurableSet B:=groupRadiusBox_measurable _
    have hBf:volume B≠⊤:=by rw [groupRadiusBox_volume];exact groupRadiusVolume_finite _
    haveI:IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply_univ];exact hBf.lt_top⟩
    have hInner:∀t:Ambient s,(∫⁻x,G (t,x) ∂volume)=∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=by
      intro t
      unfold G
      have H:=(measurePreserving_add_left (volume:Measure (Ambient n)) (-v t)).lintegral_comp
        (hf.norm.pow_const 2).ennreal_ofReal
      simpa [sub_eq_add_neg,add_comm] using H
    have hTotal:(∫⁻p,G p ∂ν.prod volume)≠⊤:=by
      rw [lintegral_prod _ hG.aemeasurable]
      simp_rw [hInner]
      rw [lintegral_const]
      exact ENNReal.mul_ne_top hFin (measure_lt_top ν univ).ne
    have hFin':(∫⁻x:Ambient n,∫⁻t:Ambient s,G (t,x) ∂ν ∂volume)≠⊤:=by
      rw [←lintegral_prod_symm' G hG];exact hTotal
    have hAE:=ae_lt_top (hG.lintegral_prod_left' (μ:=ν)) hFin'
    filter_upwards [hAE] with x hx
    exact hx.ne
  have hAll:∀ᵐx:Ambient n∂volume,∀k:ℕ,(∫⁻t in groupRadiusBox (fun _:Fin s=>(k:ℝ)),
      ENNReal.ofReal (((fun t:Ambient s=>‖f (x-v t)‖) t)^2) ∂volume)≠⊤:=(ae_all_iff).mpr hEach
  filter_upwards [hAll] with x hx
  intro r hr
  obtain ⟨k,hk⟩:=exists_nat_gt (∑i:Fin s,r i)
  have hSub:groupRadiusBox r⊆groupRadiusBox (fun _:Fin s=>(k:ℝ)):=by
    intro t ht i
    have H:r i≤(k:ℝ):=(Finset.single_le_sum (fun i _=>(hr i).le) (Finset.mem_univ i)).trans hk.le
    have H':=ht i
    exact ⟨by linarith [H'.1],by linarith [H'.2]⟩
  have hF2:(∫⁻t in groupRadiusBox r,ENNReal.ofReal (((fun t:Ambient s=>‖f (x-v t)‖) t)^2) ∂volume)≠⊤:=
    ne_top_of_le_ne_top (hx k) (lintegral_mono_set hSub)
  have hMeas:=(hf.comp (by fun_prop : Measurable (fun t:Ambient s=>x-v t))).norm
  have hSq:IntegrableOn (fun t=>((fun t:Ambient s=>‖f (x-v t)‖) t)^2) (groupRadiusBox r):=by
    refine ⟨(hMeas.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have H:∀t:Ambient s,‖((fun t:Ambient s=>‖f (x-v t)‖) t)^2‖=((fun t:Ambient s=>‖f (x-v t)‖) t)^2:=fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [H]
    exact hF2.lt_top
  have hOne:IntegrableOn (fun _:Ambient s=>(1:ℝ)) (groupRadiusBox r):=
    integrableOn_const (by rw [groupRadiusBox_volume];exact groupRadiusVolume_finite r)
  apply (hOne.add hSq).mono' hMeas.aestronglyMeasurable
  filter_upwards [] with t
  have hPos:0≤(fun t:Ambient s=>‖f (x-v t)‖) t:=norm_nonneg _
  change |‖f (x-v t)‖|≤1+‖f (x-v t)‖^2
  rw [abs_of_nonneg (norm_nonneg _)]
  change (fun t:Ambient s=>‖f (x-v t)‖) t≤1+((fun t:Ambient s=>‖f (x-v t)‖) t)^2
  nlinarith [sq_nonneg ((fun t:Ambient s=>‖f (x-v t)‖) t-1/2)]

end
end R604
