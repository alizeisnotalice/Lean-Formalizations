module
public import R604.ActualGroupRadius

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
noncomputable section

def groupShiftNorm {n s:ℕ} (v:Fin s→Ambient n) (f:Ambient n→ℂ) (x:Ambient n) (t:Ambient s):ℝ:=
  ‖f (x-∑i:Fin s,t i • v i)‖

theorem groupShiftNorm_measurable {n s:ℕ} (v:Fin s→Ambient n) {f:Ambient n→ℂ}
    (hf:Measurable f) (x:Ambient n):Measurable (groupShiftNorm v f x):=
  (hf.comp (by fun_prop)).norm

theorem groupLocal_integrable {n s:ℕ} (v:Fin s→Ambient n) (f:Ambient n→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    ∀ᵐx:Ambient n∂volume,∀r:Fin s→ℝ, (∀i,0<r i)→IntegrableOn (groupShiftNorm v f x) (groupRadiusBox r):=by
  let G:Ambient s×Ambient n→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖f (p.2-∑i:Fin s,p.1 i • v i)‖^2)
  have hG:Measurable G:=(((hf.comp (by fun_prop)).norm).pow_const 2).ennreal_ofReal
  have hEach(k:ℕ):∀ᵐx:Ambient n ∂volume,(∫⁻t in groupRadiusBox (fun _:Fin s=>(k:ℝ)),
      ENNReal.ofReal ((groupShiftNorm v f x t)^2) ∂volume)≠⊤ :=by
    let B:=groupRadiusBox (fun _:Fin s=>(k:ℝ))
    let ν:Measure (Ambient s):=volume.restrict B
    have hB:MeasurableSet B:=groupRadiusBox_measurable _
    have hBf:volume B≠⊤:=by rw [groupRadiusBox_volume];exact groupRadiusVolume_finite _
    haveI:IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply_univ];exact hBf.lt_top⟩
    have hInner:∀t:Ambient s,(∫⁻x,G (t,x) ∂volume)=∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=by
      intro t
      unfold G
      have H:=(measurePreserving_add_left (volume:Measure (Ambient n)) (-∑i:Fin s,t i •v i)).lintegral_comp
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
      ENNReal.ofReal ((groupShiftNorm v f x t)^2) ∂volume)≠⊤:=(ae_all_iff).mpr hEach
  filter_upwards [hAll] with x hx
  intro r hr
  obtain ⟨k,hk⟩:=exists_nat_gt (∑i:Fin s,r i)
  have hSub:groupRadiusBox r⊆groupRadiusBox (fun _:Fin s=>(k:ℝ)):=by
    intro t ht i
    have H:r i≤(k:ℝ):=(Finset.single_le_sum (fun i _=>(hr i).le) (Finset.mem_univ i)).trans hk.le
    have H':=ht i
    exact ⟨by linarith [H'.1],by linarith [H'.2]⟩
  have hF2:(∫⁻t in groupRadiusBox r,ENNReal.ofReal ((groupShiftNorm v f x t)^2) ∂volume)≠⊤:=
    ne_top_of_le_ne_top (hx k) (lintegral_mono_set hSub)
  have hMeas:=groupShiftNorm_measurable v hf x
  have hSq:IntegrableOn (fun t=>(groupShiftNorm v f x t)^2) (groupRadiusBox r):=by
    refine ⟨(hMeas.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have H:∀t:Ambient s,‖(groupShiftNorm v f x t)^2‖=(groupShiftNorm v f x t)^2:=fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [H]
    exact hF2.lt_top
  have hOne:IntegrableOn (fun _:Ambient s=>(1:ℝ)) (groupRadiusBox r):=
    integrableOn_const (by rw [groupRadiusBox_volume];exact groupRadiusVolume_finite r)
  apply (hOne.add hSq).mono' hMeas.aestronglyMeasurable
  filter_upwards [] with t
  have hPos:0≤groupShiftNorm v f x t:=norm_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hPos]
  change groupShiftNorm v f x t≤1+(groupShiftNorm v f x t)^2
  nlinarith [sq_nonneg (groupShiftNorm v f x t-1/2)]

def groupRadiusAvg {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ) (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞:=
  (∫⁻t in groupRadiusBox r,ENNReal.ofReal (groupShiftNorm v f x t) ∂volume)/groupRadiusVolume r

theorem groupRadiusAvg_measurable {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    {f:Ambient n→ℂ} (hf:Measurable f):
    Measurable (groupRadiusAvg v r f):=by
  unfold groupRadiusAvg
  apply Measurable.div_const
  have H:Measurable (fun p:Ambient n×Ambient s=>ENNReal.ofReal (groupShiftNorm v f p.1 p.2)):=
    (hf.comp (by fun_prop)).norm.ennreal_ofReal
  exact H.lintegral_prod_right' (ν:=volume.restrict (groupRadiusBox r))

theorem groupAverage_eq_radiusAvg {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ) (hr:∀i,0<r i)
    (f:Ambient n→ℂ) (hf:Measurable f) (x:Ambient n)
    (hI:IntegrableOn (groupShiftNorm v f x) (groupRadiusBox r)):
    ENNReal.ofReal (groupAverage v r f x)=groupRadiusAvg v r f x:=by
  let g:=groupShiftNorm v f x
  have hg:Measurable g:=groupShiftNorm_measurable v hf x
  have hPos:∀t,0≤g t:=fun _=>norm_nonneg _
  let e:=groupDilation r hr
  have hEq:∀t:Ambient s,g (e t)=‖f (x-∑i:Fin s,(r i*t i) • v i)‖:=by
    intro t
    simp [g,groupShiftNorm,e,groupDilation_eval]
  have hScale:=groupDilation_lintegral r hr hg.ennreal_ofReal
  have hFin:(∫⁻t in groupRadiusBox (fun _:Fin s=>1),ENNReal.ofReal (g (e t)) ∂volume)≠⊤:=by
    rw [show (∫⁻t in groupRadiusBox (fun _:Fin s=>1),ENNReal.ofReal (g (e t)) ∂volume)=_ from hScale]
    apply ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.pow_ne_top (by norm_num)) (groupRadiusVolume_pos hr).ne')
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hPos)]
    exact ENNReal.ofReal_ne_top
  have hMeas:Measurable (fun t=>g (e t)):=hg.comp e.toContinuousLinearEquiv.continuous.measurable
  have hI':IntegrableOn (fun t=>g (e t)) (groupRadiusBox (fun _:Fin s=>1)):=by
    refine ⟨hMeas.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hPos _)]
    exact hFin.lt_top
  unfold groupAverage
  change ENNReal.ofReal (((2:ℝ)^s)⁻¹ * ∫t in groupRadiusBox (fun _:Fin s=>1),
      ‖f (x-∑i:Fin s,(r i*t i) • v i)‖ ∂volume)=_
  simp_rw [←hEq]
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall (fun t=>hPos (e t))),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,
    show (∫⁻t in groupRadiusBox (fun _:Fin s=>1),ENNReal.ofReal (g (e t)) ∂volume)=_ from hScale]
  unfold groupRadiusAvg
  change ((2:ℝ≥0∞)^s)⁻¹*(((2:ℝ≥0∞)^s/groupRadiusVolume r)*(∫⁻t in groupRadiusBox r,ENNReal.ofReal (g t) ∂volume))=_
  rw [div_eq_mul_inv,←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),one_mul,ENNReal.div_eq_inv_mul]

end
end R604
