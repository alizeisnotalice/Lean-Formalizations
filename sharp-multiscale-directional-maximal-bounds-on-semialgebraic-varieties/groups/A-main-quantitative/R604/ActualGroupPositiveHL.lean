module
public import R604.ActualMainLower

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

theorem realCenteredHL_congr_ae {g h:ℝ→ℝ≥0∞} (hg:Measurable g) (hh:Measurable h)
    (he:g=ᵐ[volume] h) (x:ℝ):
    realCenteredHL g x=realCenteredHL h x:=by
  rw [realCenteredHL_allRadii g hg,realCenteredHL_allRadii h hh]
  congr 1
  funext r
  congr 1
  funext hr
  unfold realBallAvg
  rw [lintegral_congr_ae (ae_restrict_of_ae he)]

/-- Actual one-dimensional strong square estimate for extended
nonnegative input, needed for iteration of independent-radius groups. -/
theorem realCenteredHL_strong_ENN (g:ℝ→ℝ≥0∞) (hg:Measurable g)
    (hFin:(∫⁻x,g x^2 ∂volume)≠⊤):
    (∫⁻x,(realCenteredHL g x)^2 ∂volume)≤24*(∫⁻x,g x^2 ∂volume):=by
  have hAE:∀ᵐx∂volume,g x≠⊤:=by
    filter_upwards [ae_lt_top (hg.pow_const 2) hFin] with x hx
    intro hTop
    rw [hTop] at hx
    simp at hx
  let u:ℝ→ℝ:=fun x=>(g x).toReal
  have hu:Measurable u:=hg.ennreal_toReal
  have hU:∀x,0≤u x:=fun x=>ENNReal.toReal_nonneg
  have he:g=ᵐ[volume] fun x=>ENNReal.ofReal (u x):=by
    filter_upwards [hAE] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  have hInt:(∫⁻x,ENNReal.ofReal (u x^2) ∂volume)=∫⁻x,g x^2 ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [ENNReal.ofReal_pow (hU x),←hx]
  have H:=realCenteredHL_strong_two u hu hU (hInt.symm ▸ hFin)
  simp_rw [realCenteredHL_congr_ae hg hu.ennreal_ofReal he]
  rw [←hInt]
  exact H

theorem slicedHL_strong_ENN {Y:Type*} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν]
    (g:ℝ×Y→ℝ≥0∞) (hg:Measurable g)
    (hFin:(∫⁻p,g p^2 ∂(volume.prod ν))≠⊤):
    (∫⁻p,(slicedHL g p)^2 ∂(volume.prod ν))≤24*(∫⁻p,g p^2 ∂(volume.prod ν)):=by
  let h:ℝ×Y→ℝ≥0∞:=fun p=>g p^2
  have hh:Measurable h:=hg.pow_const 2
  have hm:Measurable (fun p=>(slicedHL g p)^2):=(slicedHL_measurable hg).pow_const 2
  have hInner:Measurable (fun y:Y=>∫⁻x:ℝ,h (x,y) ∂volume):=hh.lintegral_prod_left'
  have hFinite:(∫⁻y:Y,∫⁻x:ℝ,h (x,y) ∂volume ∂ν)≠⊤:=by
    rw [←lintegral_prod_symm' h hh];exact hFin
  have hAE:∀ᵐy ∂ν,(∫⁻x:ℝ,g (x,y)^2 ∂volume)≠⊤:=
    (ae_lt_top hInner hFinite).mono (fun _ hy=>hy.ne)
  rw [lintegral_prod_symm' _ hm]
  change _≤24*(∫⁻p,h p ∂(volume.prod ν))
  rw [lintegral_prod_symm' h hh,←lintegral_const_mul _ hInner]
  apply lintegral_mono_ae
  filter_upwards [hAE] with y hy
  exact realCenteredHL_strong_ENN (fun x=>g (x,y)) (hg.comp (measurable_id.prodMk measurable_const)) hy

def groupLineMajorant (n:ℕ) (v:Ambient (n+1)) (g:Ambient (n+1)→ℝ≥0∞)
    (x:Ambient (n+1)):ℝ≥0∞:=
  if v=0 then g x else
    let u:=‖v‖⁻¹ • v
    let e:=directionSliceEquiv n u
    slicedHL (g ∘ e) (e.symm x)

theorem groupLineMajorant_measurable (n:ℕ) (v:Ambient (n+1))
    {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g):Measurable (groupLineMajorant n v g):=by
  by_cases hv:v=0
  · rw [show groupLineMajorant n v g=g from funext fun x=>by simp [groupLineMajorant,hv]]; exact hg
  · unfold groupLineMajorant
    simp only [if_neg hv]
    exact (slicedHL_measurable (hg.comp (directionSliceEquiv n (‖v‖⁻¹ • v)).measurable)).comp
      (directionSliceEquiv n (‖v‖⁻¹ • v)).symm.measurable

theorem groupLineMajorant_strong (n:ℕ) (v:Ambient (n+1))
    {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g) (hFin:(∫⁻x,g x^2 ∂volume)≠⊤):
    (∫⁻x,(groupLineMajorant n v g x)^2 ∂volume)≤24*(∫⁻x,g x^2 ∂volume):=by
  by_cases hv:v=0
  · simp only [groupLineMajorant,if_pos hv]
    exact le_trans (by rw [one_mul]) (mul_le_mul' (by norm_num: (1:ℝ≥0∞)≤24) le_rfl)
  · let u:=‖v‖⁻¹ • v
    let e:=directionSliceEquiv n u
    let G:=g ∘ e
    have hG:Measurable G:=hg.comp e.measurable
    have hInt:(∫⁻p,G p^2 ∂(volume.prod volume))=∫⁻x,g x^2 ∂volume:=
      (directionSliceEquiv_measurePreserving n u).lintegral_comp (hg.pow_const 2)
    have H:=slicedHL_strong_ENN volume G hG (hInt.symm ▸ hFin)
    rw [←(directionSliceEquiv_measurePreserving n u).lintegral_comp_emb e.measurableEmbedding]
    have hEq:(fun p=>(groupLineMajorant n v g (e p))^2)=(fun p=>(slicedHL G p)^2):=by
      funext p
      unfold groupLineMajorant
      simp [hv,u,e,G]
    rw [hEq,←hInt]
    exact H

end
end R604
