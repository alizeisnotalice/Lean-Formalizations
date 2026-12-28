module
public import R552.ActualCircleEnvelope
public import R552.ActualPowerVariationCore
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem coeffEval_add {n : ℕ} (a b : CircleCoeff n) (z : ℂ) :
    coeffEval (a+b) z=coeffEval a z+coeffEval b z := by
  simp [coeffEval,add_mul,Finset.sum_add_distrib]

theorem powerVariation_continuous {p : ℝ} (hp : 1<p) :
    Continuous (fun q : ℂ × ℂ => powerVariation p q.1 q.2) := by
  have h := (contDiff_norm_rpow (E:=ℂ) hp).continuous_fderiv (by norm_num)
  have he : (fun q : ℂ × ℂ => powerVariation p q.1 q.2)=(fun q => (fderiv ℝ (fun x:ℂ => ‖x‖^p) q.1) q.2) := by
    funext q; rw [fderiv_norm_rpow _ hp]; rfl
  rw [he]
  exact (h.comp continuous_fst).clm_apply continuous_snd

set_option backward.isDefEq.respectTransparency true in
theorem coeffMoment_variation {n : ℕ} {p : ℝ} (hp : 1<p) (a b : CircleCoeff n) :
    HasDerivAt (fun t : ℝ => coeffMoment p (a+(t:ℂ) • b))
      (∫ x,powerVariation p (coeffBoundary a x) (coeffBoundary b x) ∂circleProbability) 0 := by
  let f (t : ℝ) (x : CirclePoint) := ‖coeffBoundary a x+t • coeffBoundary b x‖^p
  let g (t : ℝ) (x : CirclePoint) := powerVariation p (coeffBoundary a x+t • coeffBoundary b x) (coeffBoundary b x)
  have hB : Continuous (coeffBoundary b) :=
    coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)
  have hA' : Continuous (coeffBoundary a) :=
    coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)
  have hlin : Continuous (fun q : ℝ × CirclePoint => coeffBoundary a q.2+q.1 • coeffBoundary b q.2) :=
    (hA'.comp continuous_snd).add (continuous_fst.smul (hB.comp continuous_snd))
  have hF : Continuous (Function.uncurry f) := hlin.norm.rpow_const (fun _ => Or.inr (by linarith))
  have hG : Continuous (Function.uncurry g) :=
    (powerVariation_continuous hp).comp (hlin.prodMk (hB.comp continuous_snd))
  have hd (t : ℝ) (x : CirclePoint) : HasDerivAt (fun t => f t x) (g t x) t := by
    have hl : HasDerivAt (fun s : ℝ => coeffBoundary a x+s • coeffBoundary b x) (coeffBoundary b x) t := by
      have H := (hasDerivAt_const t (coeffBoundary a x)).add ((hasDerivAt_id t).smul_const (coeffBoundary b x))
      convert H using 1 <;> first | rfl | simp only [zero_add,one_smul]
    exact (hasFDerivAt_norm_rpow _ hp).comp_hasDerivAt t hl
  let J : Set ℝ := Icc (-1) 1
  have hJ : J∈𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hcomp : IsCompact (J ×ˢ (univ:Set CirclePoint)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := hcomp.bddAbove_image hG.norm.continuousOn
  have hbound : ∀ᵐ x ∂circleProbability,∀ t∈J,‖g t x‖≤C :=
    ae_of_all _ fun x t ht => hC ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩
  have hfc (t : ℝ) : Continuous (f t) := by
    unfold f
    exact ((hA'.add ((continuous_const : Continuous (fun _ : CirclePoint => t)).smul hB)).norm).rpow_const (fun _ => Or.inr (by linarith))
  have hgc : Continuous (g 0) := by
    simp only [g,zero_smul,add_zero]
    exact (powerVariation_continuous hp).comp (hA'.prodMk hB)
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability)
    (F:=f) (F':=g) (bound:=fun _ => C) hJ
    (Eventually.of_forall fun t => (hfc t).aestronglyMeasurable)
    ((hfc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hgc.aestronglyMeasurable hbound (integrable_const _) (ae_of_all _ fun x t _ => hd t x)).2
  have he (t : ℝ) : coeffMoment p (a+(t:ℂ) • b)=∫ x,f t x ∂circleProbability := by
    unfold coeffMoment f coeffBoundary
    simp_rw [coeffEval_add,coeffEval_smul]
    rfl
  have hfinal : HasDerivAt (fun t : ℝ=>∫ x,f t x ∂circleProbability) (∫ x,g 0 x ∂circleProbability) 0 := H
  rw [show (fun t : ℝ => ∫ x,f t x ∂circleProbability)=(fun t : ℝ => coeffMoment p (a+(t:ℂ) • b)) from funext (fun t=> (he t).symm)] at hfinal
  simpa only [g,zero_smul,add_zero] using hfinal

theorem actual_point_stationarity {n : ℕ} {p : ℝ} (hp : 1<p) {z : ℂ}
    (a b : CircleCoeff n) (ha : coeffEval a z=1) (hb : coeffEval b z=0)
    (hm : coeffMoment p a=pointMinimum n p z) :
    (∫ x,powerVariation p (coeffBoundary a x) (coeffBoundary b x) ∂circleProbability)=0 := by
  let f (t : ℝ) := coeffMoment p (a+(t:ℂ) • b)
  obtain ⟨c,hc,hcm,hmin⟩ := pointMinimum_attained (n:=n) (by linarith : 0<p) z
  have hnorm (t : ℝ) : coeffEval (a+(t:ℂ) • b) z=1 := by rw [coeffEval_add,coeffEval_smul,ha,hb,mul_zero,add_zero]
  have hlocal : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := hmin _ (hnorm t)
    rw [hcm,←hm] at h
    simpa [f] using h
  exact hlocal.hasDerivAt_eq_zero (coeffMoment_variation hp a b)

end R552
