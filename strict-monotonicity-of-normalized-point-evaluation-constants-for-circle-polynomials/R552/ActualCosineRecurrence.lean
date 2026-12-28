module
public import R552.ActualDegreeOneCrosswalk
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Real
open scoped ENNReal Interval BigOperators

theorem cosineCircleMean_recurrence {p : ℝ} (hp : 0<p) :
    cosineCircleMean (p+2)=((p+1)/(p+2))*cosineCircleMean p := by
  let f (t : ℝ) := sin t*|cos t|^(p+1)
  let g (t : ℝ) := (p+2)*|cos t|^(p+2)-(p+1)*|cos t|^p
  have hderiv : ∀ t∈Ioo (-(π/2)) (π/2), HasDerivAt f (g t) t := by
    intro t ht
    have hcos := cos_pos_of_mem_Ioo ht
    have hloc : (fun u : ℝ => sin u*(cos u)^(p+1))=ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simp [f,abs_of_pos (cos_pos_of_mem_Ioo hu)]
    have hd := (hasDerivAt_sin t).mul ((hasDerivAt_cos t).rpow_const (p:=p+1) (Or.inl hcos.ne'))
    have hh : cos t*cos t^(p+1)+sin t*(-sin t*(p+1)*cos t^((p+1)-1))=g t := by
      have h1 : cos t*cos t^(p+1)=cos t^(p+2) := by
        calc cos t*cos t^(p+1) = cos t^(1:ℝ)*cos t^(p+1) := by rw [Real.rpow_one]
          _=cos t^(1+(p+1)) := (Real.rpow_add hcos _ _).symm
          _=_ := by congr 1; ring
      have h2 : cos t^(p+2)=cos t^p*(cos t)^2 := by rw [Real.rpow_add hcos,Real.rpow_two]
      unfold g
      rw [abs_of_pos hcos,show p+1-1=p by ring,h1,h2]
      linear_combination -(p+1)*cos t^p*(sin_sq_add_cos_sq t)
    exact (hd.congr_of_eventuallyEq hloc.symm).congr_deriv hh
  have hf : Continuous f := continuous_sin.mul
    (continuous_cos.abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hg : Continuous g := (continuous_const.mul (continuous_cos.abs.rpow_const
    (fun _ => Or.inr (by linarith)))).sub (continuous_const.mul
      (continuous_cos.abs.rpow_const (fun _ => Or.inr hp.le)))
  have he : (∫ t in -(π/2)..π/2,g t)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [pi_pos]) hf.continuousOn hderiv (hg.intervalIntegrable _ _)]
    simp [f,Real.zero_rpow (show p+1≠0 by linarith)]
  unfold g at he
  have hi1 : IntervalIntegrable (fun t : ℝ => (p+2)*|cos t|^(p+2)) volume (-(π/2)) (π/2) :=
    (continuous_const.mul (continuous_cos.abs.rpow_const (fun _ => Or.inr (show 0≤p+2 by linarith)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => (p+1)*|cos t|^p) volume (-(π/2)) (π/2) :=
    (continuous_const.mul (continuous_cos.abs.rpow_const (fun _ => Or.inr hp.le))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  unfold cosineCircleMean
  field_simp [pi_ne_zero,show p+2≠0 by linarith]
  linarith

def cosineEntropy (p : ℝ) : ℝ :=
  (∫ t in -(π/2)..π/2,powerEntropy |cos t| p)/π

theorem cosineCircleMean_hasDerivAt {p : ℝ} (hp : 0<p) :
    HasDerivAt cosineCircleMean (cosineEntropy p) p := by
  let μ := volume.restrict (Ioc (-(π/2)) (π/2))
  let J := Icc (p/2) (p+1)
  let B := {q : ℝ // q∈J}
  let toP (q : B) : PositiveExponent := ⟨q.1,by have h : p/2≤q.1:=q.2.1; linarith⟩
  have htoP : Continuous toP := continuous_subtype_val.subtype_mk _
  let K := Icc (-(π/2)) (π/2)
  let W := {x : ℝ // x∈K}
  have hE : Continuous (fun q : B × W => powerEntropy |cos (q.2:ℝ)| (q.1:ℝ)) := by
    exact powerEntropy_joint_continuous.comp
      (((continuous_cos.comp (continuous_subtype_val.comp continuous_snd)).nnnorm).prodMk
        (htoP.comp continuous_fst))
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact J)
  letI : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact K)
  obtain ⟨C,hC⟩ := (isCompact_univ (X:=B × W)).bddAbove_image hE.norm.continuousOn
  have hb : ∀ᵐ x ∂μ,∀ q∈J,‖powerEntropy |cos x| q‖≤C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx q hq
    exact hC ⟨(⟨q,hq⟩,⟨x,⟨hx.1.le,hx.2⟩⟩),mem_univ _,rfl⟩
  have hcont (q : ℝ) (hq : 0<q) : Continuous (fun x : ℝ => |cos x|^q) :=
    continuous_cos.abs.rpow_const (fun _ => Or.inr hq.le)
  have hEcont : Continuous (fun x : ℝ => powerEntropy |cos x| p) :=
    powerEntropy_joint_continuous.comp (continuous_cos.nnnorm.prodMk (continuous_const : Continuous (fun _ : ℝ => (⟨p,hp⟩ : PositiveExponent))))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (bound:=fun _ => C)
    (F:=fun q x => |cos x|^q) (F':=fun q x => powerEntropy |cos x| q)
    (Icc_mem_nhds (by linarith) (by linarith)) (by
      filter_upwards [Ioi_mem_nhds hp] with q hq
      exact (hcont q hq).aestronglyMeasurable)
    ((hcont p hp).integrableOn_Ioc) hEcont.aestronglyMeasurable hb (integrable_const _)
    (ae_of_all _ fun x q hq => hasDerivAt_power (abs_nonneg _) (by have h : p/2≤q:=hq.1; linarith))).2
  unfold cosineCircleMean cosineEntropy
  simp only [intervalIntegral.integral_of_le (show -(π/2)≤π/2 by linarith [pi_pos])]
  exact hd.div_const π

end R552
