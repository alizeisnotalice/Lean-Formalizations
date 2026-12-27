module
public import R551.ActualTailWindow
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

abbrev ComplexL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
abbrev RealL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))
abbrev PositiveL2 (d : ℕ) := {w : RealL2 d // ∀ᵐ t ∂volume, 0≤w t}

def tailGoodComplex {d : ℕ} (ε : ℕ→ℝ) : Set (ComplexL2 d) :=
  {w | actualRetrieval (w : Space d→ℂ) (timeTailClass ε)}

def tailGoodReal {d : ℕ} (ε : ℕ→ℝ) : Set (RealL2 d) :=
  {w | actualRetrieval (fun t=>(w t:ℂ)) (timeTailClass ε)}

def tailGoodPositive {d : ℕ} (ε : ℕ→ℝ) : Set (PositiveL2 d) :=
  {w | w.val∈tailGoodReal ε}

theorem actualSTFT_congr_window {d : ℕ} {w v : Space d→ℂ}
    (h : w=ᵐ[volume] v) (f : Space d→ℂ) (z : Space d×Space d) :
    actualSTFT w f z=actualSTFT v f z := by
  unfold actualSTFT
  apply integral_congr_ae
  have h' := (measurePreserving_add_right volume (-z.1)).quasiMeasurePreserving.ae_eq h
  filter_upwards [h'] with t ht
  simpa [sub_eq_add_neg] using congrArg (fun q=>f t*q*angularModulation z.2 t) ht

theorem actualRetrieval_congr_window {d : ℕ} {w v : Space d→ℂ}
    (h : w=ᵐ[volume] v) (F : (Space d→ℂ)→Prop) :
    actualRetrieval w F ↔ actualRetrieval v F := by
  unfold actualRetrieval
  simp_rw [actualSTFT_congr_window h]

theorem tailGoodComplex_dense {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ) (hpos : ∀ n,0<ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) : Dense (tailGoodComplex (d:=d) ε) := by
  apply Metric.dense_iff.mpr
  intro w r hr
  let P := makeImplantConfig hd ε hpos hlim (δ:=r/4) (by positivity)
  let w₀ : ImplantConfig.RawL2 d := ⟨w,Lp.memLp w⟩
  let v := (P.window_memLp w₀).toLp (P.window w₀)
  have hv : (v:Space d→ℂ)=ᵐ[volume] P.window w₀ := MemLp.coeFn_toLp _
  refine ⟨v,?_ ,?_⟩
  · rw [mem_ball,dist_eq_norm]
    have he : v-w=((P.window_memLp w₀).sub w₀.property).toLp (P.window w₀-w₀.val) := by
      rw [MemLp.toLp_sub (P.window_memLp w₀) w₀.property]
      have h : w₀.property.toLp w₀.val=w := Lp.toLp_coeFn w w₀.property
      rw [h]
    rw [he,Lp.norm_toLp]
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal (2*P.η)≠⊤) (P.window_close w₀)
    rw [ENNReal.toReal_ofReal (by positivity [P.ηpos])] at h
    exact h.trans_lt (by dsimp [P,makeImplantConfig]; linarith)
  · exact (actualRetrieval_congr_window hv _).mpr (implant_window_retrieves P w₀)

theorem real_perturbation_close {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ) (hpos : ∀ n,0<ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (w : RealL2 d) (r : ℝ) (hr : 0<r) :
    ∃ v : RealL2 d, dist v w<r ∧ v∈tailGoodReal ε ∧ ∀ᵐ t ∂volume, w t≤v t := by
  let P := makeImplantConfig hd ε hpos hlim (δ:=r/4) (by positivity)
  let w₀ : ImplantConfig.RawL2 d := ⟨fun t=>(w t:ℂ),(Lp.memLp w).ofReal⟩
  let V (t : Space d) := w t+gaussianMixture P.atomWeight (P.atomCenter w₀) t
  have he (t : Space d) : (V t:ℂ)=P.window w₀ t := by
    rw [ImplantConfig.window,Pi.add_apply,P.implant_atom_series]
    simp [V,w₀]
  have hm := (P.window_memLp w₀).re
  have hEq : (fun t=>(P.window w₀ t).re)=V := by
    funext t
    rw [←he,Complex.ofReal_re]
  change MemLp (fun t=>(P.window w₀ t).re) 2 volume at hm
  rw [hEq] at hm
  let v := hm.toLp V
  have hv : (v:Space d→ℝ)=ᵐ[volume] V := MemLp.coeFn_toLp _
  refine ⟨v,?_ ,?_ ,?_⟩
  · rw [dist_eq_norm,show v-w=(hm.sub (Lp.memLp w)).toLp (V-(w:Space d→ℝ)) by rw [MemLp.toLp_sub hm (Lp.memLp w),Lp.toLp_coeFn],Lp.norm_toLp]
    have hnorm : eL2 (V-(w:Space d→ℝ)) volume=eL2 (P.window w₀-w₀.val) volume := by
      apply eLpNorm_congr_norm_ae (hm.sub (Lp.memLp w)).aestronglyMeasurable
        ((P.window_memLp w₀).sub w₀.property).aestronglyMeasurable
      filter_upwards with t
      rw [Pi.sub_apply,Pi.sub_apply,←he]
      change ‖V t-w t‖=‖(V t:ℂ)-(w t:ℂ)‖
      rw [←Complex.ofReal_sub,Complex.norm_real]
    change (eL2 (V-(w:Space d→ℝ)) volume).toReal<r
    rw [hnorm]
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal (2*P.η)≠⊤) (P.window_close w₀)
    rw [ENNReal.toReal_ofReal (by positivity [P.ηpos])] at h
    exact h.trans_lt (by dsimp [P,makeImplantConfig]; linarith)
  · have h : (fun t=>(v t:ℂ))=ᵐ[volume] P.window w₀ := hv.mono (fun t ht=>by change (v t:ℂ)=P.window w₀ t; rw [ht,he])
    exact (actualRetrieval_congr_window h _).mpr (implant_window_retrieves P w₀)
  · filter_upwards [hv] with t ht
    rw [ht]
    exact le_add_of_nonneg_right (P.remainder_real_nonneg w₀ t)

theorem tailGoodReal_dense {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ) (hpos : ∀ n,0<ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) : Dense (tailGoodReal (d:=d) ε) := by
  apply Metric.dense_iff.mpr
  intro w r hr
  obtain ⟨v,hv,hg,_⟩ := real_perturbation_close hd ε hpos hlim w r hr
  exact ⟨v,hv,hg⟩

theorem tailGoodPositive_dense {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ) (hpos : ∀ n,0<ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) : Dense (tailGoodPositive (d:=d) ε) := by
  apply Metric.dense_iff.mpr
  intro w r hr
  obtain ⟨v,hv,hg,hmon⟩ := real_perturbation_close hd ε hpos hlim w.val r hr
  have hnon : ∀ᵐ t ∂volume, 0≤v t := by filter_upwards [hmon,w.property] with t h1 h2; exact h2.trans h1
  exact ⟨⟨v,hnon⟩,hv,hg⟩

end R551
