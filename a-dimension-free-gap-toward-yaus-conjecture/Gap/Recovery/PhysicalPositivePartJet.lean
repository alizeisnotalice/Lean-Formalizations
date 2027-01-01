module
public import Gap.Recovery.ActualPhaseP18Tail
public import Gap.Recovery.VolumeHOneClosed
public import Gap.Endpoint.TailPositivePart

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Filter Set InnerProductSpace Moving Selection Limit
open scoped ContDiff InnerProductSpace Topology ENNReal
variable {n : ℕ}
theorem volumeHOne_comp_scalar_lipschitz {V : Amb n → ℝ} {D : Amb n → Amb n}
    (hV : VolumeHOne V D) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hLip : LipschitzWith 1 f) (hDeriv : ∀ x, |deriv f x| ≤ 1) :
    VolumeHOne (fun x ↦ f (V x)) (fun x ↦ deriv f (V x) • D x) := by
  let μ := round n
  obtain ⟨hVl,hDl,U,hU,hUM,hUD⟩ := hV
  let Q j := f ∘ U j
  have hQ (j : ℕ) : ContDiff ℝ ∞ (Q j) := hf.comp (hU j)
  have hUd (j : ℕ) : MemLp (gradS (U j)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hUL (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  let Vp := hVl.toLp V
  let Up j := (hUL j).toLp (U j)
  have hUlim : Tendsto Up atTop (𝓝 Vp) := tendsto_toLp_of_norm_sq_difference hUL hVl
    (by simpa only [Real.norm_eq_abs,sq_abs] using hUM)
  obtain ⟨k,hk,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hUlim).exists_seq_tendsto_ae
  have hP' : ∀ᵐ x ∂μ, ∀ j, Up (k j) x = U (k j) x := ae_all_iff.mpr fun j ↦ (hUL (k j)).coeFn_toLp
  have hP : ∀ᵐ x ∂μ, Tendsto (fun j ↦ U (k j) x) atTop (𝓝 (V x)) := by
    filter_upwards [hPoint,hP',hVl.coeFn_toLp] with x hx hy hz
    have hJ : Tendsto (fun j ↦ Up (k j) x) atTop (𝓝 (Vp x)) := hx
    rw [show Vp x=V x from hz] at hJ
    exact hJ.congr (fun j ↦ hy j)
  have hfd : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hMeas := hf.continuous.comp_aestronglyMeasurable hVl.aestronglyMeasurable
  have hM : AEStronglyMeasurable (fun x ↦ deriv f (V x)) μ := hfd.comp_aestronglyMeasurable hVl.aestronglyMeasurable
  have hMd (j : ℕ) : AEStronglyMeasurable (fun x ↦ deriv f (U (k j) x)) μ :=
    (hfd.comp (hU (k j)).continuous).aestronglyMeasurable
  have hPd : ∀ᵐ x ∂μ, Tendsto (fun j ↦ deriv f (U (k j) x)) atTop (𝓝 (deriv f (V x))) :=
    hP.mono fun _ hx ↦ hfd.continuousAt.tendsto.comp hx
  have hL : LipschitzWith 1 (fun x => f x-f 0) := by
    intro x y
    simpa only [edist_dist,Real.dist_eq,sub_sub_sub_cancel_right] using hLip x y
  have hW₀ := hL.comp_memLp (by simp) hVl
  have hW : MemLp (fun x ↦ f (V x)) 2 μ := by
    have hEq : ((fun x => f x - f 0) ∘ V + fun x => f 0) = (fun x=>f (V x)) := by
      funext x
      change f (V x)-f 0+f 0=f (V x)
      exact sub_add_cancel _ _
    rw [← hEq]
    exact hW₀.add (memLp_const (f 0))
  have hD : MemLp (fun x ↦ deriv f (V x) • D x) 2 μ := memLp_round_bdd_smul hM hDl (ae_of_all _ fun x ↦ hDeriv (V x))
  refine ⟨hW,hD,(fun j ↦ Q (k j)),(fun j ↦ hQ (k j)),?_,?_⟩
  · have hLimit := hUM.comp hk.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
    apply integral_mono (((hQ (k j)).continuous |> memLp_roundSupport (round_support n)).sub hW |>.integrable_sq)
      (((hUL (k j)).sub hVl).integrable_sq)
    intro x
    have he := hLip.norm_sub_le (U (k j) x) (V x)
    simp only [NNReal.coe_one,one_mul,Real.norm_eq_abs] at he
    change (f (U (k j) x)-f (V x))^2≤(U (k j) x-V x)^2
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) he 2
  · have hConv := strongLTwo_smul_convergence hMd hM (by norm_num : (0:ℝ) ≤ 1)
      (fun j ↦ ae_of_all _ fun x ↦ hDeriv (U (k j) x)) (ae_of_all _ fun x ↦ hDeriv (V x)) hPd
      (fun j ↦ hUd (k j)) hDl (hUD.comp hk.tendsto_atTop)
    have hEq (j : ℕ) : gradS (Q (k j)) = fun x ↦ deriv f (U (k j) x) • gradS (U (k j)) x :=
      round_gradient_chain ((hU (k j)).differentiable (by simp)) (hf.differentiable (by simp))
    simpa only [hEq] using hConv

private def jetSmoothPart (ε c x : ℝ) : ℝ :=
  (Real.sqrt ((x-c)^2+ε^2)+(x-c))/2

private theorem jetSmoothPart_smooth {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ContDiff ℝ ∞ (jetSmoothPart ε c) :=
  ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
    (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg (x-c)) (sq_pos_of_pos hε)).ne')
    |>.add (contDiff_id.sub contDiff_const)).div_const 2

private theorem jetSmoothPart_hasDerivAt {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    HasDerivAt (jetSmoothPart ε c) (((x-c)/Real.sqrt ((x-c)^2+ε^2)+1)/2) x := by
  have h : 0 < (x-c)^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hh := (Real.hasDerivAt_sqrt h.ne').comp x
    ((((hasDerivAt_id x).sub_const c).pow 2).add_const (ε^2))
  have hm := (hh.add ((hasDerivAt_id x).sub_const c)).div_const 2
  convert hm using 1
  · rfl
  · have hS := (Real.sqrt_pos_of_pos h).ne'
    norm_num [id]
    field_simp

private theorem jetSmoothPart_bound {ε c x : ℝ} (hε : 0 < ε) :
    max (x-c) 0 ≤ jetSmoothPart ε c x ∧ jetSmoothPart ε c x ≤ max (x-c) 0 + ε/2 := by
  let z := x-c
  have h₁ : |z| ≤ Real.sqrt (z^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs z]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h₂ : Real.sqrt (z^2+ε^2) ≤ |z|+ε := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [sq_abs z,mul_nonneg (abs_nonneg z) hε.le]
  have hMax : (|z|+z)/2 = max z 0 := by
    rcases le_or_gt 0 z with h|h
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
    · rw [abs_of_neg h,max_eq_right h.le]
      ring
  change max z 0 ≤ (Real.sqrt (z^2+ε^2)+z)/2 ∧
    (Real.sqrt (z^2+ε^2)+z)/2 ≤ max z 0+ε/2
  rw [← hMax]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem jetSmoothPart_derivative_abs {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    |deriv (jetSmoothPart ε c) x| ≤ 1 := by
  rw [(jetSmoothPart_hasDerivAt hε c x).deriv]
  let z := x-c
  have hS : 0 < Real.sqrt (z^2+ε^2) :=
    Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hb : |z| ≤ Real.sqrt (z^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs z]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hb' : |z/Real.sqrt (z^2+ε^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos hS,div_le_one₀ hS]
    exact hb
  have hb'' := abs_le.mp hb'
  exact abs_le.mpr ⟨by linarith only [hb''.1],by linarith only [hb''.2]⟩


/-- The actual weak positive threshold with its measurable first jet.
The coefficient 1/2 at the level set is harmless and is the true chosen
strong limit of the smooth approximants; its absolute value is ≤1. -/
def positivePartJetFactor (c v : ℝ) : ℝ :=
  if v<c then 0 else if c<v then 1 else 1/2

theorem positivePartJetFactor_measurable (c : ℝ) : Measurable (positivePartJetFactor c) := by
  unfold positivePartJetFactor
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

theorem positivePartJetFactor_abs_le_one (c v : ℝ) : |positivePartJetFactor c v|≤1 := by
  unfold positivePartJetFactor
  split <;> simp
  split <;> norm_num

theorem volumeHOne_positive_threshold {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (h : VolumeHOne v dv) {c : ℝ} (hc : 0≤c) :
    VolumeHOne (fun x=>max (v x-c) 0)
      (fun x=>positivePartJetFactor c (v x) • dv x) := by
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have he (j : ℕ) : 0<ε j := by unfold ε; positivity
  have heL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ j := jetSmoothPart (ε j) c
  have hφ (j : ℕ) := jetSmoothPart_smooth (he j) c
  have hDer (j : ℕ) (x : ℝ) := jetSmoothPart_derivative_abs (he j) c x
  have hLip (j : ℕ) : LipschitzWith 1 (φ j) := by
    apply lipschitzWith_of_nnNorm_deriv_le ((hφ j).differentiable (by simp))
    intro x
    exact_mod_cast (by simpa only [Real.norm_eq_abs] using hDer j x : ‖deriv (φ j) x‖≤(1:ℝ))
  have hPair (j : ℕ) := volumeHOne_comp_scalar_lipschitz h (hφ j) (hLip j) (hDer j)
  let g : Amb n→ℝ := fun x=>max (v x-c) 0
  let d : Amb n→Amb n := fun x=>positivePartJetFactor c (v x) • dv x
  have hg : MemLp g 2 (round n) := by
    apply h.1.of_le (show AEStronglyMeasurable g (round n) from
      ((h.1.aemeasurable.sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable)
    exact ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [le_abs_self (v x),hc]) (abs_nonneg _)
  have hdMeas := (positivePartJetFactor_measurable c).comp_aemeasurable h.1.aemeasurable
  have hd : MemLp d 2 (round n) := memLp_round_bdd_smul hdMeas.aestronglyMeasurable h.2.1
    (ae_of_all _ fun x=>positivePartJetFactor_abs_le_one c (v x))
  refine Recovery.volumeHOne_of_strong_weak_pairs hPair hg hd ?_ ?_
  · have hf : Tendsto (fun j=>(ε j/2)^2) atTop (𝓝 0) := by
      simpa using (heL.div_const 2).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun _=>integral_nonneg fun _=>sq_nonneg _) (fun j=>?_ )
    rw [show (ε j/2)^2=(∫ _ : Amb n,(ε j/2)^2 ∂round n) by simp]
    apply integral_mono (((hPair j).1.sub hg).integrable_sq) (integrable_const _)
    intro x
    change (φ j (v x)-g x)^2≤_
    obtain ⟨h₁,h₂⟩ := jetSmoothPart_bound (c:=c) (x:=v x) (he j)
    have hb : |φ j (v x)-g x|≤ε j/2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [h₂]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  · have hLim (x : Amb n) : Tendsto (fun j=>deriv (φ j) (v x)) atTop
        (𝓝 (positivePartJetFactor c (v x))) := by
      have heq : (fun j=>deriv (φ j) (v x)) = (fun j=>((v x-c)/Real.sqrt ((v x-c)^2+(ε j)^2)+1)/2) :=
        funext fun j=>(jetSmoothPart_hasDerivAt (he j) c (v x)).deriv
      rw [heq]
      by_cases hz : v x=c
      · simp only [hz,sub_self,zero_div,zero_add,positivePartJetFactor,lt_irrefl,ite_false]
        exact tendsto_const_nhds
      · have hS : Tendsto (fun j=>Real.sqrt ((v x-c)^2+(ε j)^2)) atTop
            (𝓝 |v x-c|) := by
          have h := ((heL.pow 2).const_add ((v x-c)^2)).sqrt
          change Tendsto (fun j=>Real.sqrt ((v x-c)^2+(ε j)^2)) atTop
            (𝓝 (Real.sqrt ((v x-c)^2+(0:ℝ)^2))) at h
          simpa only [zero_pow (by decide : 2≠0),add_zero,Real.sqrt_sq_eq_abs] using h
        have hR := ((tendsto_const_nhds (x:=v x-c)).div hS (abs_ne_zero.mpr (sub_ne_zero.mpr hz))).add_const 1 |>.div_const 2
        change Tendsto (fun j=>((v x-c)/Real.sqrt ((v x-c)^2+(ε j)^2)+1)/2) atTop (𝓝 (((v x-c)/|v x-c|+1)/2)) at hR
        rcases lt_or_gt_of_ne hz with hl|hr
        · have hh : (v x-c)/|v x-c| = -1 := by rw [abs_of_neg (sub_neg.mpr hl),div_neg,div_self (sub_ne_zero.mpr hz)]
          simpa only [positivePartJetFactor,hl,ite_true,hh,neg_add_cancel,zero_div] using hR
        · have hh : (v x-c)/|v x-c| = 1 := by rw [abs_of_pos (sub_pos.mpr hr),div_self (sub_ne_zero.mpr hz)]
          have hn : ¬v x<c := not_lt.mpr hr.le
          simpa only [positivePartJetFactor,hn,hr,ite_false,ite_true,hh,show (1:ℝ)+1=2 by norm_num,div_self (by norm_num : (2:ℝ)≠0)] using hR
    exact strongLTwo_smul_convergence (fun j =>
      ((show ContDiff ℝ ((∞:ℕ∞ω)+1) (φ j) by simpa using hφ j).deriv'.continuous).comp_aestronglyMeasurable h.1.aestronglyMeasurable)
      hdMeas.aestronglyMeasurable (by norm_num : (0:ℝ)≤1)
      (fun j => ae_of_all _ fun x=>hDer j (v x))
      (ae_of_all _ fun x=>positivePartJetFactor_abs_le_one c (v x)) (ae_of_all _ hLim)
      (fun _=>h.2.1) h.2.1 (by simp)

end YauGap.Geometry
