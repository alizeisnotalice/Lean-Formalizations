module

public import Gap.Endpoint.CommonSpatialBounds
public import Gap.Moving.ActualSpatialFormula
public import Gap.Moving.ActualAveragingBudget
public import Gap.Moving.SpatialAverageNorm

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery InnerProductSpace
open scoped Topology ENNReal ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem CommonPhysicalSources.raw_eq_density (S : CommonPhysicalSources hn p h s ι)
    {r : ℝ} (hr : r ∈ Ioc 0 S.U) : S.raw r = S.density r := by
  funext x
  simp only [CommonPhysicalSources.density,ite_eq_left hr,CommonPhysicalSources.raw,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem CommonPhysicalSources.raw_pos (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {l : ℝ} (hl : l ∈ Ioc 0 S.U) : 0 < S.raw l x := by
  rw [S.raw_eq_density hl]
  exact (S.density_measurable_bounded hs hx).2.2.1 l hl

theorem CommonPhysicalSources.raw_derivative (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {l : ℝ} (hl : l ∈ Ioc 0 S.U) :
    DifferentiableAt ℝ (fun r => S.raw r x) l ∧
      -(201/400)*S.raw l x/l ≤ deriv (fun r => S.raw r x) l := by
  simp only [CommonPhysicalSources.raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact S.density_derivative hs hx hl

theorem CommonPhysicalSources.raw_jets (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {t : ℝ} (ht : 0 < t) :
    let D := (univ : Set (Amb n)) ×ˢ Icc t S.U
    (∀ l ∈ Icc t S.U, ContDiff ℝ ∞ (S.raw l)) ∧
      ContinuousOn (fun z : Amb n × ℝ => S.raw z.2 z.1) D ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (S.raw z.2) z.1) D ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (S.raw z.2)) z.1) D := by
  have hJ := S.spatial_jets hs ht
  have hEq (l : ℝ) (hl : l ∈ Icc t S.U) : S.raw l = S.density l :=
    S.raw_eq_density ⟨ht.trans_le hl.1,hl.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact fun l hl => (hEq l hl).symm ▸ hJ.1 l hl
  · exact hJ.2.1.congr (fun z hz => by rw [hEq z.2 hz.2])
  · exact hJ.2.2.1.congr (fun z hz => by rw [hEq z.2 hz.2])
  · exact hJ.2.2.2.congr (fun z hz => by rw [hEq z.2 hz.2])

/-- Joint spatial derivatives of the actual common cutoff integrand. -/
theorem CommonPhysicalSources.cutoff_jets (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) :
    let G := fun l x => activeSaturation s S.raw l x/l^97
    let I := Icc t S.U
    let D := (univ : Set (Amb n)) ×ˢ I
    (∀ l ∈ I, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) D := by
  let H := S.raw
  let I := Icc t S.U
  let D := (univ : Set ℝ) ×ˢ I
  let C := fun l => scaleCeiling s l/l^97
  let B := fun l => l/scaleCeiling s l
  let φ := fun l z => C l * heatCutoff (B l*z)
  let G := fun l x => activeSaturation s H l x/l^97
  have heq : G = fun l => φ l ∘ H l := by
    funext l x
    change scaleCeiling s l * heatCutoff (l*H l x/scaleCeiling s l) / l^97 =
      (scaleCeiling s l/l^97) * heatCutoff ((l/scaleCeiling s l)*H l x)
    have he : l*H l x/scaleCeiling s l = (l/scaleCeiling s l)*H l x := by ring
    rw [he]
    ring
  have hC : ContinuousOn C I := by
    have hc : ContinuousOn (scaleCeiling s) I := continuousOn_const.div (continuousOn_id.pow _)
      (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
    exact hc.div (continuousOn_id.pow _) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hB : ContinuousOn B I := by
    have hc : ContinuousOn (scaleCeiling s) I := continuousOn_const.div (continuousOn_id.pow _)
      (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
    exact continuousOn_id.div hc (fun l hl => (scaleCeiling_pos hs (ht.trans_le hl.1)).ne')
  have hSnd : MapsTo Prod.snd D I := fun z hz => hz.2
  have hBC : ContinuousOn (fun z : ℝ × ℝ => B z.2*z.1) D :=
    (hB.comp continuousOn_snd hSnd).mul continuousOn_fst
  have hCc : ContinuousOn (fun z : ℝ × ℝ => C z.2) D := hC.comp continuousOn_snd hSnd
  have hBs : ContinuousOn (fun z : ℝ × ℝ => B z.2) D := hB.comp continuousOn_snd hSnd
  have hp0 : ContinuousOn (fun z : ℝ × ℝ => φ z.2 z.1) D :=
    hCc.mul (heatCutoff_smooth.continuous.comp_continuousOn hBC)
  have hslope (l z : ℝ) : HasDerivAt (φ l) (C l*(saturationSlope (B l*z)*B l)) z := by
    have hb := (hasDerivAt_id z).const_mul (B l)
    simpa only [φ, Function.comp_def,id_eq,mul_one] using
      ((hasDerivAt_heatCutoff (B l*z)).comp z hb).const_mul (C l)
  have hp1 : ContinuousOn (fun z : ℝ × ℝ => deriv (φ z.2) z.1) D := by
    simp_rw [(hslope _ _).deriv]
    exact hCc.mul ((saturationSlope_smooth.continuous.comp_continuousOn hBC).mul hBs)
  have hslope2 (l z : ℝ) : deriv (deriv (φ l)) z =
      C l*((deriv saturationSlope (B l*z)*B l)*B l) := by
    simp_rw [show deriv (φ l) = fun z => C l*(saturationSlope (B l*z)*B l) from funext fun z => (hslope l z).deriv]
    have hd := (saturationSlope_smooth.differentiable (by simp) (B l*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (B l))
    simpa only [Function.comp_def,id_eq,mul_one] using ((hd.mul_const (B l)).const_mul (C l)).deriv
  have hp2 : ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (φ z.2)) z.1) D := by
    simp_rw [hslope2]
    have hDs : Continuous (deriv saturationSlope) := saturationSlope_smooth.continuous_deriv (by simp)
    exact hCc.mul (((hDs.comp_continuousOn hBC).mul hBs).mul hBs)
  have hφ (l : ℝ) : ContDiff ℝ ∞ (φ l) :=
    contDiff_const.mul (heatCutoff_smooth.comp (contDiff_const.mul contDiff_id))
  have hH (l : ℝ) (hl : l ∈ I) : ContDiff ℝ ∞ (H l) :=
    (S.raw_jets hs.le ht).1 l hl
  have hJ := (S.raw_jets hs.le ht).2
  have hchain := joint_spatial_chain hH (fun l _ => hφ l) hJ.1 hJ.2.1 hJ.2.2 hp0 hp1 hp2
  change (∀ l ∈ I, ContDiff ℝ ∞ (G l)) ∧ _
  have hJs : ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ I) ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ I) ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ I) := by
    rw [heq]
    exact hchain
  exact ⟨fun l hl => by rw [heq]; exact (hφ l).comp (hH l hl),hJs⟩


/-- The pointwise spatial and time budget before averaging the actual
saturated common density. -/
theorem CommonPhysicalSources.saturation_bounds (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {l : ℝ} (hInterval : l ∈ Ioc 0 S.U) :
    let m := activeSaturation s S.raw
    let a := activeSaturationRemainder s S.raw
    let d := l * deriv (fun r => m r x) l + 48*m l x
    let e := l * deriv (fun r => a r x) l + 48*a l x
    0 < m l x ∧ 0 ≤ a l x ∧ a l x ≤ m l x ∧
      l*(‖gradS (m l) x‖^2 / m l x) ≤ 32*d ∧
      l*|lapS (m l) x| ≤ d+32*e := by
  have hl := hInterval.1
  have hlU := hInterval.2
  dsimp only
  let H := S.raw
  let w := movingRawWeight H
  let c := scaleCeiling s
  let d := deriv (fun r => w r x) l
  let E := l*d+48*w l x
  let Hdot := deriv (fun r => H r x) l
  have hH := S.raw_pos hs hx hInterval
  have hw₀ : 0 < w l x := mul_pos hl hH
  have hc : 0 < c l := div_pos hs (pow_pos hl _)
  have hHs : ContDiff ℝ ∞ (H l) := (S.raw_jets hs.le hl).1 l ⟨le_rfl,hlU⟩
  have hws : ContDiff ℝ ∞ (w l) := hHs.const_smul l
  have hHd := S.raw_derivative hs.le hx hInterval
  have hwd := (hasDerivAt_id l).mul hHd.1.hasDerivAt
  change HasDerivAt (fun r => w r x) (1*H l x+l*Hdot) l at hwd
  have hE₀ : 0 ≤ Hdot+(201/400)*H l x/l := by
    have hi := hHd.2
    change -(201/400)*H l x/l ≤ Hdot at hi
    exact neg_le_iff_add_nonneg.mp (by simpa only [neg_div,neg_mul] using hi)
  have hEeq : E = l^2*(Hdot+(201/400)*H l x/l) + (19399/400)*w l x := by
    dsimp [E,d]
    rw [hwd.deriv]
    dsimp only [w,movingRawWeight]
    field_simp [hl.ne']
    ; ring
  have hE : 0 ≤ E := by rw [hEeq]; positivity
  have hG := (S.raw_spatial_bounds hs hx hInterval).1
  change ‖gradS (H l) x‖^2 ≤ 32*H l x*(Hdot+(201/400)*H l x/l) at hG
  have hgrad : l*(‖gradS (w l) x‖^2 / w l x) ≤ 32*E := by
    have hS : w l = l • H l := rfl
    rw [hS,congrFun (gradS_smul l hHs) x,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    change l * ((l*‖gradS (H l) x‖)^2/(l*H l x)) ≤ 32*E
    have hEq : l * ((l*‖gradS (H l) x‖)^2/(l*H l x)) =
        l^2*(‖gradS (H l) x‖^2/(H l x)) := by field_simp [hl.ne',hH.ne']
    rw [hEq,hEeq]
    have hi : ‖gradS (H l) x‖^2/(H l x) ≤ 32*(Hdot+(201/400)*H l x/l) := by
      rw [div_le_iff₀ hH]
      nlinarith only [hG]
    have hi' := mul_le_mul_of_nonneg_left hi (sq_nonneg l)
    have hw₀' := hw₀.le
    linarith only [hi',hw₀']
  have hL := (S.raw_spatial_bounds hs hx hInterval).2
  change |lapS (H l) x| ≤ Hdot+(5/4)*H l x/l at hL
  have hlap : l*|lapS (w l) x| ≤ E := by
    have hS : w l = l • H l := rfl
    rw [hS,congrFun (lapS_smul l hHs) x,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hl,hEeq]
    have hL' := mul_le_mul_of_nonneg_left hL (sq_nonneg l)
    have he : l^2*(Hdot+(5/4)*H l x/l) =
        l^2*(Hdot+(201/400)*H l x/l) + (299/400)*w l x := by
      dsimp only [w,movingRawWeight]
      field_simp [hl.ne']
      ; ring
    rw [he] at hL'
    linarith only [hL',hw₀.le]
  have hsp := spatial_saturation_bounds hn hws hl hc hx hw₀ hE hgrad hlap
  have htime := scaled_cutoff_time_derivative (c := c) hl hc (hasDerivAt_scaleCeiling s hl)
    (show HasDerivAt (fun r => w r x) d l from by rw [show d = _ from hwd.deriv]; exact hwd)
  change _ = saturationSlope (w l x/c l)*E ∧
    _ = (-deriv saturationSlope (w l x/c l))*(w l x/c l)*E at htime
  have hr := div_pos hw₀ hc
  have hcut : 0 < heatCutoff (w l x/c l) := by
    by_cases hlow : w l x/c l ≤ 1/2
    · rwa [heatCutoff_eq_id hr.le hlow]
    · have hp := heatCutoff_monotone (le_of_not_ge hlow)
      rw [heatCutoff_eq_id (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl] at hp
      exact (by norm_num : (0 : ℝ) < 1/2).trans_le hp
  refine ⟨mul_pos hc hcut,mul_nonneg hc.le (cutoffRemainder_nonneg hr.le),
    mul_le_mul_of_nonneg_left (cutoffRemainder_le hr.le) hc.le,?_,?_⟩
  · rw [show l * deriv (fun r => activeSaturation s H r x) l + 48 * activeSaturation s H l x = _
      from htime.1]
    calc _ ≤ 32*saturationSlope (w l x/c l)*E := hsp.1
         _ = _ := by ring
  · rw [show l * deriv (fun r => activeSaturation s H r x) l + 48 * activeSaturation s H l x = _
      from htime.1,
     show l * deriv (fun r => activeSaturationRemainder s H r x) l + 48 *
        activeSaturationRemainder s H l x = _ from htime.2]
    calc _ ≤ saturationSlope (w l x/c l)*E +
        32*(-deriv saturationSlope (w l x/c l))*(w l x/c l)*E := hsp.2
         _ = _ := by ring

end YauGap.Endpoint
