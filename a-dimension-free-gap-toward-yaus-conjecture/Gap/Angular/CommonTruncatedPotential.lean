module

public import Gap.Angular.CommonComponentPotential
public import Gap.Endpoint.CommonSaturatedJets
public import Gap.Moving.PotentialTestGreen

open MeasureTheory Filter Set InnerProductSpace YauGap.Heat YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Early truncated Laplacian of the true common potential, using the
positive auxiliary correction of each component before taking the sum. -/
theorem common_truncated_early_potential_laplacian (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htU : 2*t ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hC : Q.scale t x ≤ scaleCeiling s t/(2^52 : ℝ)) :
    -(∫ l in a..t,lapS (Q.density l) x) ≤ Q.density a x+(3/2)*Q.scale t x/t := by
  let τ := weighted ρ
  let P l := lapS (Q.density l) x
  let R (i : ι) r := auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (Q.component i).ε) r p ((Q.component i).auxiliary r)
  let HR i r := stressHeatApply τ (R i r) r x
  let H i r := (Q.component i).density r x
  let L i r := H i r-2*HR i r
  let D i r := ∫ y,kernel n r x y * auxiliaryQuartic_dot
    (commonAuxiliaryCorrectionCoeff (Q.component i).ε) r p h ((Q.component i).auxiliary r) y ∂τ
  let F r := ∑ i ∈ Q.indices,Q.c i*L i r
  have ht : 0 < t := ha.trans_le hat
  have htU' : t ≤ Q.U := by linarith only [ht,htU]
  have hlU (l : ℝ) (hl : l ∈ Icc a t) : l ∈ Ioc 0 Q.U := ⟨ha.trans_le hl.1,hl.2.trans htU'⟩
  have hEv (i : ι) (hi : i ∈ Q.indices) (l : ℝ) (hl : l ∈ Icc a t) :=
    let O := Q.component i
    common_component_potential_evolution hn p h hs.le O.ε_pos O.b_nonneg O.M_nonneg O.u O.q O.source_bound O.obstacle_eq
      (hlU l hl).1 ((hlU l hl).2.trans (Q.within_times i hi)) hx
  have hP : ContinuousOn P (Icc a t) := by
    let j : ℝ → Amb n × ℝ := fun l ↦ (x,l)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hJ := (Q.spatial_jets hs.le ha).2.2.2
    have hC := hJ.comp hj.continuousOn (fun l (hl : l ∈ Icc a t) ↦ ⟨mem_univ _,hl.1,(hlU l hl).2⟩)
    exact (roundLapPost x).continuous.comp_continuousOn hC
  let P₀ := IccExtend hat (fun l : Icc a t ↦ P l)
  have hP₀ : Continuous P₀ := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hP)
  have hPP (l : ℝ) (hl : l ∈ Icc a t) : P₀ l = P l := IccExtend_of_mem _ _ hl
  let Φ l := F l-∫ r in a..l,P₀ r
  have hL (i : ι) (hi : i ∈ Q.indices) (l : ℝ) (hl : l ∈ Icc a t) :
      HasDerivAt (L i) (D i l+lapS ((Q.component i).density l) x-2*deriv (HR i) l) l := by
    have he := hEv i hi l hl
    exact he.1.sub (he.2.1.hasDerivAt.const_mul 2)
  have hLapSum (l : ℝ) (hl : l ∈ Icc a t) : ∑ i ∈ Q.indices,Q.c i*lapS ((Q.component i).density l) x = P l := by
    rw [show P l = lapS (Q.raw l) x by unfold P; rw [Q.raw_eq_density (hlU l hl)]]
    have hSmooth (i : ι) (hi : i ∈ Q.indices) : ContDiff ℝ ∞ ((Q.component i).density l) := by
      let O := Q.component i
      have hE : O.density l = fun y ↦ stressHeatApply τ (O.heatSource hs.le l) l y := by
        funext y
        apply integral_congr_ae
        filter_upwards [O.heatSource_ae hs.le l] with z hz
        change kernel n l y z * ((O.weight+auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) l p (O.auxiliary l)) z) = _
        rw [hz]
      rw [hE]
      have : IsProbabilityMeasure τ := h.2.2.1.1
      exact stressHeatApply_smooth hn h (hlU l hl).1 ((Lp.memLp (O.heatSource hs.le l)).integrable (by norm_num))
    have hSum := (round_gradient_laplacian_finsetSum Q.indices (fun i ↦ Q.c i • (Q.component i).density l)
      (fun i hi ↦ by
        change ContDiff ℝ ∞ (fun y ↦ Q.c i • (Q.component i).density l y)
        exact (hSmooth i hi).const_smul _)).2
    change _ = lapS (∑ i ∈ Q.indices,Q.c i • (Q.component i).density l) x
    rw [hSum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lapS_smul _ (hSmooth i hi)]
    rfl
  have hΦ (l : ℝ) (hl : l ∈ Icc a t) : HasDerivAt Φ
      (∑ i ∈ Q.indices,Q.c i*(D i l-2*deriv (HR i) l)) l := by
    have hh := (HasDerivAt.fun_sum (fun i hi ↦ (hL i hi l hl).const_mul (Q.c i))).sub
      (hP₀.integral_hasStrictDerivAt a l).hasDerivAt
    rw [hPP l hl,← hLapSum l hl] at hh
    convert hh using 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hAnti : AntitoneOn Φ (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun l hl ↦ (hΦ l hl).continuousAt.continuousWithinAt)
      (fun l hl ↦ (hΦ l (interior_subset hl)).differentiableAt.differentiableWithinAt)
    intro l hl
    have hl' := interior_subset hl
    rw [(hΦ l hl').deriv]
    apply Finset.sum_nonpos
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (Q.positive i hi).le (sub_nonpos.mpr ((hEv i hi l hl').2.2.2.2))
  have hΦat := hAnti (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat
  change F t-(∫ l in a..t,P₀ l) ≤ F a-(∫ l in a..a,P₀ l) at hΦat
  rw [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_congr
    (fun l hl ↦ hPP l (uIcc_of_le hat ▸ hl))] at hΦat
  have hLower : -Q.density t x ≤ F t := by
    rw [CommonPhysicalSources.density,ite_eq_left (hlU t (right_mem_Icc.mpr hat)),← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (Q.positive i hi).le
    change -H i t ≤ H i t-2*HR i t
    have hl : HR i t ≤ H i t := (hEv i hi t (right_mem_Icc.mpr hat)).2.2.2.1
    linarith only [hl]
  have hUpper : F a ≤ Q.density a x := by
    rw [CommonPhysicalSources.density,ite_eq_left (hlU a (left_mem_Icc.mpr hat))]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (Q.positive i hi).le
    change H i a-2*HR i a ≤ H i a
    have hl : 0 ≤ HR i a := (hEv i hi a (left_mem_Icc.mpr hat)).2.2.1
    linarith only [hl]
  have hHt := ((Q.temporal hs hx ht htU).2.2 hC).2 t ⟨ht,le_rfl⟩
  rw [← Q.density_eq_stressHeat hs.le ⟨ht,htU'⟩,div_self ht.ne',Real.one_rpow,mul_one] at hHt
  change -(∫ l in a..t,P l) ≤ _
  linarith only [hΦat,hLower,hUpper,hHt]

end YauGap.Geometry
