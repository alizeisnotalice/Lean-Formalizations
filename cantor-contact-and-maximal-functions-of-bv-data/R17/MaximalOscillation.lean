module

public import R17.SectionEnergy
public import R17.PotentialKernel
public import R17.HatLipschitz
public import R17.PrefixMarkBudget
public import R17.ActualForwardWeights

/-! ## R17.DirectionalBallEnergy -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

def bandReverseSet (G:X (n+1)→ℝ) (a w:X (n+1)) (R η:ℝ):Set (X (n+1)) :=
  {x∈closedBall a R | gradient G x≠0 ∧
    @inner ℝ _ _ (gradient G x) w ≤ -η*‖gradient G x‖}

lemma actual_gradient_measurable (G:X (n+1)→ℝ):
    Measurable (gradient G) :=
  (InnerProductSpace.toDual ℝ (X (n+1))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ G)

lemma bandReverseSet_measurable (G:X (n+1)→ℝ) (a w:X (n+1)) (R η:ℝ):
    MeasurableSet (bandReverseSet G a w R η) := by
  have hG:=actual_gradient_measurable G
  have h1:MeasurableSet {x:X (n+1)|gradient G x≠0}:=
    (hG (measurableSet_singleton (0:X (n+1)))).compl
  have h2:MeasurableSet {x:X (n+1)|
      @inner ℝ _ _ (gradient G x) w ≤ -η*‖gradient G x‖} :=
    measurableSet_le ((continuous_id.inner continuous_const).measurable.comp hG)
      (measurable_const.mul hG.norm)
  exact measurableSet_closedBall.inter (h1.inter h2)

/-- Lift the actual one-dimensional reverse-gradient theorem to the
full Euclidean ball for one fixed unit direction. For the supplied
pointwise drop budget D, the constant is independent of the input,
direction, and finite band. All slicing and finite interval sums refer
to literal Lebesgue measures. -/
theorem actual_band_reverse_direction_energy
    {α rmin η R:ℝ} (hα:0<α) (hrmin:0< rmin) (hη:0<η) (hR:0≤ R):
    ∃ C:ℝ,0≤ C ∧ ∀ (g:X (n+1)→ℝ) {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Ici rmin)
      (a:X (n+1)) (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1))
      (D:ℝ) (_:0≤ D)
      (_:∀ x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→x+t • e i∈closedBall a R→
        signedBand J α g x-signedBand J α g (x+t • e i)≤ D),
      (∫ x in bandReverseSet (signedBand J α g) a (e i) R η,
        ‖gradient (signedBand J α g) x‖ ∂volume)≤ C*D := by
  let δ:=min 1 (2*rmin*α*η)
  have hδ:0<δ:=lt_min one_pos (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2:δ≤2*rmin*α*η:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt ((2*R+2)/δ)
  have hN':2*R+2<(N:ℝ)*δ:=(div_lt_iff₀ hδ).mp hN
  let a0:= -R-1
  let C:ℝ:=(volume (closedBall (0:Fin n→ℝ) R)).toReal*((N:ℝ)/η)
  have hC:0≤ C:=mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le)
  refine ⟨C,hC,?_⟩
  intro g K hg J hJ hJn hJsub a e i D hD hdrop
  let G:=signedBand J α g
  let w:=e i
  let S:=bandReverseSet G a w R η
  let H:X (n+1)→ℝ:=S.indicator (fun x=>‖gradient G x‖)
  have hG:=signedBand_lipschitz hg hJ hJn hα.le
  have hw:‖w‖=1:=e.orthonormal.norm_eq_one i
  have hS:MeasurableSet S:=bandReverseSet_measurable G a w R η
  have hHm:Measurable H:=(actual_gradient_measurable G).norm.indicator hS
  have hHn:∀x,0≤ H x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hHs:Function.support H⊆closedBall a R:=by
    intro x hx
    have hs:x∈S:=by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hs.1
  have hGnorm (x:X (n+1)): ‖gradient G x‖≤ K:=by
    rw [gradient_norm_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hG
  have hHnorm (x:X (n+1)):‖H x‖≤ K:=by
    change ‖S.indicator (fun x=>‖gradient G x‖) x‖≤_
    by_cases hs:x∈S
    · rw [indicator_of_mem hs,Real.norm_of_nonneg (norm_nonneg _)]
      exact hGnorm x
    · rw [indicator_of_notMem hs,norm_zero]
      exact K.coe_nonneg
  have hHc:HasCompactSupport H:=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hHs
  have hHI:Integrable H volume:=integrable_of_compact_support_bounded hHm.aestronglyMeasurable
    hHc K.coe_nonneg hHnorm
  have hline : ∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • w) ∂volume)≤(N:ℝ)*(D/η) := by
    intro z hz
    let c:=a+lineChart e i (0,z)
    let Y:ℝ→X (n+1):=fun t=>c+t • w
    let F:ℝ→ℝ:=fun t=>H (Y t)
    let E0:=Y ⁻¹' S
    have hYm:Measurable Y:=by dsimp [Y];fun_prop
    have hE0:MeasurableSet E0:=hS.preimage hYm
    have hFms:Measurable F:=hHm.comp hYm
    have hFs:Function.support F⊆Set.Ioc a0 (a0+(N:ℝ)*δ):=by
      intro t ht
      have hphys:=hHs ht
      have hphys' : affineLineChart e i a (t,z)∈closedBall a R:=by
        suffices heq : affineLineChart e i a (t,z)=Y t by rwa [heq]
        unfold affineLineChart Y c w
        rw [lineChart_affine e i t z]
        abel
      have hh := (abs_le.mp (affineLineChart_ball_coords e i a hphys').1)
      exact ⟨by dsimp [a0];linarith [hh.1],by dsimp [a0];linarith [hh.2]⟩
    have hFInt:Integrable F volume:=by
      have hI : Integrable ((Set.Ioc a0 (a0+(N:ℝ)*δ)).indicator (fun _=>(K:ℝ))) volume:=by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const measure_Ioc_lt_top.ne
      apply hI.mono' hFms.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      by_cases hx:t∈Set.Ioc a0 (a0+(N:ℝ)*δ)
      · rw [indicator_of_mem hx]
        exact hHnorm (Y t)
      · rw [indicator_of_notMem hx]
        have hm:F t=0:=not_not.mp (fun hn=>hx (hFs hn))
        simp [hm]
    have hbound (k:ℕ) (hk:k< N):
        (∫ t in Set.Ioc (a0+(k:ℝ)*δ) (a0+((k+1:ℕ):ℝ)*δ),F t ∂volume)≤ D/η := by
      let l:=a0+(k:ℝ)*δ
      let r:=a0+((k+1:ℕ):ℝ)*δ
      let E:=Set.Ioc l r ∩ E0
      have hE:MeasurableSet E:=measurableSet_Ioc.inter hE0
      have hEsub:E⊆Set.Ioc l r:=inter_subset_left
      have hlr:r-l=δ:=by dsimp [r,l];push_cast;ring
      have hlr' : l≤ r:=by linarith
      have hEgrad:∀t∈E,DifferentiableAt ℝ G (Y t):=by
        intro t ht
        exact not_not.mp (fun hn=>ht.2.2.1 (gradient_eq_zero_of_not_differentiableAt hn))
      have hEneg:∀t∈E,gradient G (Y t)≠0 ∧
        @inner ℝ _ _ (gradient G (Y t)) w≤ -η*‖gradient G (Y t)‖:=fun t ht=>ht.2.2
      have hEpre:∀t∈E,t∈E0:=fun t ht=>ht.2
      have hDline:∀t∈E,∀s∈E,t≤ s→G (Y t)-G (Y s)≤ D:=by
        intro t ht s hs hts
        have hst:0≤ s-t:=sub_nonneg.mpr hts
        have hst1:s-t≤1:=by linarith [ht.1.1,hs.1.2]
        have hy:Y t+(s-t) • w=Y s:=by unfold Y;rw [sub_smul];abel
        have hy' : Y t+(s-t) • e i=Y s:=hy
        have hd := hdrop (Y t) ht.2.1 (s-t) hst hst1 (by rw [hy'];exact hs.2.1)
        change G (Y t)-G (Y t+(s-t) • w)≤ D at hd
        rw [hy] at hd
        exact hd
      have HB := actual_band_reverse_line hg hJ hJn hα hrmin hJsub hη hlr'
        (by rw [hlr];exact hδ2) hD c w hw hE hEsub hEgrad hEneg hDline
      have HBD : (∫ t in E,‖gradient G (Y t)‖ ∂volume)≤ D/η :=
        (le_div_iff₀ hη).mpr (by rw [mul_comm];exact HB)
      have heq : F=E0.indicator (fun t=>‖gradient G (Y t)‖) := by
        funext t
        change S.indicator _ (Y t)=_
        by_cases hx:Y t∈S
        · rw [indicator_of_mem hx,indicator_of_mem (show t∈E0 from hx)]
        · rw [indicator_of_notMem hx,indicator_of_notMem (show t∉E0 from hx)]
      change (∫ t in Set.Ioc l r,F t ∂volume)≤ D/η
      rw [heq,setIntegral_indicator hE0]
      exact HBD
    change (∫t,F t ∂volume)≤_
    exact finite_interval_energy hFInt a0 δ hδ.le N hFs hbound
  have HMain:=oriented_section_energy e i a hHI hHm hHn hR
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hη.le)) hHs hline
  unfold H at HMain
  rw [integral_indicator hS] at HMain
  change (∫ x in S,‖gradient G x‖ ∂volume)≤ C*D
  refine HMain.trans_eq ?_
  unfold C
  ring

end
end R17

end

/-! ## R17.UniformDirectionEnergy -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2700000
variable {n:ℕ}
/-- Uniform transverse reverse-gradient bound when α stays above
a fixed positive lower aperture. Short intervals are chosen using amin. -/
theorem actual_band_reverse_direction_energy_uniform_aperture
    {amin rmin η R:ℝ} (hamin:0< amin) (hrmin:0< rmin) (hη:0<η) (hR:0≤ R):
    ∃ C:ℝ,0≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (g:X (n+1)→ℝ) {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Ici rmin)
      (a:X (n+1)) (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1))
      (D:ℝ) (_:0≤ D)
      (_:∀ x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→x+t • e i∈closedBall a R→
        signedBand J α g x-signedBand J α g (x+t • e i)≤ D),
      (∫ x in bandReverseSet (signedBand J α g) a (e i) R η,
        ‖gradient (signedBand J α g) x‖ ∂volume)≤ C*D := by
  let δ:=min 1 (2*rmin*amin*η)
  have hδ:0<δ:=lt_min one_pos (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2min:δ≤2*rmin*amin*η:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt ((2*R+2)/δ)
  have hN':2*R+2<(N:ℝ)*δ:=(div_lt_iff₀ hδ).mp hN
  let a0:= -R-1
  let C:ℝ:=(volume (closedBall (0:Fin n→ℝ) R)).toReal*((N:ℝ)/η)
  have hC:0≤ C:=mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le)
  refine ⟨C,hC,?_⟩
  intro α hαmin g K hg J hJ hJn hJsub a e i D hD hdrop
  have hα:0<α:=hamin.trans_le hαmin
  have hδ2:δ≤2*rmin*α*η:=hδ2min.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαmin (by positivity)) hη.le)
  let G:=signedBand J α g
  let w:=e i
  let S:=bandReverseSet G a w R η
  let H:X (n+1)→ℝ:=S.indicator (fun x=>‖gradient G x‖)
  have hG:=signedBand_lipschitz hg hJ hJn hα.le
  have hw:‖w‖=1:=e.orthonormal.norm_eq_one i
  have hS:MeasurableSet S:=bandReverseSet_measurable G a w R η
  have hHm:Measurable H:=(actual_gradient_measurable G).norm.indicator hS
  have hHn:∀x,0≤ H x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hHs:Function.support H⊆closedBall a R:=by
    intro x hx
    have hs:x∈S:=by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hs.1
  have hGnorm (x:X (n+1)): ‖gradient G x‖≤ K:=by
    rw [gradient_norm_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hG
  have hHnorm (x:X (n+1)):‖H x‖≤ K:=by
    change ‖S.indicator (fun x=>‖gradient G x‖) x‖≤_
    by_cases hs:x∈S
    · rw [indicator_of_mem hs,Real.norm_of_nonneg (norm_nonneg _)]
      exact hGnorm x
    · rw [indicator_of_notMem hs,norm_zero]
      exact K.coe_nonneg
  have hHc:HasCompactSupport H:=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hHs
  have hHI:Integrable H volume:=integrable_of_compact_support_bounded hHm.aestronglyMeasurable
    hHc K.coe_nonneg hHnorm
  have hline : ∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • w) ∂volume)≤(N:ℝ)*(D/η) := by
    intro z hz
    let c:=a+lineChart e i (0,z)
    let Y:ℝ→X (n+1):=fun t=>c+t • w
    let F:ℝ→ℝ:=fun t=>H (Y t)
    let E0:=Y ⁻¹' S
    have hYm:Measurable Y:=by dsimp [Y];fun_prop
    have hE0:MeasurableSet E0:=hS.preimage hYm
    have hFms:Measurable F:=hHm.comp hYm
    have hFs:Function.support F⊆Set.Ioc a0 (a0+(N:ℝ)*δ):=by
      intro t ht
      have hphys:=hHs ht
      have hphys' : affineLineChart e i a (t,z)∈closedBall a R:=by
        suffices heq : affineLineChart e i a (t,z)=Y t by rwa [heq]
        unfold affineLineChart Y c w
        rw [lineChart_affine e i t z]
        abel
      have hh := (abs_le.mp (affineLineChart_ball_coords e i a hphys').1)
      exact ⟨by dsimp [a0];linarith [hh.1],by dsimp [a0];linarith [hh.2]⟩
    have hFInt:Integrable F volume:=by
      have hI : Integrable ((Set.Ioc a0 (a0+(N:ℝ)*δ)).indicator (fun _=>(K:ℝ))) volume:=by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const measure_Ioc_lt_top.ne
      apply hI.mono' hFms.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      by_cases hx:t∈Set.Ioc a0 (a0+(N:ℝ)*δ)
      · rw [indicator_of_mem hx]
        exact hHnorm (Y t)
      · rw [indicator_of_notMem hx]
        have hm:F t=0:=not_not.mp (fun hn=>hx (hFs hn))
        simp [hm]
    have hbound (k:ℕ) (hk:k< N):
        (∫ t in Set.Ioc (a0+(k:ℝ)*δ) (a0+((k+1:ℕ):ℝ)*δ),F t ∂volume)≤ D/η := by
      let l:=a0+(k:ℝ)*δ
      let r:=a0+((k+1:ℕ):ℝ)*δ
      let E:=Set.Ioc l r ∩ E0
      have hE:MeasurableSet E:=measurableSet_Ioc.inter hE0
      have hEsub:E⊆Set.Ioc l r:=inter_subset_left
      have hlr:r-l=δ:=by dsimp [r,l];push_cast;ring
      have hlr' : l≤ r:=by linarith
      have hEgrad:∀t∈E,DifferentiableAt ℝ G (Y t):=by
        intro t ht
        exact not_not.mp (fun hn=>ht.2.2.1 (gradient_eq_zero_of_not_differentiableAt hn))
      have hEneg:∀t∈E,gradient G (Y t)≠0 ∧
        @inner ℝ _ _ (gradient G (Y t)) w≤ -η*‖gradient G (Y t)‖:=fun t ht=>ht.2.2
      have hEpre:∀t∈E,t∈E0:=fun t ht=>ht.2
      have hDline:∀t∈E,∀s∈E,t≤ s→G (Y t)-G (Y s)≤ D:=by
        intro t ht s hs hts
        have hst:0≤ s-t:=sub_nonneg.mpr hts
        have hst1:s-t≤1:=by linarith [ht.1.1,hs.1.2]
        have hy:Y t+(s-t) • w=Y s:=by unfold Y;rw [sub_smul];abel
        have hy' : Y t+(s-t) • e i=Y s:=hy
        have hd := hdrop (Y t) ht.2.1 (s-t) hst hst1 (by rw [hy'];exact hs.2.1)
        change G (Y t)-G (Y t+(s-t) • w)≤ D at hd
        rw [hy] at hd
        exact hd
      have HB := actual_band_reverse_line hg hJ hJn hα hrmin hJsub hη hlr'
        (by rw [hlr];exact hδ2) hD c w hw hE hEsub hEgrad hEneg hDline
      have HBD : (∫ t in E,‖gradient G (Y t)‖ ∂volume)≤ D/η :=
        (le_div_iff₀ hη).mpr (by rw [mul_comm];exact HB)
      have heq : F=E0.indicator (fun t=>‖gradient G (Y t)‖) := by
        funext t
        change S.indicator _ (Y t)=_
        by_cases hx:Y t∈S
        · rw [indicator_of_mem hx,indicator_of_mem (show t∈E0 from hx)]
        · rw [indicator_of_notMem hx,indicator_of_notMem (show t∉E0 from hx)]
      change (∫ t in Set.Ioc l r,F t ∂volume)≤ D/η
      rw [heq,setIntegral_indicator hE0]
      exact HBD
    change (∫t,F t ∂volume)≤_
    exact finite_interval_energy hFInt a0 δ hδ.le N hFs hbound
  have HMain:=oriented_section_energy e i a hHI hHm hHn hR
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hη.le)) hHs hline
  unfold H at HMain
  rw [integral_indicator hS] at HMain
  change (∫ x in S,‖gradient G x‖ ∂volume)≤ C*D
  refine HMain.trans_eq ?_
  unfold C
  ring

end
end R17

end

/-! ## R17.ConeDetection -/

@[expose] public section

namespace R17
open Real Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {d:ℕ} (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)

def apertureConeEps (d:ℕ):ℝ:=1/(32*(d:ℝ))
def apertureConeGamma (d:ℕ):ℝ:=apertureConeEps d/(8*(d:ℝ))

def tiltedDirection (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0 i:Fin d) (b:Bool):X d:=
  let v:=e i0+(if b then apertureConeEps d else -apertureConeEps d) • e i
  ‖v‖⁻¹ • v

theorem theta_normalization {n u:X d} (hn:‖n‖=1) (hu:‖u‖=1)
    {a:ℝ} (ha:|a|<1) :
    let v:=n+a • u
    let w:=‖v‖⁻¹ • v
    ‖w‖=1 ∧ ‖w-n‖≤2*|a| ∧ ‖v‖≤1+|a| ∧ 0<‖v‖ := by
  let v:=n+a • u
  let w:=‖v‖⁻¹ • v
  have hnu:‖a • u‖=|a|:=by rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
  have h1:‖v‖≤1+|a|:=by
    exact (norm_add_le _ _).trans_eq (by rw [hn,hnu])
  have h2:1-|a|≤‖v‖:=by
    have H:=norm_sub_le v (a • u)
    have he:v-a • u=n:=by dsimp [v];abel
    rw [he,hn,hnu] at H
    linarith
  have hp : 0<‖v‖:=lt_of_lt_of_le (by linarith) h2
  have hw:‖w‖=1:=by simp [w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hwv:‖w-v‖=|1-‖v‖|:=by
    rw [show w-v=(‖v‖⁻¹-1) • v by dsimp [w];rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    have hh : |‖v‖⁻¹ - 1| * ‖v‖ = |(‖v‖⁻¹ - 1)*‖v‖|:=by
      rw [abs_mul,abs_of_nonneg hp.le]
    rw [hh,show (‖v‖⁻¹-1)*‖v‖=1-‖v‖ by field_simp [hp.ne'] <;> ring]
  have hvn:‖v-n‖=|a|:=by dsimp [v];rw [add_sub_cancel_left,hnu]
  have hclose : ‖w-n‖≤2*|a| := by
    have h := norm_sub_le w v
    have H := norm_sub_le (w-v) (n-v)
    have he : w-v-(n-v)=w-n:=by abel
    rw [he,hwv,norm_sub_rev n v,hvn] at H
    exact H.trans (by linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ :
      |1-‖v‖|≤|a|)])
  exact ⟨hw,hclose,h1,hp⟩

/-- Explicit finite directional detector for the reverse cone. We use a
smaller positive cone threshold γ=1/(256d²), which is sufficient for the
endpoint proof (all constants may depend on d). The normalization is actual. -/
theorem cone_detect (hd:2≤ d) {p:X d} (hp:p≠0)
    (hback:@inner ℝ _ _ (e i0) p≤ apertureConeGamma d*‖p‖) :
    ∃ w : X d, (w=e i0 ∨ ∃i≠i0,∃b:Bool,w=tiltedDirection e i0 i b) ∧
      ‖w‖=1 ∧ ‖w-e i0‖≤2*apertureConeEps d ∧
      @inner ℝ _ _ w p≤ -apertureConeGamma d*‖p‖ := by
  let eps:=apertureConeEps d
  let gam:=apertureConeGamma d
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdp:0<(d:ℝ):=by linarith
  have heps:0< eps:=by unfold eps apertureConeEps; positivity
  have heps1:eps<1:=by
    apply (div_lt_iff₀ (by positivity :0<32*(d:ℝ))).mpr
    linarith
  have hgam:gam=eps/(8*(d:ℝ)):=rfl
  have hgampos :0< gam:=by rw [hgam];positivity
  have hnorm:0<‖p‖:=norm_pos_iff.mpr hp
  by_cases hh : @inner ℝ _ _ (e i0) p≤ -gam*‖p‖
  · refine ⟨e i0,Or.inl rfl,e.orthonormal.norm_eq_one _,?_ ,hh⟩
    simp only [sub_self,norm_zero]
    exact mul_nonneg (by norm_num) heps.le
  · have h0 : |@inner ℝ _ _ (e i0) p|≤ gam*‖p‖ :=
      abs_le.mpr ⟨by linarith,hback⟩
    have hsmall : gam*‖p‖ < ‖p‖/(2*(d:ℝ)) := by
      rw [hgam,div_mul_eq_mul_div]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_pos hnorm hdp,mul_lt_mul_of_pos_right heps1 (norm_pos_iff.mpr hp)]
    have hex : ∃i:Fin d, i≠i0 ∧ ‖p‖/(2*(d:ℝ))≤
        |@inner ℝ _ _ (e i) p| := by
      by_contra! h
      have hcoord (i:Fin d):|@inner ℝ _ _ (e i) p|≤‖p‖/(2*(d:ℝ)) := by
        by_cases hi:i=i0
        · subst i;exact h0.trans hsmall.le
        · exact (h i hi).le
      have hpr := e.sum_repr' p
      have htriangle : ‖p‖≤∑ i, |@inner ℝ _ _ (e i) p| := by
        have Heq : ‖p‖=‖∑ i,@inner ℝ _ _ (e i) p • e i‖ := congrArg norm hpr.symm
        nth_rw 1 [Heq]
        refine (norm_sum_le _ _).trans ?_
        apply sum_le_sum
        intro i hi
        rw [norm_smul,Real.norm_eq_abs,e.orthonormal.norm_eq_one,mul_one]
      have hsum := sum_le_sum (s:=(univ:Finset (Fin d))) (fun i _=>hcoord i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have hEq : (d:ℝ)*(‖p‖/(2*(d:ℝ)))=‖p‖/2 := by field_simp <;> ring
      rw [hEq] at hsum
      linarith
    obtain ⟨i,hi,hlarge⟩:=hex
    let b:Bool:=if @inner ℝ _ _ (e i) p≤0 then true else false
    let A:ℝ:=if b then eps else -eps
    have hA:|A|=eps:=by dsimp [A];split_ifs <;> simp [abs_of_pos heps,abs_neg]
    have hsgn : A*(@inner ℝ _ _ (e i) p) = -eps*|@inner ℝ _ _ (e i) p| := by
      by_cases h:(@inner ℝ _ _ (e i) p)≤0
      · simp only [A,b,if_pos h,if_pos rfl,ite_true,abs_of_nonpos h];ring
      · simp only [A,b,if_neg h,Bool.false_eq_true,ite_false,abs_of_pos (lt_of_not_ge h)]
    let v:=e i0+A • e i
    let w:=‖v‖⁻¹ • v
    have hnrm:=theta_normalization (e.orthonormal.norm_eq_one i0)
      (e.orthonormal.norm_eq_one i) (a:=A) (by rw [hA];exact heps1)
    change ‖w‖=1 ∧ ‖w-e i0‖≤2*|A| ∧ ‖v‖≤1+|A| ∧ 0<‖v‖ at hnrm
    have hV : (@inner ℝ _ _ v p)≤-gam*‖p‖*‖v‖ := by
      change (@inner ℝ _ _ (e i0 + A • e i) p)≤_
      rw [inner_add_left,real_inner_smul_left,hsgn]
      have hu:=mul_le_mul_of_nonneg_left hlarge heps.le
      have hbound0 : eps*(‖p‖/(2*(d:ℝ)))=4*gam*‖p‖ := by
        rw [hgam];ring
      rw [hbound0] at hu
      have hV2 : ‖v‖≤2:=by linarith [hnrm.2.2.1,hA]
      have hmul := mul_le_mul_of_nonneg_left hV2 (mul_nonneg hgampos.le (norm_nonneg p))
      linarith
    refine ⟨w,Or.inr ⟨i,hi,b,rfl⟩,hnrm.1,by simpa [hA] using hnrm.2.1,?_⟩
    change (@inner ℝ _ _ (‖v‖⁻¹ • v) p)≤_
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_iff₀ hnrm.2.2.2).mpr hV

end
end R17

end

/-! ## R17.SingleScaleReverse -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real Finset Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

def testConeDirection (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i0:Fin (n+1)) : ConeIndex (n+1)→X (n+1)
  | none=>e i0
  | some (i,b)=> if i=i0 then e i0 else tiltedDirection e i0 i b

theorem testConeDirection_properties (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i0:Fin (n+1)) (hd:2≤ n+1) (j:ConeIndex (n+1)) :
    ‖testConeDirection e i0 j‖=1 ∧
      ‖testConeDirection e i0 j-e i0‖≤1/(16*((n+1:ℕ):ℝ)) := by
  let d:=n+1
  let ε:=apertureConeEps d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have he:0<ε:=by dsimp [ε,apertureConeEps,d];positivity
  have he1:ε<1:=by
    dsimp [ε,apertureConeEps]
    apply (div_lt_iff₀ (by positivity)).mpr;linarith
  have hE:2*ε=1/(16*(d:ℝ)):=by
    dsimp [ε,apertureConeEps]
    have hdn : (d:ℝ)≠0:=by linarith
    field_simp [hdn] <;> ring
  rcases j with _|⟨i,b⟩
  · refine ⟨e.orthonormal.norm_eq_one i0,?_⟩
    simp [testConeDirection]
    positivity
  · by_cases hi:i=i0
    · refine ⟨?_,?_⟩
      · simpa [testConeDirection,hi] using e.orthonormal.norm_eq_one i0
      · simp [testConeDirection,hi];positivity
    · let a:ℝ:=if b then ε else -ε
      have hA:|a|=ε:=by dsimp [a];split_ifs <;> simp [abs_of_pos he,abs_neg]
      have H:=theta_normalization (e.orthonormal.norm_eq_one i0) (e.orthonormal.norm_eq_one i)
        (a:=a) (by rw [hA];exact he1)
      have ht : testConeDirection e i0 (some (i,b)) =
          ‖e i0+a • e i‖⁻¹ • (e i0+a • e i) := by simp [testConeDirection,hi,tiltedDirection,a,ε,d]
      rw [ht]
      exact ⟨H.1,by rw [←hE,←hA];exact H.2.1⟩

def reverseConeSet (G:X (n+1)→ℝ) (a v:X (n+1)) (R η:ℝ):Set (X (n+1)) :=
  {x∈closedBall a R | @inner ℝ _ _ v (gradient G x)≤η*‖gradient G x‖}

lemma reverseConeSet_measurable (G:X (n+1)→ℝ) (a v:X (n+1)) (R η:ℝ):
    MeasurableSet (reverseConeSet G a v R η) := by
  have hG:=actual_gradient_measurable G
  exact measurableSet_closedBall.inter
    (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hG)
      (measurable_const.mul hG.norm))

/-- Genuine full d-dimensional single-scale reverse-gradient lemma, in a
Euclidean ball (therefore for a unit cube contained in the selected ball),
for the actual aperture ball maximal band. Radius range [1,2].
The local geometric error assumptions are the original decomposition
at one scale; all pointwise-drop, covering directions, line ordering,
orientation/Fubini, and summation steps are proved. Constants uniform over
input, maximizers, radius band and decomposition. -/
theorem actual_singleScale_reverse (hd:2≤ n+1) {α R D:ℝ}
    (hα:0<α) (hR:0≤ R) (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (R+2*α+4),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) R (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let d:=n+1
  let η:=apertureConeGamma d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hη:0<η:=by dsimp [η,apertureConeGamma,apertureConeEps,d];positivity
  let ρ:=α/2
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hρα:ρ≤α:=by dsimp [ρ];linarith
  let ε:=min 1 (1/(32*(d:ℝ)*(α+ρ)))
  have he:0<ε:=lt_min one_pos (by positivity)
  have he1:ε≤1:=min_le_left _ _
  have hbud:ε*(α+ρ)≤1/(32*(d:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(32*(d:ℝ)*(α+ρ))))
      (add_nonneg hα.le hρ.le)
    refine H.trans_eq ?_
    have h1:0<32*(d:ℝ)*(α+ρ):=by positivity
    field_simp [show (d:ℝ)≠0 by linarith,show α+ρ≠0 by linarith] <;> ring
  obtain ⟨Cd,hCd,hDrop⟩:=actual_band_drop_uniform (d:=d) hd hα le_rfl hρ hρα he he1 hbud hD
  obtain ⟨Cl,hCl,hLine⟩:=actual_band_reverse_direction_energy (n:=n) hα one_pos hη hR
  let C:ℝ:=(Fintype.card (ConeIndex d):ℝ)*(Cl*Cd)
  have hC:0≤ C:=mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCl hCd)
  refine ⟨C,hC,?_⟩
  intro ι inst g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let G:=signedBand J α g
  let W:=testConeDirection e i0
  let M:ℝ:=∑ j,∑ i,errorCost (E j i)
  have hM:0≤ M:=by
    exact sum_nonneg fun j _=>sum_nonneg fun i _=>mul_nonneg
      (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hWdrop (j:ConeIndex d):∀x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→
      x+t • W j∈closedBall a R→G x-G (x+t • W j)≤ Cd*M := by
    intro x hx t ht ht1 _
    have hsub:closedBall x (2*α+4)⊆closedBall a (R+2*α+4):=by
      intro y hy
      have h1:dist y x≤2*α+4:=hy
      have h2:dist x a≤ R:=hx
      exact (dist_triangle y x a).trans (by linarith)
    exact hDrop g hg hgS J hJ hJn hJsub e i0 x (W j)
      (testConeDirection_properties e i0 hd j).1
      (testConeDirection_properties e i0 hd j).2 t ht ht1 σ β E hσn hσI
      (fun k y hy=>hdecomp k y (hsub hy))
  have hL (j:ConeIndex d):
      (∫ x in bandReverseSet G a (W j) R η,‖gradient G x‖ ∂volume)≤ Cl*(Cd*M) := by
    obtain ⟨b,hb⟩:=orthonormalBasis_first i0 (W j) (testConeDirection_properties e i0 hd j).1
    have hJsub':J⊆Set.Ici 1:=fun r hr=>(hJsub hr).1
    have H := hLine g hLip J hJ hJn hJsub' a b i0 (Cd*M) (mul_nonneg hCd hM)
      (by rw [hb];exact hWdrop j)
    rwa [hb] at H
  let S:=reverseConeSet G a (e i0) R η
  let T:ConeIndex d→Set (X (n+1)):=fun j=>bandReverseSet G a (W j) R η
  let f:X (n+1)→ℝ:=fun x=>‖gradient G x‖
  have hSm:MeasurableSet S:=reverseConeSet_measurable G a (e i0) R η
  have hTm:∀j,MeasurableSet (T j):=fun j=>bandReverseSet_measurable G a (W j) R η
  have hfm:Measurable f:=(actual_gradient_measurable G).norm
  have hfn:∀x,0≤ f x:=fun _=>norm_nonneg _
  have hfb:∀x,f x≤ K:=fun x=>by
    dsimp [f]
    rw [gradient_norm_eq];exact norm_fderiv_le_of_lipschitz ℝ (signedBand_lipschitz hLip hJ hJn hα.le)
  have hSI:Integrable (S.indicator f) volume:=by
    have hSsub:Function.support (S.indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈S:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator hSm).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hSsub) K.coe_nonneg
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hTI (j:ConeIndex d):Integrable ((T j).indicator f) volume:=by
    have hTsub:Function.support ((T j).indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈T j:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator (hTm j)).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hTsub) K.coe_nonneg
    intro x
    by_cases hx:x∈T j
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hmon (x:X (n+1)):S.indicator f x≤∑ j,(T j).indicator f x:=by
    have hnon:∀j:ConeIndex d,0≤(T j).indicator f x:=fun j=>
      indicator_nonneg (fun y _=>hfn y) x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      by_cases hp:gradient G x=0
      · rw [show f x=0 by simp [f,hp]]
        exact sum_nonneg (fun j _=>hnon j)
      · obtain ⟨w,hW,_,_,hθ⟩:=cone_detect e i0 hd hp hx.2
        have hex:∃j:ConeIndex d,W j=w:=by
          rcases hW with hbase|⟨i,hi,b,hb⟩
          · exact ⟨none,hbase.symm⟩
          · exact ⟨some (i,b),by simp [W,testConeDirection,hi,hb]⟩
        obtain ⟨j,hj⟩:=hex
        have hxT:x∈T j:=⟨hx.1,hp,by rw [hj,real_inner_comm];exact hθ⟩
        have H:=single_le_sum (fun k _=>hnon k) (mem_univ j)
        rwa [indicator_of_mem hxT] at H
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun j _=>hnon j)
  have hSumTI : Integrable (fun x=>∑ j,(T j).indicator f x) volume:=
    integrable_finsetSum _ (fun j _=>hTI j)
  have H:=integral_mono hSI hSumTI hmon
  rw [integral_indicator hSm,integral_finsetSum _ (fun j _=>hTI j)] at H
  simp_rw [integral_indicator (hTm _)] at H
  have H' := H.trans (sum_le_sum (fun j _=>hL j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at H'
  have hEq : (Fintype.card (ConeIndex d):ℝ)*(Cl*(Cd*M))=C*M:=by unfold C;ring
  exact H'.trans_eq hEq

end
end R17

end

/-! ## R17.UniformSingleScale -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real Finset Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4300000
variable {n:ℕ}
/-- The full normalized-scale Euclidean single-scale reverse lemma,
uniform in all apertures in the fixed compact positive interval [amin,A].
This is the actual source uniformity required in the endpoint theorem. -/
theorem actual_singleScale_reverse_uniform_aperture (hd:2≤ n+1) {amin A R D:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hR:0≤ R) (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (α:ℝ) (_:amin≤α) (_:α≤ A) (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (R+2*A+4),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) R (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let d:=n+1
  let η:=apertureConeGamma d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hη:0<η:=by dsimp [η,apertureConeGamma,apertureConeEps,d];positivity
  let ρ:=amin/2
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hρamin:ρ≤ amin:=by dsimp [ρ];linarith
  have hApos : 0< A:=hamin.trans_le hA
  let ε:=min 1 (1/(32*(d:ℝ)*(A+ρ)))
  have he:0<ε:=lt_min one_pos (by positivity)
  have he1:ε≤1:=min_le_left _ _
  have hbud:ε*(A+ρ)≤1/(32*(d:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(32*(d:ℝ)*(A+ρ))))
      (add_nonneg (hamin.le.trans hA) hρ.le)
    refine H.trans_eq ?_
    have h1:0<32*(d:ℝ)*(A+ρ):=by positivity
    field_simp [show (d:ℝ)≠0 by linarith,show A+ρ≠0 by linarith] <;> ring
  obtain ⟨Cd,hCd,hDrop⟩:=actual_band_drop_uniform_aperture (d:=d) hd hamin hA hρ hρamin he he1 hbud hD
  obtain ⟨Cl,hCl,hLine⟩:=actual_band_reverse_direction_energy_uniform_aperture (n:=n) hamin one_pos hη hR
  let C:ℝ:=(Fintype.card (ConeIndex d):ℝ)*(Cl*Cd)
  have hC:0≤ C:=mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCl hCd)
  refine ⟨C,hC,?_⟩
  intro ι inst α hαmin hαA g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  have hα:0<α:=hamin.trans_le hαmin
  let G:=signedBand J α g
  let W:=testConeDirection e i0
  let M:ℝ:=∑ j,∑ i,errorCost (E j i)
  have hM:0≤ M:=by
    exact sum_nonneg fun j _=>sum_nonneg fun i _=>mul_nonneg
      (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hWdrop (j:ConeIndex d):∀x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→
      x+t • W j∈closedBall a R→G x-G (x+t • W j)≤ Cd*M := by
    intro x hx t ht ht1 _
    have hsub:closedBall x (2*A+4)⊆closedBall a (R+2*A+4):=by
      intro y hy
      have h1:dist y x≤2*A+4:=hy
      have h2:dist x a≤ R:=hx
      exact (dist_triangle y x a).trans (by linarith)
    exact hDrop α hαmin hαA g hg hgS J hJ hJn hJsub e i0 x (W j)
      (testConeDirection_properties e i0 hd j).1
      (testConeDirection_properties e i0 hd j).2 t ht ht1 σ β E hσn hσI
      (fun k y hy=>hdecomp k y (hsub hy))
  have hL (j:ConeIndex d):
      (∫ x in bandReverseSet G a (W j) R η,‖gradient G x‖ ∂volume)≤ Cl*(Cd*M) := by
    obtain ⟨b,hb⟩:=orthonormalBasis_first i0 (W j) (testConeDirection_properties e i0 hd j).1
    have hJsub':J⊆Set.Ici 1:=fun r hr=>(hJsub hr).1
    have H := hLine α hαmin g hLip J hJ hJn hJsub' a b i0 (Cd*M) (mul_nonneg hCd hM)
      (by rw [hb];exact hWdrop j)
    rwa [hb] at H
  let S:=reverseConeSet G a (e i0) R η
  let T:ConeIndex d→Set (X (n+1)):=fun j=>bandReverseSet G a (W j) R η
  let f:X (n+1)→ℝ:=fun x=>‖gradient G x‖
  have hSm:MeasurableSet S:=reverseConeSet_measurable G a (e i0) R η
  have hTm:∀j,MeasurableSet (T j):=fun j=>bandReverseSet_measurable G a (W j) R η
  have hfm:Measurable f:=(actual_gradient_measurable G).norm
  have hfn:∀x,0≤ f x:=fun _=>norm_nonneg _
  have hfb:∀x,f x≤ K:=fun x=>by
    dsimp [f]
    rw [gradient_norm_eq];exact norm_fderiv_le_of_lipschitz ℝ (signedBand_lipschitz hLip hJ hJn hα.le)
  have hSI:Integrable (S.indicator f) volume:=by
    have hSsub:Function.support (S.indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈S:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator hSm).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hSsub) K.coe_nonneg
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hTI (j:ConeIndex d):Integrable ((T j).indicator f) volume:=by
    have hTsub:Function.support ((T j).indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈T j:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator (hTm j)).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hTsub) K.coe_nonneg
    intro x
    by_cases hx:x∈T j
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hmon (x:X (n+1)):S.indicator f x≤∑ j,(T j).indicator f x:=by
    have hnon:∀j:ConeIndex d,0≤(T j).indicator f x:=fun j=>
      indicator_nonneg (fun y _=>hfn y) x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      by_cases hp:gradient G x=0
      · rw [show f x=0 by simp [f,hp]]
        exact sum_nonneg (fun j _=>hnon j)
      · obtain ⟨w,hW,_,_,hθ⟩:=cone_detect e i0 hd hp hx.2
        have hex:∃j:ConeIndex d,W j=w:=by
          rcases hW with hbase|⟨i,hi,b,hb⟩
          · exact ⟨none,hbase.symm⟩
          · exact ⟨some (i,b),by simp [W,testConeDirection,hi,hb]⟩
        obtain ⟨j,hj⟩:=hex
        have hxT:x∈T j:=⟨hx.1,hp,by rw [hj,real_inner_comm];exact hθ⟩
        have H:=single_le_sum (fun k _=>hnon k) (mem_univ j)
        rwa [indicator_of_mem hxT] at H
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun j _=>hnon j)
  have hSumTI : Integrable (fun x=>∑ j,(T j).indicator f x) volume:=
    integrable_finsetSum _ (fun j _=>hTI j)
  have H:=integral_mono hSI hSumTI hmon
  rw [integral_indicator hSm,integral_finsetSum _ (fun j _=>hTI j)] at H
  simp_rw [integral_indicator (hTm _)] at H
  have H' := H.trans (sum_le_sum (fun j _=>hL j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at H'
  have hEq : (Fintype.card (ConeIndex d):ℝ)*(Cl*(Cd*M))=C*M:=by unfold C;ring
  exact H'.trans_eq hEq

end
end R17

end

/-! ## R17.ReverseScaling -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Pointwise Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {n:ℕ}

lemma gradient_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:s≠0) (x:X (n+1)):
    gradient (dilateInput s G) x=s • gradient G (s • x) := by
  unfold gradient
  rw [fderiv_dilate hs,map_smul]

lemma dilateInput_compact {G:X (n+1)→ℝ} (hS:HasCompactSupport G)
    {s:ℝ} (hs:s≠0):HasCompactSupport (dilateInput s G) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hS.image (continuous_id.const_smul s⁻¹ : Continuous (fun y:X (n+1)=>s⁻¹ • y)))
  intro x hx
  have hG:G (s • x)≠0:=hx
  exact ⟨s • x,subset_tsupport G hG,by simp [smul_smul,hs]⟩

lemma dilateInput_lipschitz {G:X (n+1)→ℝ} {K:ℝ≥0}
    (hG:LipschitzWith K G) {s:ℝ} (hs:0< s):
    LipschitzWith (K*⟨s,hs.le⟩) (dilateInput s G) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h:=hG.dist_le_mul (s • x) (s • y)
  change dist (G (s • x)) (G (s • y))≤_
  rw [show dist (s • x) (s • y)=s*dist x y by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg hs.le,←dist_eq_norm]] at h
  change dist (G (s • x)) (G (s • y))≤((K:ℝ)*s)*dist x y
  simpa only [mul_assoc] using h

lemma dilateInput_contDiff {G:X (n+1)→ℝ} {k:WithTop ℕ∞}
    (hG:ContDiff ℝ k G) (s:ℝ) : ContDiff ℝ k (dilateInput s G) :=
  hG.comp (contDiff_const_smul s)

/-- Actual reverse cone and physical ball scale exactly under positive
Euclidean dilation. No ambiguity involving centered vs non-centered
maximal or absolute value is introduced. -/
theorem reverseConeSet_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:0< s)
    (a v:X (n+1)) (R η:ℝ) :
    reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η =
      (fun x:X (n+1)=>s • x) ⁻¹' reverseConeSet G a v (s*R) η := by
  ext x
  change (x∈closedBall (s⁻¹ • a) R ∧
      @inner ℝ _ _ v (gradient (dilateInput s G) x)≤η*‖gradient (dilateInput s G) x‖) ↔
    (s • x∈closedBall a (s*R) ∧
      @inner ℝ _ _ v (gradient G (s • x))≤η*‖gradient G (s • x)‖)
  rw [gradient_dilate hs.ne',real_inner_smul_right,norm_smul,Real.norm_of_nonneg hs.le]
  have he : s • (x-s⁻¹ • a)=s • x-a:=by simp [smul_sub,smul_smul,hs.ne']
  have hball : x∈closedBall (s⁻¹ • a) R↔s • x∈closedBall a (s*R) := by
    rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,←he,
      norm_smul,Real.norm_of_nonneg hs.le,mul_le_mul_iff_of_pos_left hs]
  rw [hball,show η*(s*‖gradient G (s • x)‖)=s*(η*‖gradient G (s • x)‖) by ring,
    mul_le_mul_iff_of_pos_left hs]

/-- Physical scaling identity of the full reverse-gradient integral,
using the actual Euclidean Haar Jacobian. -/
theorem reverseGradient_integral_dilate {G:X (n+1)→ℝ} {s:ℝ} (hs:0< s)
    (a v:X (n+1)) (R η:ℝ):
    (∫x in reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η,
       ‖gradient (dilateInput s G) x‖ ∂volume)=
       (s*(s^(n+1))⁻¹)*(∫x in reverseConeSet G a v (s*R) η,
       ‖gradient G x‖ ∂volume) := by
  let S:=reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η
  let S':=reverseConeSet G a v (s*R) η
  have hS : s • S=S':=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change x∈reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η at hx
      rw [reverseConeSet_dilate hs] at hx
      exact hx
    · intro hy
      have hx:s⁻¹ • y∈S:=by
        change s⁻¹ • y∈reverseConeSet (dilateInput s G) (s⁻¹ • a) v R η
        rw [reverseConeSet_dilate hs]
        change s • (s⁻¹ • y)∈S'
        simpa [smul_smul,hs.ne'] using hy
      exact ⟨s⁻¹ • y,hx,by simp [smul_smul,hs.ne']⟩
  change (∫x in S,‖gradient (dilateInput s G) x‖ ∂volume)=_
  simp_rw [gradient_dilate hs.ne',norm_smul,Real.norm_of_nonneg hs.le]
  rw [integral_const_mul]
  have hJac:=Measure.setIntegral_comp_smul_of_pos (volume:Measure (X (n+1)))
    (fun y=>‖gradient G y‖) S hs
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at hJac
  rw [hJac,hS]
  ring

end
end R17

end

/-! ## R17.DensityErrorScaling -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ} [Nonempty (Fin d)]

def dilateDensity (s:ℝ) (β:X d→ℝ) (x:X d):ℝ:=s*β (s • x)

lemma dilateDensity_integrable {β:X d→ℝ} (hβ:Integrable β volume)
    {s:ℝ} (hs:s≠0):Integrable (dilateDensity s β) volume :=
  (hβ.comp_smul hs).const_mul s

/-- Actual normalized density error at scale one, from physical scale s,
with the same dimensionless error scale h and exact Haar factor. -/
def normalizeDensityError {β:X d→ℝ} {s D:ℝ} (hs:0< s)
    (E:DensityError β (s*D)) : DensityError (dilateDensity s β) D := by
  refine ⟨dilateDensity_integrable E.integrable hs.ne',E.scale,E.scale_pos,E.scale_le,
    s⁻¹ • E.anchor,?_,?_⟩
  · intro x hx
    have hβ:β (s • x)≠0:=by
      intro hz
      exact hx (by simp [dilateDensity,hz])
    have H:=E.support_diameter (s • x) hβ
    rw [dist_eq_norm] at H
    have he : s • (x-s⁻¹ • E.anchor)=s • x-E.anchor:=by
      simp [smul_sub,smul_smul,hs.ne']
    rw [←he,norm_smul,Real.norm_of_nonneg hs.le] at H
    rw [dist_eq_norm]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc] using H) hs
  · intro hsmall
    unfold dilateDensity
    rw [integral_dilateDensity β hs,E.zero_mass hsmall,mul_zero]

/-- Both sides of the single-scale drop/cancellation bound scale by the
same genuine Euclidean derivative-volume factor. -/
theorem normalizeDensityError_cost {β:X d→ℝ} {s D:ℝ} (hs:0< s)
    (E:DensityError β (s*D)):
    errorCost (normalizeDensityError hs E)=(s*(s^d)⁻¹)*errorCost E := by
  unfold errorCost
  have he : (normalizeDensityError hs E).scale=E.scale:=rfl
  rw [he]
  change Real.sqrt E.scale*(∫x,|s*β (s • x)| ∂volume)=_
  rw [abs_integral_dilateDensity β hs]
  ring

end
end R17

end

/-! ## R17.SingleScaleAllRadii -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {n:ℕ}

/-- Full physical-scale version of the genuine Euclidean single-scale
reverse-gradient estimate, uniform over any compact positive aperture
interval and every mesh scale s>0. Both sides are actual physical
derivative integrals; the Jacobian factor cancels exactly. This is
the scope needed to invoke the source's one-sided lemma at each scale. -/
theorem actual_singleScale_reverse_all_scales (hd:2≤ n+1) {amin A R D:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hR:0≤ R) (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (α:ℝ) (_:amin≤α) (_:α≤ A) (s:ℝ) (_:0< s)
      (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc s (2*s))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) (s*D))
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (s*(R+2*A+4)),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) (s*R) (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  obtain ⟨C,hC,hscale⟩:=actual_singleScale_reverse_uniform_aperture hd hamin hA hR hD
  refine ⟨C,hC,?_⟩
  intro ι inst α hαmin hαA s hs g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let J' : Set ℝ:=(fun r=>r/s) '' J
  let g':X (n+1)→ℝ:=dilateInput s g
  let a':X (n+1):=s⁻¹ • a
  let σ':ConeIndex (n+1)→X (n+1)→ℝ:=fun j=>dilateDensity s (σ j)
  let β':ConeIndex (n+1)→ι→X (n+1)→ℝ:=fun j i=>dilateDensity s (β j i)
  let E':∀j i,DensityError (β' j i) D:=fun j i=>normalizeDensityError hs (E j i)
  have hg':ContDiff ℝ 1 g':=dilateInput_contDiff hg s
  have hgS':HasCompactSupport g':=dilateInput_compact hgS hs.ne'
  have hLip':LipschitzWith (K*⟨s,hs.le⟩) g':=dilateInput_lipschitz hLip hs
  have hJ':IsCompact J':=hJ.image (continuous_id.div_const s)
  have hJn':J'.Nonempty:=hJn.image _
  have hJsub':J'⊆Set.Icc 1 2:=by
    rintro r ⟨q,hq,rfl⟩
    exact ⟨(le_div_iff₀ hs).mpr (by simpa using (hJsub hq).1),
      (div_le_iff₀ hs).mpr (hJsub hq).2⟩
  have hσn':∀j x,0≤σ' j x:=fun j x=>mul_nonneg hs.le (hσn j (s • x))
  have hσI':∀j,Integrable (σ' j) volume:=fun j=>dilateDensity_integrable (hσI j) hs.ne'
  have hdecomp':∀j,∀x∈closedBall a' (R+2*A+4),
        fderiv ℝ g' x (coneVec e i0 j)=σ' j x+∑ i,β' j i x := by
    intro j x hx
    have hx':s • x∈closedBall a (s*(R+2*A+4)):=by
      have hdist:‖x-a'‖≤ R+2*A+4:=by simpa [dist_eq_norm] using hx
      have he:s • (x-a')=s • x-a:=by dsimp [a'];simp [smul_sub,smul_smul,hs.ne']
      rw [mem_closedBall,dist_eq_norm,←he,norm_smul,Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hdist hs.le
    change fderiv ℝ (dilateInput s g) x (coneVec e i0 j)=_
    rw [fderiv_dilate hs.ne',_root_.smul_apply,smul_eq_mul,hdecomp j (s • x) hx',
      mul_add,mul_sum]
    rfl
  have H := hscale α hαmin hαA g' hg' hgS' hLip' J' hJ' hJn' hJsub' e i0 a'
      σ' β' E' hσn' hσI' hdecomp'
  have hJscale : ((fun q=>s*q) '' J')=J:=by
    ext q
    constructor
    · rintro ⟨r,⟨p,hp,rfl⟩,rfl⟩
      simpa [mul_div_cancel₀ _ hs.ne'] using hp
    · intro hq
      exact ⟨q/s,⟨q,hq,rfl⟩,by field_simp⟩
  have hG' : signedBand J' α g'=dilateInput s (signedBand J α g):=by
    funext x
    change signedBand J' α (dilateInput s g) x=signedBand J α g (s • x)
    rw [signedBand_dilate,hJscale]
  rw [hG',reverseGradient_integral_dilate hs] at H
  have hEcost (j:ConeIndex (n+1)) (i:ι):errorCost (E' j i)=
      (s*(s^(n+1))⁻¹)*errorCost (E j i):=
    normalizeDensityError_cost hs (E j i)
  simp_rw [hEcost,←mul_sum] at H
  have hfactor:0< s*(s^(n+1))⁻¹:=mul_pos hs (inv_pos.mpr (pow_pos hs _))
  apply (mul_le_mul_iff_of_pos_left hfactor).mp
  nlinarith only [H]

end
end R17

end

/-! ## R17.ActualGridReverse -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma near_direction_inner_nonneg {v n θ:X d} (hv:‖v‖≤2)
    (hn:1≤@inner ℝ _ _ v n) (hθ:‖θ-n‖≤1/4):
    0≤@inner ℝ _ _ v θ := by
  have H:=abs_real_inner_le_norm v (θ-n)
  rw [inner_sub_right] at H
  have H': ‖v‖*‖θ-n‖≤(2:ℝ)*(1/4):=mul_le_mul hv hθ (norm_nonneg _) (by norm_num)
  linarith [(abs_le.mp (H.trans H')).1]

theorem coneVec_close_nonneg (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (θ:X d) (hθ:‖θ-e i0‖≤1/4) (j:ConeIndex d):
    0≤@inner ℝ _ _ (coneVec e i0 j) θ := by
  have hself:@inner ℝ _ _ (e i0) (e i0)=1:=by
    rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one];norm_num
  cases j with
  | none =>
    apply near_direction_inner_nonneg _ _ hθ
    · simp [coneVec,e.orthonormal.norm_eq_one]
    · simp [coneVec,hself]
  | some j =>
    rcases j with ⟨i,b⟩
    cases b
    · by_cases h:i=i0
      · subst i
        simp [coneVec]
      · have hinner:=e.orthonormal.inner_eq_zero h
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,Bool.false_eq_true,if_false]
          exact (norm_sub_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_sub_left,hself,hinner]
    · by_cases h:i=i0
      · subst i
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,if_true]
          exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_add_left,hself] <;> norm_num
      · have hinner:=e.orthonormal.inner_eq_zero h
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,if_true]
          exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_add_left,hself,hinner]

def goodGridLabel (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (s:ℝ) {M:ℕ}
    (g:X d→ℝ) (q:LatticeIndex d M):Bool :=
  decide (‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4)

def directionalErrorCost {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):ℝ :=
  ∑j:ConeIndex d,∑i:GridPacketIndex d M k,
    errorCost (localErrorWitness
      (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
        Measurable (fun y=>fderiv ℝ g y (coneVec e i0 j)))
      (scalar_directional_integrable hg hgc (coneVec e i0 j)) hs M k S
      (goodGridLabel e i0 (physicalScale s₀ k) g) i)

/-- The source local reverse-gradient lemma is now applied to the actual
finite grid derivative decomposition, with the good-cell sign obtained
from the genuine vector direction. The only remaining geometric input
is the local hat partition on the necessary receiver ball. -/
theorem grid_reverse_bound {n:ℕ} (hd:2≤ n+1) {amin A R:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hR:0≤ R) :
    ∃C:ℝ,0≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤ A)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k) (2*physicalScale s₀ k))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (physicalScale s₀ k*(R+2*A+4)),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) (physicalScale s₀ k*R) (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=actual_singleScale_reverse_all_scales hd hamin hA hR
    (D:=(n+1:ℕ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
  let f:=fun j:ConeIndex (n+1)=>fun y=>fderiv ℝ g y (coneVec e i0 j)
  have hm:∀j,Measurable (f j):=fun j=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hI:∀j,Integrable (f j) volume:=fun j=>scalar_directional_integrable hg hgc (coneVec e i0 j)
  let good:LatticeIndex (n+1) M→Bool:=goodGridLabel e i0 s g
  let σ:=fun j=>localPositiveDensity (hm j) (hI j) hs M k S good
  let β:=fun j=>localErrorPacket (hm j) (hI j) hs M k S good
  let E:∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (s*((n+1:ℕ):ℝ)):=
    fun j i=>localErrorWitness (hm j) (hI j) hs M k S good i
  have hσn:∀j x,0≤σ j x:=by
    intro j
    apply localPositive_nonneg
    intro q hq hgood
    have hθ:‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4:=by
      simpa [good,goodGridLabel] using hgood
    exact directional_residual_nonnegative hg hgc hs M hbox (e i0) (coneVec e i0 j) k q
      (coneVec_close_nonneg e i0 _ hθ j)
  have hσI:∀j,Integrable (σ j) volume:=fun j=>localPositive_integrable (hm j) (hI j) hs M k S good
  have hdec:∀j,∀x∈closedBall a (s*(R+2*A+4)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x hx)
  exact H α hαmin hαA s (physicalScale_pos hs k) g hg hgc hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdec

end
end R17

end

/-! ## R17.PacketCost -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

lemma cancellationResidual_norm_eq_abs {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
    (f:ActualDensity μ):
    (∫y,|(actualResidual μ f).val y| ∂μ)=|(∫ y,f.val y ∂μ)| := by
  let S:=actualDensitySplit μ f
  change (∫y,|S.rem y| ∂μ)=_
  by_cases h:0≤∫y,f.val y ∂μ
  · simp_rw [abs_of_nonneg (S.rem_nonneg h _)]
    rw [S.rem_mass,abs_of_nonneg h]
  · have hn:=le_of_not_ge h
    simp_rw [abs_of_nonpos (S.rem_nonpos hn _)]
    rw [integral_neg,S.rem_mass,abs_of_nonpos hn]

lemma localPacketCost_inl {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (q:LatticeIndex d M):
    errorCost (localErrorWitness hf hI hs M k S good (Sum.inl q))=
      if q∈S ∧ good q=false then
        ∫y,|(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y| ∂volume
      else 0:=by
  unfold errorCost
  change Real.sqrt (1:ℝ)*(∫y,|localErrorPacket hf hI hs M k S good (Sum.inl q) y| ∂volume)=_
  rw [Real.sqrt_one,one_mul]
  by_cases h:q∈S∧good q=false
  · simp [localErrorPacket,h]
  · simp [localErrorPacket,h]

lemma localPacketCost_inr_le {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M):
    errorCost (localErrorWitness hf hI hs M k S good (Sum.inr t))≤
      if t.1∈S then (3/4:ℝ)^(k-t.2.1.val)*composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        ∫y,|(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y| ∂volume
      else 0:=by
  unfold errorCost
  change Real.sqrt (packetScale s₀ (Sum.inr t))*(∫y,|localErrorPacket hf hI hs M k S good (Sum.inr t) y| ∂volume)≤_
  by_cases h:t.1∈S
  · rw [if_pos h]
    have hc:=composedCoeff_nonneg (actualGridWeight s₀ M)
      (fun _ _ _=>interpolationCoeff_nonneg _ _ _) k t.2.1.val t.1 t.2.2
    simp only [localErrorPacket,h,if_true,abs_mul,abs_of_nonneg hc,integral_const_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (packetScale_sqrt_le hs t)
      (mul_nonneg hc (integral_nonneg fun _=>abs_nonneg _))
  · rw [if_neg h]
    simp [localErrorPacket,h]

/-- Exact source charge of every constructed local packet, with
fine descendant errors paid by the geometric square-root level
factor. Coarse bad cells pay only their actual scalar residual mass. -/
theorem localPacketCost_sum {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool):
    (∑i:GridPacketIndex d M k,errorCost (localErrorWitness hf hI hs M k S good i))≤
      (∑q∈S.filter (fun q=>good q=false),
        ∫y,|(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y| ∂volume)+
      ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
        composedCoeff (actualGridWeight s₀ M) k l q z*
        ∫y,|(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l z).val y| ∂volume := by
  let ρ:=fun q:LatticeIndex d M=>∫y,|(cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y| ∂volume
  let β:=fun (l:ℕ) (q:LatticeIndex d M)=>∫y,|(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) l q).val y| ∂volume
  let C:=composedCoeff (@actualGridWeight d s₀ M)
  rw [Fintype.sum_sum_type]
  simp_rw [localPacketCost_inl]
  have Hρ:(∑q,if q∈S ∧ good q=false then ρ q else 0)=∑q∈S.filter (fun q=>good q=false),ρ q:=by
    rw [sum_filter]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    simp [hq]
  have Hβ:=sum_le_sum (s:=(univ:Finset (LatticeIndex d M×Fin (k+1)×LatticeIndex d M)))
    (fun t _=>localPacketCost_inr_le hf hI hs M k S good t)
  refine (add_le_add_right Hβ _).trans_eq ?_
  change (∑q,if q∈S∧good q=false then ρ q else 0)+
    (∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then
      (3/4:ℝ)^(k-t.2.1.val)*C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0)=_
  rw [Hρ]
  congr 1
  rw [Fintype.sum_prod_type,←sum_subset (subset_univ S) (fun q _ hnot=>by simp [hnot])]
  apply sum_congr rfl
  intro q hq
  rw [Fintype.sum_prod_type]
  simp only [if_pos hq,mul_assoc,←mul_sum]
  exact Fin.sum_univ_eq_sum_range (fun l:ℕ=>(3/4:ℝ)^(k-l)*∑z,C k l q z*β l z) (n:=k+1)

end
end R17

end

/-! ## R17.DirectionalPacketCost -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

def directionalFineErrorNorm {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0< s₀) (M l:ℕ) (q:LatticeIndex d M):ℝ:=
  ∫y,|(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y w)) (scalar_directional_integrable hg hgc w) hs M) l q).val y| ∂volume

lemma directionalFineErrorNorm_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0< s₀) (M l:ℕ) (q:LatticeIndex d M):
    0≤ directionalFineErrorNorm hg hgc w hs M l q :=
  integral_nonneg fun _=>abs_nonneg _

/-- Actual directional cancellation budget for arbitrary (not
unit-normalized) cone vectors. -/
theorem directionalFineErrorNorm_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0< s₀) (M:ℕ) (hM:0< M) (N:ℕ):
    (∑l∈range (N+1),∑q:LatticeIndex d M,directionalFineErrorNorm hg hgc w hs M l q)≤
      ‖w‖*(∫y,‖gradient g y‖ ∂volume) := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  have H:=actualGrid_total_cancellation hm hI hs M hM N
  have Hr:=totalDensityNorm_nonneg (volume:Measure (X d))
    (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) N)
  have H0 : (∑l∈range (N+1),∑q:LatticeIndex d M,directionalFineErrorNorm hg hgc w hs M l q)≤
      ∫y,|fderiv ℝ g y w| ∂volume:=by
    unfold totalDensityNorm at H Hr
    unfold directionalFineErrorNorm
    exact (le_add_of_nonneg_right Hr).trans H
  refine H0.trans ?_
  rw [←integral_const_mul]
  apply integral_mono hI.abs ((actualGradient_integrable hg hgc).norm.const_mul _)
  intro y
  change |fderiv ℝ g y w|≤‖w‖*‖gradient g y‖
  rw [←Real.norm_eq_abs,gradient_norm_eq,mul_comm]
  exact (fderiv ℝ g y).le_opNorm w

lemma directionalResidual_norm_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (q:LatticeIndex d M)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    (∫y,|(cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
        Measurable (fun y=>fderiv ℝ g y w)) (scalar_directional_integrable hg hgc w) hs M) k q).val y| ∂volume)
      ≤‖w‖*gridMass (physicalScale s₀ k) q.1 (gradient g) := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  change (∫y,|(actualResidual volume (cancellationInput volume (actualGridWeight s₀ M)
    (gridFineDensities hm hI hs M) k q)).val y| ∂volume)≤_
  rw [cancellationResidual_norm_eq_abs]
  have H:=cancellationResidual_mass volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q
  have H':(∫y,(cancellationInput volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q).val y ∂volume)=
    ∫y,(rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q).val y ∂volume :=
    (actualDensitySplit volume _).rem_mass.symm.trans H
  rw [H']
  simp_rw [gridScalar_raw_identity hm hI hs M (scalar_directional_box hbox w) k q]
  rw [gridScalar_directional_mass hg hgc (physicalScale_pos hs k),InnerProductSpace.toDual_apply_apply]
  exact abs_real_inner_le_norm _ _

lemma coneVec_norm_le_two (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (j:ConeIndex d):
    ‖coneVec e i0 j‖≤2 := by
  cases j with
  | none => simp [coneVec,e.orthonormal.norm_eq_one]
  | some ij =>
    rcases ij with ⟨i,b⟩
    cases b
    · simp only [coneVec,Bool.false_eq_true,if_false]
      exact (norm_sub_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
    · simp only [coneVec,if_true]
      exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)

/-- Actual source charge inequality: the bad cells contribute only
their vector masses (times the finite number of cone directions),
and the remaining terms are precisely the fine-error charges. -/
theorem directionalErrorCost_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    directionalErrorCost hg hgc hs M k S e i0≤
      2*(Fintype.card (ConeIndex d):ℝ)*
        (∑q∈S.filter (fun q=>goodGridLabel e i0 (physicalScale s₀ k) g q=false),
          gridMass (physicalScale s₀ k) q.1 (gradient g))+
      ∑j:ConeIndex d,∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
        composedCoeff (actualGridWeight s₀ M) k l q z*
          directionalFineErrorNorm hg hgc (coneVec e i0 j) hs M l z := by
  let good:LatticeIndex d M→Bool:=goodGridLabel e i0 (physicalScale s₀ k) g
  let B:=∑q∈S.filter (fun q=>good q=false),gridMass (physicalScale s₀ k) q.1 (gradient g)
  let C:=fun j:ConeIndex d=>∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
    composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc (coneVec e i0 j) hs M l z
  unfold directionalErrorCost
  refine (sum_le_sum (fun j _=>localPacketCost_sum
    (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
    (scalar_directional_integrable hg hgc (coneVec e i0 j)) hs M k S good)).trans ?_
  refine (sum_le_sum (fun j _=>add_le_add_left (show _≤2*B from ?_) (C j))).trans_eq ?_
  · unfold B
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact (directionalResidual_norm_bound hg hgc (coneVec e i0 j) hs M k q hbox).trans
      (mul_le_mul_of_nonneg_right (coneVec_norm_le_two e i0 j) (gridMass_nonneg _ _ _))
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    change _=2*(Fintype.card (ConeIndex d):ℝ)*B+∑j,C j
    rw [Finset.card_univ]
    ring

end
end R17

end

/-! ## R17.BumpPacketReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Real scalar kernel pairing is measurable, by the actual product
integral of the measurable two-variable kernel and signed density. -/
lemma bumpKernelPair_measurable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβ:Measurable β) (s:ℝ):
    Measurable (fun x=>∫y,dilatedKernel ψ s x y*β y ∂volume):=
  (((dilatedKernel_measurable hψ s).mul (hβ.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable

/-- Uniform receiver for an actual DensityError at a physical scale s.
Large errors use only kernel L1 mass; smaller actual zero-mass errors
gain a factor at least sqrt(relativeScale). -/
theorem bumpPacket_L1 {ψ β:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hψS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hm:Measurable β) {s:ℝ} (hs:0< s) (D:ℝ) (hD:0≤ D)
    (E:DensityError β (s*D)):
    let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
    (∫⁻x,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*β y ∂volume| ∂volume)≤
      ENNReal.ofReal (C*errorCost E):=by
  let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
  have hI:Integrable ψ volume:=hψ.continuous.integrable_of_hasCompactSupport hψS
  have hM:0≤(∫y,|β y| ∂volume):=integral_nonneg (fun _=>abs_nonneg _)
  have hC:0≤ C:=(integral_nonneg (fun x=>abs_nonneg (ψ x))).trans (le_max_left _ _)
  have hT:0≤ translationConstant ψ K R:=
    (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  by_cases he:E.scale<1
  · have hb:Function.support β⊆closedBall E.anchor (s*D*E.scale):=
      fun x hx=>mem_closedBall.mpr (E.support_diameter x hx)
    have H:=dilatedKernel_cancelled_density_L1 hψ hψS R hR hm E.integrable (E.zero_mass he)
      hs E.anchor (mul_nonneg (mul_nonneg hs.le hD) E.scale_pos.le) hb
    refine H.trans ?_
    rw [←ENNReal.ofReal_mul (mul_nonneg hT (le_min (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg hs.le hD) E.scale_pos.le) hs.le)))]
    apply ENNReal.ofReal_le_ofReal
    unfold errorCost
    have H0:(s*D*E.scale)/s=D*E.scale:=by field_simp [hs.ne']
    rw [H0]
    have Hsqrt:E.scale≤ Real.sqrt E.scale:=by
      have Hs:=Real.sq_sqrt E.scale_pos.le
      have Hs1:Real.sqrt E.scale≤1:=by simpa using Real.sqrt_le_sqrt E.scale_le
      nlinarith [Real.sqrt_nonneg E.scale]
    have H1:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (D*E.scale)) hT
    have H2:=mul_le_mul_of_nonneg_left Hsqrt (mul_nonneg hT hD)
    have H3:=mul_le_mul_of_nonneg_right (le_max_right (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)) (Real.sqrt_nonneg E.scale)
    have HH:translationConstant ψ K R*min 1 (D*E.scale)≤ C*Real.sqrt E.scale:=by
      nlinarith only [H1,H2,H3]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right HH hM
  · have h1:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt he)
    have H:=signed_density_L1 volume volume (dilatedKernel_measurable hψ.continuous.measurable s) hm E.integrable
      MeasurableSet.univ (subset_univ _) (fun y _=>le_of_eq (dilatedKernel_L1_mass hI hs y))
    refine H.trans ?_
    rw [←ENNReal.ofReal_mul (integral_nonneg (fun x=>abs_nonneg (ψ x)))]
    apply ENNReal.ofReal_le_ofReal
    unfold errorCost
    rw [h1,Real.sqrt_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM

/-- Finite actual signed packet receiver on an arbitrary local set:
where the physical kernel is supported inside the exact local
decomposition, this bounds the local derivative pairing. -/
theorem bumpPacket_assembly {ψ f:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hψS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hf:Measurable f) (hI:Integrable f volume)
    {s:ℝ} (hs:0< s) (D:ℝ) (hD:0≤ D)
    {J:Type*} [Fintype J] (β:J→X d→ℝ) (hm:∀j,Measurable (β j))
    (E:∀j,DensityError (β j) (s*D))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hdec:∀y∈U,f y=∑j,β j y)
    (hkernel:∀x∈Q,∀y∉U,dilatedKernel ψ s x y=0):
    let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
    (∫⁻x in Q,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*f y ∂volume| ∂volume)≤
      ∑j,ENNReal.ofReal (C*errorCost (E j)):=by
  let C:=max (∫x,|ψ x| ∂volume) (translationConstant ψ K R*D)
  let S:=fun j:J=>fun x:X d=>∫y,dilatedKernel ψ s x y*β j y ∂volume
  have hSm:∀j,Measurable (S j):=fun j=>bumpKernelPair_measurable hψ.continuous.measurable (hm j) s
  have He:∀x∈Q,(∫y,dilatedKernel ψ s x y*f y ∂volume)=∑j,S j x:=by
    intro x hx
    have hp:∀y,dilatedKernel ψ s x y*f y=∑j,dilatedKernel ψ s x y*β j y:=by
      intro y
      by_cases hy:y∈U
      · rw [hdec y hy,mul_sum]
      · simp [hkernel x hx y hy]
    simp_rw [hp]
    exact integral_finsetSum _ (fun j _=>dilatedKernel_row_density_integrable hψ.continuous hψS (hm j) (E j).integrable s x)
  change _≤∑j,ENNReal.ofReal (C*errorCost (E j))
  refine (lintegral_mono_ae (g:=fun x=>∑j,ENNReal.ofReal |S j x|) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hQ] with x hx
    rw [He x hx]
    refine (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans_eq ?_
    exact ENNReal.ofReal_sum_of_nonneg (fun j _=>abs_nonneg (S j x))
  · rw [lintegral_finsetSum _ (fun j _=>(hSm j).abs.ennreal_ofReal)]
    apply sum_le_sum
    intro j _
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (bumpPacket_L1 hψ hψS R hR (hm j) hs D hD (E j))

end
end R17

end

/-! ## R17.ActualGridBumpBound -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma localErrorPacket_measurable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (j:GridPacketIndex d M k):
    Measurable (localErrorPacket hf hI hs M k S good j):=by
  cases j with
  | inl q=>
    change Measurable (fun y=>if q∈S∧good q=false then
      (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0)
    by_cases h:q∈S∧good q=false
    · simp only [if_pos h]
      exact (cancellationResidual volume _ _ k q).measurable_val
    · simp only [if_neg h]
      exact measurable_const
  | inr t=>
    change Measurable (fun y=>if t.1∈S then
      composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0)
    by_cases h:t.1∈S
    · simp only [if_pos h]
      exact measurable_const.mul (cancellationError volume _ _ t.2.1.val t.2.2).measurable_val
    · simp only [if_neg h]
      exact measurable_const

lemma localPositive_false {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)) (y:X d):
    localPositiveDensity hf hI hs M k S (fun _=>false) y=0:=by
  unfold localPositiveDensity
  simp

def actualBumpCostConstant (d:ℕ):ℝ:=
  max (∫x:X d,|normalizedBump 1 x| ∂volume)
      (translationConstant (normalizedBump (d:=d) 1)
        ⟨bumpNormConstant d 1,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num : (0:ℝ)<1)).le⟩ 1*(d:ℝ))

lemma actualBumpCostConstant_nonneg (d:ℕ):0≤ actualBumpCostConstant d:=
  (integral_nonneg (fun x=>abs_nonneg (normalizedBump 1 x))).trans (le_max_left _ _)

/-- The actual H_k directional L1 bound of source (5.5), with the exact
physical grid scalar residuals and finer cancellation charge. Every
density packet and its support is constructed from the actual input
Frechet gradient. The needed local partition is explicit. -/
theorem grid_bump_directional_L1 {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hpart:∀y∈U,∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (hball:∀x∈Q,ball x (physicalScale s₀ k)⊆U):
    (∫⁻x in Q,ENNReal.ofReal |fderiv ℝ (bumpAverage (physicalScale s₀ k) g) x w| ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*
       (‖w‖*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+
        ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
          composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc w hs M l z)):=by
  let ψ:=normalizedBump (d:=d) 1
  let L:ℝ≥0:=⟨bumpNormConstant d 1,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num : (0:ℝ)<1)).le⟩
  let f:=fun y=>fderiv ℝ g y w
  let hf:Measurable f:=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:Integrable f volume:=scalar_directional_integrable hg hgc w
  let good:LatticeIndex d M→Bool:=fun _=>false
  let β:=fun j=>localErrorPacket hf hI hs M k S good j
  let E:=fun j=>localErrorWitness hf hI hs M k S good j
  let s:=physicalScale s₀ k
  have hψ:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hψLip:LipschitzWith L ψ:=normalizedBump_uniform_lipschitz (by norm_num)
  have hψS:tsupport ψ⊆closedBall 0 1:=by
    exact closure_minimal (hψ.2.2.2.2.1.trans ball_subset_closedBall) isClosed_closedBall
  have hs':0< s:=physicalScale_pos hs k
  have hdec:∀y∈U,f y=∑j,β j y:=by
    intro y hy
    have H:=localGrid_packet_identity hf hI hs M k S good (scalar_directional_box hbox w) y (hpart y hy)
    rw [localPositive_false] at H
    simpa only [zero_add] using H
  have hkern:∀x∈Q,∀y∉U,dilatedKernel ψ s x y=0:=by
    intro x hx y hy
    have H:y∉ball x s:=fun h=>hy (hball x hx h)
    have Hdist:s≤‖x-y‖:=by
      rw [mem_ball,dist_eq_norm,norm_sub_rev] at H
      exact le_of_not_gt H
    have Hout:s⁻¹ • (x-y)∉ball (0:X d) 1:=by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs'),not_lt]
      rw [←div_eq_inv_mul,le_div_iff₀ hs',one_mul]
      exact Hdist
    have Hzero:ψ (s⁻¹ • (x-y))=0:=by by_contra hn;exact Hout (hψ.2.2.2.2.1 hn)
    simp [dilatedKernel,Hzero]
  have H:=bumpPacket_assembly hψLip hψ.2.2.2.1 1 hψS hf hI hs' (d:ℝ) (Nat.cast_nonneg _) β
    (fun j=>localErrorPacket_measurable hf hI hs M k S good j) E hQ hdec hkern
  have he:(∫⁻x in Q,ENNReal.ofReal |fderiv ℝ (bumpAverage s g) x w| ∂volume)=
      ∫⁻x in Q,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*f y ∂volume| ∂volume:=by
    apply lintegral_congr
    intro x
    rw [bumpAverage_gradient_density hs' hg hgc]
  rw [he]
  refine H.trans ?_
  have hcost:∀j,0≤ errorCost (E j):=fun j=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _=>abs_nonneg _))
  have hC:=actualBumpCostConstant_nonneg d
  change (∑j,ENNReal.ofReal (actualBumpCostConstant d*errorCost (E j)))≤_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hC (hcost j)),←mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  refine (localPacketCost_sum hf hI hs M k S good).trans ?_
  have he:S.filter (fun q=>good q=false)=S:=by ext q;simp [good]
  rw [he]
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum (fun q _=>directionalResidual_norm_bound hg hgc w hs M k q hbox)
  · exact le_rfl

end
end R17

end

/-! ## R17.GridPacketPointwise -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

variable {Y J:Type*} [MeasurableSpace Y] [Fintype J] (μ:Measure Y)

lemma cancellationInput_abs_raw (w:ℕ→J→J→ℝ) (f F:J→ActualDensity μ)
    (hw:∀k p q,0≤ w k p q) (hf:∀q y,|(f q).val y|≤(F q).val y):
    ∀k q y,|(cancellationInput μ w f k q).val y|≤(rawMultiscaleDensity μ w F k q).val y:=by
  intro k
  induction k with
  | zero=>exact hf
  | succ k ih=>
    intro p y
    change |∑q,w k p q*(cancellationResidual μ w f k q).val y|≤
      ∑q,w k p q*(rawMultiscaleDensity μ w F k q).val y
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro q _
    rw [abs_mul,abs_of_nonneg (hw k p q)]
    apply mul_le_mul_of_nonneg_left _ (hw k p q)
    have H:|(cancellationResidual μ w f k q).val y|≤|(cancellationInput μ w f k q).val y|:=by
      have H:|(cancellationResidual μ w f k q).val y|+|(cancellationError μ w f k q).val y|=
        |(cancellationInput μ w f k q).val y|:=(actualDensitySplit μ _).norm_split y
      linarith [abs_nonneg ((cancellationError μ w f k q).val y)]
    exact H.trans (ih q y)

variable {d:ℕ} [Nonempty (Fin d)]

lemma gridCancellation_abs_bound {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ)
    (hbox:∀y,f y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (k:ℕ) (q:LatticeIndex d M) (y:X d):
    |(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y|≤|f y|∧
    |(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y|≤|f y|:=by
  let w:=@actualGridWeight d s₀ M
  let F:=gridFineDensities hf hI hs M
  let G:=gridFineDensities hf.abs hI.abs hs M
  have hFG:∀q y,|(F q).val y|≤(G q).val y:=by
    intro q y
    change |tensorHat s₀ q.1 y*f y|≤ tensorHat s₀ q.1 y*|f y|
    rw [abs_mul,abs_of_nonneg (tensorHat_nonneg _ _ _)]
  have HI:=cancellationInput_abs_raw volume w F G (fun k p q=>interpolationCoeff_nonneg _ _ _) hFG k q y
  have Hraw:(rawMultiscaleDensity volume w G k q).val y=tensorHat (physicalScale s₀ k) q.1 y*|f y|:=
    gridScalar_raw_identity hf.abs hI.abs hs M (fun y hy=>hbox y (fun h=>hy (by simp [h]))) k q y
  rw [Hraw] at HI
  have Hhat:tensorHat (physicalScale s₀ k) q.1 y≤1:=by
    unfold tensorHat
    exact prod_le_one₀ (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _)
  have HI':|(cancellationInput volume w F k q).val y|≤|f y|:=
    HI.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right Hhat (abs_nonneg _))
  have Hsplit:|(cancellationResidual volume w F k q).val y|+|(cancellationError volume w F k q).val y|=
       |(cancellationInput volume w F k q).val y|:=(actualDensitySplit volume _).norm_split y
  constructor
  · exact (by linarith [abs_nonneg ((cancellationError volume w F k q).val y)] :
      |(cancellationResidual volume w F k q).val y|≤|(cancellationInput volume w F k q).val y|).trans HI'
  · exact (by linarith [abs_nonneg ((cancellationResidual volume w F k q).val y)] :
      |(cancellationError volume w F k q).val y|≤|(cancellationInput volume w F k q).val y|).trans HI'

lemma localErrorPacket_abs_bound {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool)
    (hbox:∀y,f y≠0→∀i,|y i|≤ s₀*(M:ℝ)) (j:GridPacketIndex d M k) (y:X d):
    |localErrorPacket hf hI hs M k S good j y|≤|f y|:=by
  cases j with
  | inl q=>
    change |if q∈S∧good q=false then (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0|≤|f y|
    split_ifs
    · exact (gridCancellation_abs_bound hf hI hs M hbox k q y).1
    · simp
  | inr t=>
    change |if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*(cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0|≤|f y|
    split_ifs
    · have hc:0≤ composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2:=
        composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _
      have hc1:composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2≤1:=by
        rw [actualGrid_composedCoeff hs M k t.2.1.val (Nat.le_of_lt_succ t.2.1.isLt)]
        unfold tensorHat
        exact prod_le_one₀ (fun _ _=>hat_nonneg _) (fun _ _=>hat_le_one _)
      rw [abs_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (gridCancellation_abs_bound hf hI hs M hbox t.2.1.val t.2.2 y).2 hc).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (abs_nonneg (f y))
    · simp

/-- Every actual local packet belongs to a uniformly bounded ambient
cell around its receiver centre, including fine descendants. This
uses the actual composed hat weight, not an arbitrary fine-support
assumption. -/
theorem localErrorPacket_receiver_support {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (c:X d) {L:ℝ} (hL:0≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i|≤ L*physicalScale s₀ k)
    (j:GridPacketIndex d M k):
    ∀y∈Function.support (localErrorPacket hf hI hs M k S good j),∀i,
      |y i-c i|≤(L+2)*physicalScale s₀ k:=by
  intro y hy i
  cases j with
  | inl q=>
    have hq:q∈S∧good q=false:=by
      by_contra H
      exact hy (by simp [localErrorPacket,H])
    have Hy:= (actualGrid_cancellation_support hf hI hs M k q).1
      (show y∈Function.support (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val from
        by simpa [localErrorPacket,hq] using hy)
    have Hd:=tensorHat_support_coordinate (physicalScale_pos hs k) Hy i
    exact (abs_sub_le _ (gridCenter (physicalScale s₀ k) q.1 i) _).trans
      ((add_le_add Hd.le (hS q hq.1 i)).trans (by linarith [physicalScale_pos hs k]))
  | inr t=>
    let l:=t.2.1.val
    let q:=t.1
    let z:=t.2.2
    have hq:q∈S:=by by_contra H;exact hy (by simp [localErrorPacket,q,H])
    have hp:composedCoeff (actualGridWeight s₀ M) k l q z≠0:=by
      intro H
      exact hy (by simp [localErrorPacket,q,l,z,hq,H])
    have hz:y∈Function.support (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l z).val:=by
      intro H
      exact hy (by simp [localErrorPacket,q,l,z,hq,H])
    have hfine: y∈Function.support (tensorHat (physicalScale s₀ l) z.1):=
      (actualGrid_cancellation_support hf hI hs M l z).2 hz
    have hmono:physicalScale s₀ l≤ physicalScale s₀ k:=physicalScale_mono hs (Nat.le_of_lt_succ t.2.1.isLt)
    have Hd1:=tensorHat_support_coordinate (physicalScale_pos hs l) hfine i
    have Hd2:|gridCenter (physicalScale s₀ l) z.1 i-gridCenter (physicalScale s₀ k) q.1 i|< physicalScale s₀ k:=by
      rw [actualGrid_composedCoeff hs M k l (Nat.le_of_lt_succ t.2.1.isLt)] at hp
      exact tensorHat_support_coordinate (physicalScale_pos hs k) hp i
    have H1:=abs_sub_le (y i) (gridCenter (physicalScale s₀ l) z.1 i) (c i)
    have H2:=abs_sub_le (gridCenter (physicalScale s₀ l) z.1 i) (gridCenter (physicalScale s₀ k) q.1 i) (c i)
    have H3:=hS q hq i
    change |y i-gridCenter (physicalScale s₀ l) z.1 i|< physicalScale s₀ l at Hd1
    linarith only [H1,H2,H3,Hd1,Hd2,hmono]

end
end R17

end

/-! ## R17.PotentialPacketReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialPacketConstant (d:ℕ) (B L R D:ℝ):ℝ≥0∞:=
  max ((potentialSizeMomentConstant d B R)^(1/potentialExponent d))
    ((potentialMomentConstant d B L R)^(1/potentialExponent d)*ENNReal.ofReal (Real.sqrt D))

/-- Uniform normalized potential estimate on every actual DensityError,
including scale-one residuals and genuinely cancelled smaller packets.
The dimensionless square-root factor is exactly the source cost. -/
theorem potentialError_Lp_cost {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hm:Measurable β) {B R D T:ℝ}
    (hB:0≤ B) (hR:0< R) (hD:0≤ D) (hT:0≤ T)
    (hψS:tsupport ψ⊆closedBall 0 R) (hψB:∀x,|ψ x|≤ B)
    (hβS:Function.support β⊆closedBall 0 R) (hβB:∀y,|β y|≤ T)
    (E:DensityError β D) (hd:1≤ d) (i:Fin d):
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) (potentialExponent d)
      (fun x=>∫y,potentialCoord ψ i x y*β y ∂volume)≤
      potentialPacketConstant d B (L:ℝ) R D*ENNReal.ofReal (errorCost E):=by
  let C:=potentialPacketConstant d B (L:ℝ) R D
  let p:=potentialExponent d
  by_cases he:E.scale<1
  · let S:=closedBall (0:X d) R∩closedBall E.anchor (D*E.scale)
    have hSm:MeasurableSet S:=measurableSet_closedBall.inter measurableSet_closedBall
    have hβS':Function.support β⊆S:=fun y hy=>⟨hβS hy,mem_closedBall.mpr (E.support_diameter y hy)⟩
    have hSb:S⊆closedBall 0 R:=inter_subset_left
    have hdiam:∀y∈S,‖y-E.anchor‖≤ D*E.scale:=fun y hy=>by simpa [mem_closedBall,dist_eq_norm] using hy.2
    have H:=potentialCoord_pair_cancel_Lp hψ hm E.integrable (E.zero_mass he) hB hR hψS hψB
      hSm hβS' hSb hT hβB (mul_nonneg hD E.scale_pos.le) E.anchor hdiam hd i
    refine H.trans ?_
    rw [Real.sqrt_mul hD,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    unfold errorCost
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simp only [←mul_assoc]
    exact mul_le_mul_left (mul_le_mul_left (le_max_right _ _) _) _
  · have heq:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt he)
    have H:=potentialCoord_pair_size_Lp hψ.continuous.measurable hm E.integrable hB hR hψS hψB hβS hd i
    refine H.trans ?_
    unfold errorCost
    rw [heq,Real.sqrt_one,one_mul]
    exact mul_le_mul_left (le_max_left _ _) _

/-- Finite packet assembly of the normalized local potential. All
coordinate scalar densities are literal derivatives of the given
smooth input on U, and the true packet witnesses supply the gain. -/
theorem potentialGrid_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {L:ℝ≥0} (hψ:LipschitzWith L ψ) (hψc:HasCompactSupport ψ) (hnorm:∫z,ψ z ∂volume=1)
    {B R D:ℝ} (hB:0≤ B) (hR:0< R) (hD:0≤ D)
    (hψS:tsupport ψ⊆closedBall 0 R) (hψB:∀x,|ψ x|≤ B)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U)
    (hψU:Function.support ψ⊆U) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤ T i j) (hβB:∀i j y,|β i j y|≤ T i j)
    (E:∀i j,DensityError (β i j) D)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    (hd:1≤ d):
    realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>g x-(∫z,ψ z*g z ∂volume))≤
      ∑i:Fin d,∑j,potentialPacketConstant d B (L:ℝ) R D*ENNReal.ofReal (errorCost (E i j)):=by
  exact potential_Lp_assembly hg hgc hψ.continuous hψc hnorm hU hUm hψU hB hR hψS hψB hUR
    β hm hβS T hT hβB hdec hd _
    (fun i j=>potentialError_Lp_cost hψ (hm i j) hB hR hD (hT i j) hψS hψB
      (hβS i j) (hβB i j) (E i j) hd i)

end
end R17

end

/-! ## R17.AffineNormalize -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def shiftedInput (c:X d) (g:X d→ℝ) (x:X d):ℝ:=g (c+x)

lemma shiftedInput_contDiff {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c:X d):
    ContDiff ℝ 1 (shiftedInput c g):=hg.comp (by fun_prop)

lemma shiftedInput_compact {g:X d→ℝ} (hg:HasCompactSupport g) (c:X d):
    HasCompactSupport (shiftedInput c g):=by
  refine HasCompactSupport.of_support_subset_isCompact (hg.image (f:=fun x:X d=>x-c) (by fun_prop)) ?_
  intro x hx
  refine ⟨c+x,subset_tsupport g hx,?_⟩
  change c+x-c=x;abel

lemma shiftedInput_lipschitz {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) (c:X d):
    LipschitzWith K (shiftedInput c g):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=hg.dist_le_mul (c+x) (c+y)
  simpa [shiftedInput] using H

lemma shiftedInput_fderiv {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c x:X d):
    fderiv ℝ (shiftedInput c g) x=fderiv ℝ g (c+x):=by
  have H:=(hg.differentiable (by norm_num) (c+x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add c)
  have he : shiftedInput c g = g ∘ (fun y=>c+y) := by funext y; rfl
  rw [he]
  simpa only [ContinuousLinearMap.comp_id] using H.fderiv

def normalizedInput (c:X d) (s:ℝ) (g:X d→ℝ):X d→ℝ:=dilateInput s (shiftedInput c g)

lemma normalizedInput_contDiff {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c:X d) (s:ℝ):
    ContDiff ℝ 1 (normalizedInput c s g):=by
  unfold normalizedInput
  exact (shiftedInput_contDiff hg c).comp (by fun_prop)

lemma normalizedInput_compact {g:X d→ℝ} (hS:HasCompactSupport g) (c:X d) {s:ℝ} (hs:0< s):
    HasCompactSupport (normalizedInput c s g):=by
  unfold normalizedInput
  let f:=shiftedInput c g
  have hf:=shiftedInput_compact hS c
  refine HasCompactSupport.of_support_subset_isCompact (hf.image (f:=fun x:X d=>s⁻¹ • x) (by fun_prop)) ?_
  intro x hx
  refine ⟨s • x,subset_tsupport f hx,?_⟩
  simp [smul_smul,hs.ne']

lemma normalizedInput_fderiv {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c x:X d) {s:ℝ} (hs:0< s):
    fderiv ℝ (normalizedInput c s g) x=s • fderiv ℝ g (c+s • x):=by
  unfold normalizedInput
  rw [fderiv_dilate hs.ne',shiftedInput_fderiv hg]

def shiftedDensityError {β:X d→ℝ} {D:ℝ} (E:DensityError β D) (c:X d):
    DensityError (shiftedInput c β) D where
  integrable:=by
    change Integrable (β ∘ fun x:X d=>c+x) volume
    exact (measurePreserving_add_left (volume:Measure (X d)) c).integrable_comp_emb
      (measurableEmbedding_addLeft _) |>.mpr E.integrable
  scale:=E.scale
  scale_pos:=E.scale_pos
  scale_le:=E.scale_le
  anchor:=E.anchor-c
  support_diameter:=by
    intro x hx
    have H:=E.support_diameter (c+x) (show c+x∈Function.support β from hx)
    have he:x-(E.anchor-c)=c+x-E.anchor:=by abel
    rwa [dist_eq_norm,he,←dist_eq_norm]
  zero_mass:=by
    intro h
    unfold shiftedInput
    rw [integral_add_left_eq_self,E.zero_mass h]

lemma shiftedDensityError_cost {β:X d→ℝ} {D:ℝ} (E:DensityError β D) (c:X d):
    errorCost (shiftedDensityError E c)=errorCost E:=by
  unfold errorCost
  change Real.sqrt E.scale*(∫x,|β (c+x)| ∂volume)=_
  have H:=(measurePreserving_add_left (volume:Measure (X d)) c).integral_comp
    (measurableEmbedding_addLeft c) (fun x:X d=>|β x|)
  rw [H]

def affineDensity (c:X d) (s:ℝ) (β:X d→ℝ):X d→ℝ:=dilateDensity s (shiftedInput c β)

def affineDensityError {β:X d→ℝ} {s D:ℝ} (hs:0< s) (E:DensityError β (s*D)) (c:X d):
    DensityError (affineDensity c s β) D:=normalizeDensityError hs (shiftedDensityError E c)

set_option backward.isDefEq.respectTransparency false in
lemma affineDensityError_cost {β:X d→ℝ} {s D:ℝ} (hs:0< s) (E:DensityError β (s*D)) (c:X d):
    errorCost (affineDensityError hs E c)=(s*(s^d)⁻¹)*errorCost E:=by
  unfold affineDensityError
  exact (normalizeDensityError_cost hs (shiftedDensityError E c)).trans (congrArg (fun x => (s*(s^d)⁻¹)*x) (shiftedDensityError_cost E c))

lemma affineDensity_measurable {β:X d→ℝ} (hβ:Measurable β) (c:X d) (s:ℝ):
    Measurable (affineDensity c s β):=by
  unfold affineDensity dilateDensity shiftedInput
  exact (hβ.comp ((measurable_id.const_smul s).const_add c)).const_mul _

end
end R17

end

/-! ## R17.ActualGridPotential -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma potentialPacketConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1≤ d) (B L R D:ℝ):
    potentialPacketConstant d B L R D<⊤:=by
  unfold potentialPacketConstant
  have hsize:potentialSizeMomentConstant d B R<⊤:=by
    unfold potentialSizeMomentConstant
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top)
  have hpow:0≤1/potentialExponent d:=by have H:=potentialExponent_gt_one hd;positivity
  exact max_lt_iff.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hpow hsize.ne,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpow (potentialMomentConstant_finite d B L R).ne)
      ENNReal.ofReal_lt_top⟩

def gridPotentialConstant (d:ℕ) (L:ℝ):ℝ≥0∞:=
  potentialPacketConstant d (bumpNormConstant d 1) (bumpNormConstant d 1)
      ((d:ℝ)*(L+2)+4) (d:ℝ)

/-- Source normalized local potential estimate on the actual affine
rescaling of a smooth input and all actual coordinate cancellation
packets. Exact finite support and boundedness, physical Jacobian,
and zero-mass support gain are verified in the real grid. -/
theorem actualGrid_normalizedPotential {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (c:X d) {L:ℝ} (hL:0≤ L) (hd:1≤ d)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i|≤ L*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1):
    let s:=physicalScale s₀ k
    let G:=normalizedInput c s g
    let C:=∫z,normalizedBump 1 z*G z ∂volume
    realMomentNorm (volume.restrict (closedBall (0:X d) 3)) (potentialExponent d) (fun x=>G x-C)≤
      gridPotentialConstant d L * ENNReal.ofReal ((s*(s^d)⁻¹)*
        ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
          (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
            Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
          (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)):=by
  let s:=physicalScale s₀ k
  have hs':0< s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let ψ:=normalizedBump (d:=d) 1
  let b:=bumpNormConstant d 1
  let K:ℝ≥0:=⟨b,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le⟩
  let R:ℝ:=(d:ℝ)*(L+2)+4
  let U:=closedBall (0:X d) 3
  let f:=fun i:Fin d=>fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)
  let hf:∀i,Measurable (f i):=fun i=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:∀i,Integrable (f i) volume:=fun i=>scalar_directional_integrable hg hgc _
  let good:LatticeIndex d M→Bool:=fun _=>false
  let β:=fun i (j:GridPacketIndex d M k)=>localErrorPacket (hf i) (hI i) hs M k S good j
  let E:=fun i j=>localErrorWitness (hf i) (hI i) hs M k S good j
  let β':=fun i j=>affineDensity c s (β i j)
  let E':∀i j,DensityError (β' i j) (d:ℝ):=fun i j=>affineDensityError hs' (E i j) c
  have hψ:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hLip:LipschitzWith K ψ:=normalizedBump_uniform_lipschitz (by norm_num)
  have hb:0≤ b:=K.coe_nonneg
  have hψB:∀z,|ψ z|≤ b:=fun z=>by simpa [ψ,b,Real.norm_eq_abs] using normalizedBump_uniform_bound (by norm_num:(0:ℝ)<1) z
  have hR:3≤ R:=by unfold R; nlinarith [show 0≤(d:ℝ) from Nat.cast_nonneg _,mul_nonneg (Nat.cast_nonneg d) hL]
  have hψU:Function.support ψ⊆U:=hψ.2.2.2.2.1.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hψS:tsupport ψ⊆closedBall 0 R:=closure_minimal (hψU.trans (closedBall_subset_closedBall hR)) isClosed_closedBall
  have hm:∀i j,Measurable (β' i j):=fun i j=>affineDensity_measurable
    (localErrorPacket_measurable (hf i) (hI i) hs M k S good j) c s
  obtain ⟨T,hT,hTb⟩:=contDiff_derivative_bounded hg hgc
  have hβB:∀i j x,|β' i j x|≤ s*T:=by
    intro i j x
    change |s*β i j (c+s • x)|≤ s*T
    rw [abs_mul,abs_of_pos hs']
    apply mul_le_mul_of_nonneg_left _ hs'.le
    have H:=localErrorPacket_abs_bound (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) j (c+s • x)
    refine H.trans ?_
    unfold f
    rw [←Real.norm_eq_abs]
    refine ((fderiv ℝ g (c+s • x)).le_opNorm (EuclideanSpace.single i 1)).trans ?_
    rw [PiLp.norm_single,norm_one,mul_one]
    exact hTb _
  have hβS:∀i j,Function.support (β' i j)⊆closedBall 0 R:=by
    intro i j x hx
    have hx':c+s • x∈Function.support (β i j):=by
      intro H
      exact hx (by change s*β i j (c+s • x)=0;rw [H,mul_zero])
    have H:=localErrorPacket_receiver_support (hf i) (hI i) hs M k S good c hL hS j _ hx'
    have Hx:∀l:Fin d,|x l|≤ L+2:=by
      intro l
      have H1:=H l
      change |c l+s*x l-c l|≤(L+2)*s at H1
      rw [show c l+s*x l-c l=s*x l by ring,abs_mul,abs_of_pos hs'] at H1
      apply (mul_le_mul_iff_of_pos_left hs').mp
      linarith only [H1]
    rw [mem_closedBall,dist_zero_right]
    refine (euclidean_norm_le_coord_sum x).trans ?_
    refine (sum_le_sum (fun i _=>Hx i)).trans ?_
    simp [R,nsmul_eq_mul]
    ring_nf
    norm_num
  have Hdec:∀x∈U,∀i,fderiv ℝ G x (EuclideanSpace.single i 1)=∑j,β' i j x:=by
    intro x hx i
    have hx':c+s • x∈closedBall c (3*s):=by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs'.le,mul_comm s]
      exact mul_le_mul_of_nonneg_right (by simpa [U] using hx) hs'.le
    have H:=localGrid_packet_identity (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) (c+s • x) (hpart _ hx')
    rw [localPositive_false] at H
    simp only [zero_add] at H
    change fderiv ℝ (normalizedInput c s g) x _=_
    rw [normalizedInput_fderiv hg c x hs',_root_.smul_apply,smul_eq_mul]
    change s*f i (c+s • x)=∑j,s*β i j (c+s • x)
    rw [H,mul_sum]
  have H:=potentialGrid_assembly (normalizedInput_contDiff hg c s) (normalizedInput_compact hgc c hs')
    hLip hψ.2.2.2.1 hψ.2.2.1 hb (by linarith : 0< R) (Nat.cast_nonneg d)
    hψS hψB (convex_closedBall (0:X d) 3) measurableSet_closedBall hψU (closedBall_subset_closedBall hR)
    β' hm hβS (fun _ _=>s*T) (fun _ _=>mul_nonneg hs'.le hT) hβB E' Hdec hd
  refine H.trans_eq ?_
  change (∑i:Fin d,∑j:GridPacketIndex d M k,gridPotentialConstant d L*
      ENNReal.ofReal (errorCost (affineDensityError hs' (E i j) c)))=_
  simp_rw [affineDensityError_cost]
  have he:∀i j,0≤ errorCost (E i j):=fun i j=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hscale:0≤ s*(s^d)⁻¹:=mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))
  have HS:∀i:Fin d,(∑j:GridPacketIndex d M k,ENNReal.ofReal ((s*(s^d)⁻¹)*errorCost (E i j)))=
      ENNReal.ofReal ((s*(s^d)⁻¹)*∑j,errorCost (E i j)):=by
    intro i
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hscale (he i j)),←mul_sum]
  simp_rw [←mul_sum,HS]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hscale (sum_nonneg fun j _=>he i j)),←mul_sum]

end
end R17

end

/-! ## R17.MaximalOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The actual maximal function of a bounded input is globally finite;
no exceptional points need to be introduced in the band comparison. -/
lemma posMax_bounded {f:X d→ℝ} {B:ℝ} (hB:0≤ B) (hf:∀z,f z≤ B)
    (α:ℝ) (x:X d):
    R136.posMax α (fun z=>ENNReal.ofReal (f z)) x≤ ENNReal.ofReal B := by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hr
  · exact (R136.posBallAvg_mono y r (fun z=>ENNReal.ofReal_le_ofReal (hf z))).trans_eq
      (posBallAvg_const _ _ hr.1)
  · exact zero_le

/-- Actual signed average after subtracting a constant, controlled by
the positive aperture maximal function of the local absolute deviation.
The ball is required to lie in the actual geometric receiver U. -/
theorem unitAvg_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α r:ℝ} {x y:X d} (hr:0< r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) :
    |unitAvg g y r-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤ f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤ B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hfi:IntegrableOn g (ball y r) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hI:IntegrableOn (fun z=>g z-c₀) (ball y r) volume:=
    hfi.sub (integrableOn_const measure_ball_lt_top.ne)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have he:unitAvg g y r-c₀=(∫z in ball y r,g z-c₀ ∂volume)/(volume (ball y r)).toReal:=by
    rw [unitAvg_eq_ballAvg g y hr]
    unfold R136.ballAvg
    rw [integral_sub hfi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,Measure.real_def,smul_eq_mul]
    field_simp [hV.ne']
  rw [he,abs_div,abs_of_pos hV]
  have H1:=div_le_div_of_nonneg_right (norm_integral_le_integral_norm (fun z=>g z-c₀)
      (μ:=volume.restrict (ball y r))) hV.le
  simp only [Real.norm_eq_abs] at H1
  refine H1.trans ?_
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

/-- Actual maximizing radius and center lie in the finite band, so the
same local positive maximal function controls the whole signed band. -/
theorem signedBand_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α:ℝ} (hα:0≤α) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJpos:∀r∈J,0< r) (x:X d)
    (hball:∀r∈J,∀y:X d,dist y x≤α*r→ball y r⊆U) :
    |signedBand J α g x-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0< p.1:=hJpos p.1 hp.1
  have hxy:dist (x-p.1 • p.2) x≤α*p.1 := by
    have hv:‖p.2‖≤α:=by simpa using hp.2
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm α]
    exact mul_le_mul_of_nonneg_left hv hr.le
  rw [he,bandValue]
  exact unitAvg_local_abs_le_max hg hUm c₀ hB hb hr hxy (hball p.1 hp.1 _ hxy)

end
end R17

end
