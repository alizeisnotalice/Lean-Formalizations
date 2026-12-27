module

public import R17.LineEnergy
public import R17.BallBandGradient
public import R17.AverageDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import R17.MovingBall
public import Mathlib.Data.Fin.Tuple.Basic

/-! ## R17.BandLineEnergy -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

lemma gradient_norm_eq (f:X d→ℝ) (x:X d) :
    ‖gradient f x‖=‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (X d)).symm.norm_map _

lemma line_hasDerivAt_gradient {f:X d→ℝ} {c w:X d} {t:ℝ}
    (hd:DifferentiableAt ℝ f (c+t • w)):
    HasDerivAt (fun z:ℝ=>f (c+z • w))
      (@inner ℝ _ _ (gradient f (c+t • w)) w) t := by
  have h := (hasDerivAt_id t).smul_const w
  have hp : HasDerivAt (fun z:ℝ=>c+z • w) w t:=by simpa using h.const_add c
  exact hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hp

lemma line_lipschitz {f:X d→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (c w:X d)
    (hw:‖w‖=1) : LipschitzWith K (fun t:ℝ=>f (c+t • w)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h:=hf.dist_le_mul (c+x • w) (c+y • w)
  rw [dist_add_left,show dist (x • w) (y • w)=‖x • w-y • w‖ by exact dist_eq_norm _ _,←sub_smul,norm_smul,Real.norm_eq_abs,hw,mul_one] at h
  simpa [Real.dist_eq] using h

/-- Actual reverse gradient control on a single short ordered section
of the continuum Euclidean-band maximum. The only analytic input left
here is the pointwise drop budget D (source (3.2)); all geometry,
gradient and measure-theoretic line ordering are proved. -/
theorem actual_band_reverse_line {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {α rmin η a b D:ℝ} (hα:0<α) (hr:0< rmin)
    (hJsub:J⊆Ici rmin) (hη:0<η) (hab:a≤ b)
    (hlen:b-a≤2*rmin*α*η) (hD:0≤ D)
    (c w:X d) (hw:‖w‖=1)
    {E:Set ℝ} (hE:MeasurableSet E) (hsub:E⊆Ioc a b)
    (hgrad:∀t∈E,DifferentiableAt ℝ (signedBand J α g) (c+t • w))
    (hneg:∀t∈E,gradient (signedBand J α g) (c+t • w)≠0 ∧
      @inner ℝ _ _ (gradient (signedBand J α g) (c+t • w)) w ≤
        -η*‖gradient (signedBand J α g) (c+t • w)‖)
    (hdrop:∀ t∈E,∀s∈E,t≤ s→
      signedBand J α g (c+t • w)-signedBand J α g (c+s • w)≤ D):
    η*(∫ t in E,‖gradient (signedBand J α g) (c+t • w)‖ ∂volume)≤ D := by
  let G:=signedBand J α g
  let F:ℝ→ℝ:=fun t=>G (c+t • w)
  have hG:=signedBand_lipschitz hg hJ hJn hα.le
  have hF:=line_lipschitz hG c w hw
  have hord : AntitoneOn F E := by
    intro t ht s hs hts
    have hst : 0≤ s-t:=sub_nonneg.mpr hts
    have hst':s-t≤2*rmin*α*η:=by
      have ht':t∈Ioc a b:=hsub ht
      have hs':s∈Ioc a b:=hsub hs
      linarith [ht'.1,hs'.2]
    have H:=band_order_backward hg.continuous hJ hJn rmin hr hJsub hα
      (hgrad s hs).hasGradientAt (hneg s hs).1 hw hη.le hst hst' (hneg s hs).2
    have hEq:c+s • w-(s-t) • w=c+t • w:=by rw [sub_smul];abel
    rw [hEq] at H
    exact H
  by_cases he:E.Nonempty
  · let L:=sInf (F '' E)
    let U:=sSup (F '' E)
    have hbb : BddBelow (F '' E) := (isCompact_Icc.image hF.continuous).bddBelow.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hba : BddAbove (F '' E) := (isCompact_Icc.image hF.continuous).bddAbove.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hL : ∀x∈E,L≤ F x:=fun x hx=>csInf_le hbb ⟨x,hx,rfl⟩
    have hU : ∀x∈E,F x≤ U:=fun x hx=>le_csSup hba ⟨x,hx,rfl⟩
    have hLU : L≤ U:=by obtain ⟨x,hx⟩:=he;exact (hL x hx).trans (hU x hx)
    have hD' : U-L≤ D:=by
      have H : U-D≤ L := by
        apply le_csInf (he.image _)
        rintro f ⟨s,hs,rfl⟩
        have Hs : U≤ F s+D := by
          apply csSup_le (he.image _)
          rintro f ⟨t,ht,rfl⟩
          by_cases hts:t≤ s
          · have hd := hdrop t ht s hs hts
            change F t-F s≤ D at hd;linarith
          · linarith [hord hs ht (le_of_not_ge hts)]
        linarith
      linarith
    have henergy:=ordered_subset_line_energy hF hE hord hL hU hLU hab hsub
    have hGradMeas : Measurable (fun t:ℝ=>gradient G (c+t • w)) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ G).comp (by fun_prop))
    have hGradI : IntegrableOn (fun t:ℝ=>‖gradient G (c+t • w)‖) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        hGradMeas.norm.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (norm_nonneg _),gradient_norm_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hG
    have hDerI : IntegrableOn (fun t=>|deriv F t|) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        ((measurable_deriv F).abs.aestronglyMeasurable)
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (abs_nonneg _),←Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz hF
    have hmono : ∀ t∈E,η*‖gradient G (c+t • w)‖≤|deriv F t| := by
      intro t ht
      have hx:HasDerivAt F (@inner ℝ _ _ (gradient G (c+t • w)) w) t :=
        line_hasDerivAt_gradient (hgrad t ht)
      have hn := (hneg t ht).2
      change @inner ℝ _ _ (gradient G (c+t • w)) w≤-η*‖gradient G (c+t • w)‖ at hn
      have hnp : @inner ℝ _ _ (gradient G (c+t • w)) w≤0 := hn.trans (by nlinarith [mul_nonneg hη.le (norm_nonneg (gradient G (c+t • w)))])
      rw [hx.deriv,abs_of_nonpos hnp]
      linarith only [hn]
    have H := setIntegral_mono_on (hGradI.const_mul η) hDerI hE hmono
    rw [integral_const_mul] at H
    exact H.trans (henergy.trans hD')
  · have hx:E=∅:=not_nonempty_iff_eq_empty.mp he
    rw [hx,setIntegral_empty,mul_zero]
    exact hD

end
end R17

end

/-! ## R17.ActualGradientGrid -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma actualGradient_continuous {g:X d→ℝ} (hg:ContDiff ℝ 1 g):
    Continuous (gradient g) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (X d)).symm.continuous.comp (hg.continuous_fderiv (by norm_num))

lemma actualGradient_compact {g:X d→ℝ} (hg:HasCompactSupport g):
    HasCompactSupport (gradient g) := by
  have H:Function.support (gradient g)⊆Function.support (fderiv ℝ g):=by
    intro y hy
    intro hz
    apply hy
    unfold gradient
    rw [hz,map_zero]
  exact (hg.fderiv (𝕜:=ℝ)).of_isClosed_subset isClosed_closure (closure_mono H)

lemma actualGradient_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g):
    Integrable (gradient g) volume :=
  (actualGradient_continuous hg).integrable_of_hasCompactSupport (actualGradient_compact hgc)

lemma gradient_directional_inner (g:X d→ℝ) (x w:X d):
    (InnerProductSpace.toDual ℝ (X d) w) (gradient g x)=fderiv ℝ g x w := by
  rw [InnerProductSpace.toDual_apply_apply,real_inner_comm,←InnerProductSpace.toDual_apply_apply]
  unfold gradient
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Actual compactly supported gradient fits inside a sufficiently
padded finite box at any prescribed finest positive scale. -/
theorem actualGradient_grid_enclosure {g:X d→ℝ} (hgc:HasCompactSupport g) {s₀:ℝ} (hs:0< s₀):
    ∃M:ℕ,0< M ∧ ∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ) := by
  obtain ⟨R,hR⟩:∃R:ℝ,tsupport (gradient g)⊆closedBall (0:X d) R:=
    (Metric.isBounded_iff_subset_closedBall (0:X d)).mp (actualGradient_compact hgc).isBounded
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (R/s₀))
  have hM0:0< M:=by exact_mod_cast (lt_trans (by norm_num:0<(1:ℝ)) ((le_max_left _ _).trans_lt hM))
  refine ⟨M,hM0,?_⟩
  intro y hy i
  have hn:‖y‖≤ R:=by simpa using hR (subset_tsupport _ hy)
  have h1:|y i|≤‖y‖:=PiLp.norm_apply_le y i
  have h2:R< s₀*(M:ℝ):=by
    have H: R/s₀<(M:ℝ):=(le_max_right _ _).trans_lt hM
    exact (div_lt_iff₀ hs).mp H |>.trans_eq (mul_comm _ _)
  exact h1.trans (hn.trans h2.le)

lemma scalar_directional_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (w:X d):
    Integrable (fun y=>fderiv ℝ g y w) volume:=
  ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hgc.fderiv_apply (𝕜:=ℝ) w)

/-- Literal scalar directional mass of one tensor hat equals the
projection of its actual Bochner vector moment, so the residual sign
is dictated by the genuine grid unit direction. -/
theorem gridScalar_directional_mass {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s:ℝ} (hs:0< s) (p:Fin d→ℤ) (w:X d):
    (∫y,tensorHat s p y*fderiv ℝ g y w ∂volume)=
      (InnerProductSpace.toDual ℝ (X d) w) (gridVector s p (gradient g)) := by
  unfold gridVector
  rw [←ContinuousLinearMap.integral_comp_comm _ (tensorHat_smul_integrable (actualGradient_integrable hg hgc) hs p)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change tensorHat s p y*fderiv ℝ g y w=(InnerProductSpace.toDual ℝ (X d) w) (tensorHat s p y • gradient g y)
  rw [map_smul,smul_eq_mul,gradient_directional_inner]

lemma grid_directional_field_bound (g:X d→ℝ) (w:X d) (hw:‖w‖=1) (y:X d):
    |fderiv ℝ g y w|≤‖gradient g y‖ := by
  rw [←Real.norm_eq_abs,gradient_norm_eq]
  have H:‖fderiv ℝ g y w‖≤‖fderiv ℝ g y‖*‖w‖:=(fderiv ℝ g y).le_opNorm w
  rwa [hw,mul_one] at H

/-- The true gradient's scalar projection inherits the support enclosure
without any assumption on its sign. -/
lemma scalar_directional_box {g:X d→ℝ} {s₀:ℝ} {M:ℕ}
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (w:X d):
    ∀y,fderiv ℝ g y w≠0→ ∀i,|y i|≤ s₀*(M:ℝ) := by
  intro y hy
  apply hbox y
  intro h
  apply hy
  rw [←gradient_directional_inner,h,map_zero]

/-- Actual source directional residual nonnegativity: the local
vector moment is a nonnegative mass times its unit direction, and
the scalar zero-mass cancellation preserves the projected integral. -/
theorem directional_residual_nonnegative {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M:ℕ)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (e w:X d) (k:ℕ) (p:LatticeIndex d M)
    (hdir:0≤@inner ℝ _ _ w (gridDirection e (physicalScale s₀ k) p.1 (gradient g))):
    let hm:=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    let hI:=scalar_directional_integrable hg hgc w
    ∀y,0≤(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k p).val y := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  refine cancellationResidual_sign _ _ _ _ _ ?_
  simp_rw [gridScalar_raw_identity hm hI hs M (scalar_directional_box hbox w) k p]
  rw [gridScalar_directional_mass hg hgc (physicalScale_pos hs k)]
  have H:=gridDirection_vector e (physicalScale s₀ k) p.1 (gradient g)
  rw [←H,map_smul,smul_eq_mul,InnerProductSpace.toDual_apply_apply]
  exact mul_nonneg (gridMass_nonneg _ _ _) hdir

end
end R17

end

/-! ## R17.CancellationPairing -/

@[expose] public section

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Pair a bounded kernel with an actual signed integrable density on its
support. No measure mass or sign of the density is assumed. -/
theorem bounded_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) {S : Set Z} (hs : Function.support β⊆S)
    {M : ℝ} (hM : 0≤ M)
    (hbound : ∀ x∈S, |T x|≤ M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤ M*(∫ x,|β x| ∂μ) := by
  have hu : ∀x, ‖T x*β x‖≤ M*|β x| := by
    intro x
    by_cases hx : β x=0
    · simp [hx]
    · have hxS : x∈S := hs hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound x hxS) (abs_nonneg _)
  have hI : Integrable (fun x=>T x*β x) μ :=
    (hβ.abs.const_mul M).mono' (hT.aestronglyMeasurable.mul hβ.aestronglyMeasurable)
      (Eventually.of_forall (fun x=>hu x))
  refine ⟨hI,?_⟩
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono hI.norm (hβ.abs.const_mul M) hu

/-- Zero-mass cancellation paired against a real kernel having a small
oscillation on the actual support. This is the reusable estimate in §3/§5. -/
theorem zero_mass_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) (hzero : ∫ x,β x ∂μ=0)
    {S : Set Z} (hs : Function.support β⊆S)
    (c M : ℝ) (hM : 0≤ M) (hbound : ∀ x∈S, |T x-c|≤ M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤ M*(∫ x,|β x| ∂μ) := by
  have H := bounded_density_pair (hT.sub measurable_const) hβ hs hM hbound
  have he : (fun x=>T x*β x)=(fun x=>(T x-c)*β x+c*β x) := by
    funext x;ring
  have hI : Integrable (fun x=>T x*β x) μ := by
    rw [he];exact H.1.add (hβ.const_mul c)
  refine ⟨hI,?_⟩
  have hI1 : Integrable (fun x => (T x-c)*β x) μ := H.1.congr (Eventually.of_forall fun x=>by simp only [Pi.sub_apply])
  rw [he,integral_add hI1 (hβ.const_mul c),integral_const_mul,hzero,mul_zero,add_zero]
  simpa [Pi.sub_apply] using H.2

/-- True Hölder cancellation on a support of known diameter, with anchor
inside the actual support. Converts the real size h into sqrt h. -/
theorem sqrt_holder_cancellation
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {T β : Y→ℝ} (hT : Measurable T) (hβ : Integrable β ν)
    (hzero : ∫ x,β x ∂ν=0) {S : Set Y} (hs : Function.support β⊆S)
    (z : S) {L D : ℝ} (hL : 0≤ L) (hD : 0≤ D)
    (hdiam : ∀ x∈S, dist x z≤ D)
    (hholder : ∀ x y, |T x-T y|≤ L*Real.sqrt (dist x y)) :
    |∫ x,T x*β x ∂ν|≤ L*Real.sqrt D*(∫ x,|β x| ∂ν) := by
  have H:=zero_mass_density_pair hT hβ hzero hs (T z) (L*Real.sqrt D)
    (mul_nonneg hL (Real.sqrt_nonneg D)) (by
      intro x hx
      exact (hholder x z).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiam x hx)) hL))
  exact H.2

/-- A nonnegative kernel against a genuine one-sign nonnegative density
makes a nonnegative contribution. -/
theorem positive_density_pair {T σ : Z→ℝ}
    (hT : ∀ x,0≤ T x) (hσ : ∀x,0≤σ x) : 0≤∫ x,T x*σ x ∂μ :=
  integral_nonneg (fun x=>mul_nonneg (hT x) (hσ x))

/-- Finite sum of true scalar error pairings plus a positive density.
This is the exact sign-decomposition algebra after the actual kernel
movement identity and Hölder estimates. -/
theorem finite_error_lower {I : Type*} [Fintype I]
    (T σ : Z→ℝ) (β : I→Z→ℝ) (hT : ∀x,0≤ T x) (hσ : ∀x,0≤σ x)
    (hσI : Integrable (fun x=>T x*σ x) μ)
    (hβI : ∀i,Integrable (fun x=>T x*β i x) μ)
    (cost : I→ℝ) (hcost : ∀i, |∫ x,T x*β i x ∂μ|≤ cost i) :
    -(∑ i,cost i) ≤ ∫ x,T x*(σ x+∑ i,β i x) ∂μ := by
  have hsum : Integrable (fun x=> ∑ i,T x*β i x) μ :=
    integrable_finsetSum _ (fun i _=>hβI i)
  simp_rw [mul_add, Finset.mul_sum]
  rw [integral_add hσI hsum,integral_finsetSum _ (fun i _=>hβI i)]
  have hp:=positive_density_pair (μ:=μ) hT hσ
  have he : (∑ i,-cost i)≤∑ i,∫ x,T x*β i x ∂μ := by
    apply Finset.sum_le_sum
    intro i hi
    exact (neg_le_neg (hcost i)).trans (neg_abs_le _)
  rw [Finset.sum_neg_distrib] at he
  linarith

end
end R17

end

/-! ## R17.DropBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {d:ℕ}

structure DensityError (β:X d→ℝ) (D:ℝ) where
  integrable : Integrable β volume
  scale : ℝ
  scale_pos : 0< scale
  scale_le : scale≤1
  anchor : X d
  support_diameter : ∀x∈Function.support β,dist x anchor≤ D*scale
  zero_mass : scale<1 → ∫x,β x ∂volume=0

def errorCost {β:X d→ℝ} {D:ℝ} (E:DensityError β D):ℝ :=
  Real.sqrt E.scale*(∫x,|β x| ∂volume)

/-- True error pairing against a real bounded Hölder kernel. The
scale-one errors pay the size bound, and all smaller errors use their
actual zero integral. -/
theorem density_error_cost {T β:X d→ℝ} {D L B:ℝ}
    (E:DensityError β D) (hD:0≤ D) (hL:0≤ L) (hB:0≤ B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤ B)
    (hhold:∀x y,|T x-T y|≤ L*Real.sqrt (dist x y)) :
    Integrable (fun x=>T x*β x) volume ∧
      |∫x,T x*β x ∂volume|≤ max B (L*Real.sqrt D)*errorCost E := by
  have hI:=bounded_density_pair hTm E.integrable (S:=Set.univ)
    (fun _ _=>mem_univ _) hB (fun x _=>hsize x)
  refine ⟨hI.1,?_⟩
  have hmass:0≤∫x,|β x| ∂volume:=integral_nonneg fun _=>abs_nonneg _
  by_cases hh:E.scale<1
  · let S:=insert E.anchor (Function.support β)
    have hdist : ∀x∈S, dist x (E.anchor)≤ D*E.scale := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl|hx
      · rw [dist_self]
        exact mul_nonneg hD E.scale_pos.le
      · exact E.support_diameter x hx
    have H:=sqrt_holder_cancellation hTm E.integrable (E.zero_mass hh)
      (S:=S) (subset_insert _ _) ⟨E.anchor,mem_insert _ _⟩ hL
      (mul_nonneg hD E.scale_pos.le) hdist hhold
    rw [Real.sqrt_mul hD] at H
    unfold errorCost
    exact H.trans (by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right B (L*Real.sqrt D))
        (mul_nonneg (Real.sqrt_nonneg E.scale) hmass)])
  · have he:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt hh)
    refine hI.2.trans ?_
    unfold errorCost
    rw [he,Real.sqrt_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hmass

/-- Receiver within a genuine local domain: outside Ω the swept kernel
vanishes, so the decomposition is needed only on Ω. In particular no
false global-gradient decomposition is introduced. -/
theorem local_density_error_lower {ι:Type*} [Fintype ι]
    {T σ H:X d→ℝ} (β:ι→X d→ℝ) {D L B:ℝ}
    (E:∀i,DensityError (β i) D) (hD:0≤ D) (hL:0≤ L) (hB:0≤ B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤ B)
    (hhold:∀x y,|T x-T y|≤ L*Real.sqrt (dist x y))
    (hTn:∀x,0≤ T x) (hσn:∀x,0≤σ x) (hσ:Integrable σ volume)
    {Ω:Set (X d)} (hTs:Function.support T⊆Ω)
    (hdec:∀x∈Ω,H x=σ x+∑i,β i x):
    -(max B (L*Real.sqrt D)*∑ i,errorCost (E i))≤∫ x,H x*T x ∂volume := by
  have hIσ:Integrable (fun x=>T x*σ x) volume :=
    (bounded_density_pair hTm hσ (S:=Set.univ) (fun _ _=>mem_univ _) hB
      (fun x _=>hsize x)).1
  have hE i:=density_error_cost (E i) hD hL hB hTm hsize hhold
  have Hmain := finite_error_lower T σ β hTn hσn hIσ (fun i=>(hE i).1)
    (fun i=>max B (L*Real.sqrt D)*errorCost (E i)) (fun i=>(hE i).2)
  rw [←mul_sum] at Hmain
  refine Hmain.trans_eq ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change T x*(σ x+∑ i,β i x)=H x*T x
  by_cases hx:x∈Ω
  · rw [hdec x hx,mul_comm]
  · have hT0 : T x=0 := not_not.mp (fun hn=>hx (hTs hn))
    simp [hT0]

end
end R17

end

/-! ## R17.TotalErrorCharge -/

@[expose] public section

namespace R17
open Real Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I:Type*} [Fintype I] [DecidableEq I]

def reverseScaleTail (r:ℝ) (E:ℕ→ℝ) (k:ℕ):ℝ :=
    ∑l∈range (k+1),r^(k-l)*E l

lemma reverseScaleTail_succ (r:ℝ) (E:ℕ→ℝ) (k:ℕ):
    reverseScaleTail r E (k+1)=r*reverseScaleTail r E k+E (k+1) := by
  unfold reverseScaleTail
  rw [sum_range_succ,mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro l hl
  have h:l≤ k:=by simpa only [mem_range,Nat.lt_succ_iff] using hl
  rw [show k+1-l=k-l+1 by omega,pow_succ]
  ring

theorem reverseScaleTail_nonneg {r:ℝ} (hr:0≤ r) {E:ℕ→ℝ} (hE:∀k,0≤ E k) (k:ℕ):
    0≤ reverseScaleTail r E k := sum_nonneg fun l _=>mul_nonneg (pow_nonneg hr _) (hE l)

/-- Exact geometric Hardy cost by a receiver recurrence; no rearrangement
of an infinite series or unbounded depth factor. -/
theorem reverseScaleTail_sum {r:ℝ} (hr:0≤ r) (hr':r<1) (E:ℕ→ℝ) (hE:∀k,0≤ E k):
    ∀N,(∑k∈range (N+1),reverseScaleTail r E k)≤(1-r)⁻¹*∑k∈range (N+1),E k := by
  have htel:∀N,(1-r)*(∑k∈range (N+1),reverseScaleTail r E k)+r*reverseScaleTail r E N=
      ∑k∈range (N+1),E k := by
    intro N
    induction N with
    | zero =>
      simp [reverseScaleTail]
      ring
    | succ N ih =>
      rw [sum_range_succ (f:=reverseScaleTail r E),sum_range_succ (f:=E),reverseScaleTail_succ]
      nlinarith [ih]
  intro N
  have H: (1-r)*(∑k∈range (N+1),reverseScaleTail r E k)≤∑k∈range (N+1),E k:=by
    linarith [htel N,mul_nonneg hr (reverseScaleTail_nonneg hr hE N)]
  have hpos:0<1-r:=by linarith
  have H':(∑k∈range (N+1),reverseScaleTail r E k)≤(∑k∈range (N+1),E k)/(1-r):=
    (le_div_iff₀ hpos).2 (by rw [mul_comm];exact H)
  simpa only [div_eq_mul_inv,mul_comm] using H'

/-- Source D_p charges, expressed in reverse level order. W describes
the actual neighbour incidence (possibly a bounded nonnegative
majorant); C is its true column overlap. -/
def finiteErrorCharge (r:ℝ) (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (k:ℕ) (p:I):ℝ :=
    ∑q,W k p q*(∑l∈range (k+1),r^(k-l)*∑z,composedCoeff w k l q z*E l z)

theorem finiteErrorCharge_level {r C:ℝ} (hr:0≤ r) (hC:0≤ C)
    (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (hW:∀k p q,0≤ W k p q) (hWcol:∀k q,∑p,W k p q≤ C)
    (hw:∀k p q,0≤ w k p q) (hcol:∀k q,∑p,w k p q=1) (hE:∀k p,0≤ E k p) (k:ℕ):
    (∑p,finiteErrorCharge r W w E k p)≤
      C*reverseScaleTail r (fun l=>∑z,E l z) k := by
  let U:=fun q=>∑l∈range (k+1),r^(k-l)*∑z,composedCoeff w k l q z*E l z
  have hU:∀q,0≤ U q:=fun q=>sum_nonneg fun l _=>mul_nonneg (pow_nonneg hr _) (sum_nonneg
    fun z _=>mul_nonneg (composedCoeff_nonneg w hw _ _ _ _) (hE l z))
  unfold finiteErrorCharge
  change (∑p,∑q,W k p q*U q)≤_
  rw [sum_comm]
  simp_rw [←sum_mul]
  refine (sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hWcol k q) (hU q))).trans_eq ?_
  rw [←mul_sum]
  congr 1
  unfold U reverseScaleTail
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [←mul_sum,sum_comm]
  simp_rw [←sum_mul,composedCoeff_column w hcol k l (by simpa only [mem_range,Nat.lt_succ_iff] using hl),one_mul]

/-- Full global D_p total variation estimate for the actual composed
coefficients and uniformly bounded local overlap. The geometric factor
is (1-r)^-1, independent of the number of levels. -/
theorem finiteErrorCharge_total {r C:ℝ} (hr:0≤ r) (hr':r<1) (hC:0≤ C)
    (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (hW:∀k p q,0≤ W k p q) (hWcol:∀k q,∑p,W k p q≤ C)
    (hw:∀k p q,0≤ w k p q) (hcol:∀k q,∑p,w k p q=1) (hE:∀k p,0≤ E k p) (N:ℕ):
    (∑k∈range (N+1),∑p,finiteErrorCharge r W w E k p)≤
      C*(1-r)⁻¹*(∑l∈range (N+1),∑z,E l z) := by
  refine (sum_le_sum (fun k _=>finiteErrorCharge_level hr hC W w E hW hWcol hw hcol hE k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (reverseScaleTail_sum hr hr' (fun l=>∑z,E l z)
    (fun _=>sum_nonneg fun z _=>hE _ z) N) hC

end
end R17

end

/-! ## R17.GridErrorPackets -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma tensorHat_radius_bound {s:ℝ} (hs:0< s) {p:Fin d→ℤ} {y:X d}
    (hy:y∈Function.support (tensorHat s p)):
    dist y (gridCenter s p)≤(d:ℝ)*s := by
  rw [dist_eq_norm]
  let v:=y-gridCenter s p
  change ‖v‖≤_
  have he:(∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v := by
    ext j
    change EuclideanSpace.proj j (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑ i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · simp
  rw [←he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,EuclideanSpace.single, PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one]
  have H:∀i,|v i|≤ s:=fun i=>(tensorHat_support_coordinate hs hy i).le
  refine (sum_le_sum (fun i _=>H i)).trans_eq ?_
  simp [nsmul_eq_mul]

abbrev GridPacketIndex (d M k:ℕ):=LatticeIndex d M⊕(LatticeIndex d M×Fin (k+1)×LatticeIndex d M)

/-- True finite local split into positive remainders and all remaining
error packets. Ordinary bad remainders have scale one, while the
finer packets inherit the original zero-mass cancellation and their
actual support radius. -/
def localPositiveDensity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (y:X d):ℝ :=
  ∑q∈S.filter (fun q=>good q), (cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y

def localErrorPacket {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k) (y:X d):ℝ :=
  match i with
  | Sum.inl q=> if q∈S ∧ good q=false then (cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities hf hI hs M) k q).val y else 0
  | Sum.inr t=> if t.1∈S then
      composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M)
        t.2.1.val t.2.2).val y else 0

lemma localPositive_integrable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool):
    Integrable (localPositiveDensity hf hI hs M k S good) volume :=
  integrable_finsetSum _ (fun q _=>(cancellationResidual volume _ _ k q).integrable_val)

lemma localPositive_nonneg {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool)
    (hg:∀q∈S,good q=true→ ∀y,0≤(cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities hf hI hs M) k q).val y):
    ∀y,0≤ localPositiveDensity hf hI hs M k S good y:=by
  intro y
  apply sum_nonneg
  intro q hq
  exact hg q (mem_filter.mp hq).1 (mem_filter.mp hq).2 y

lemma localError_integrable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k):
    Integrable (localErrorPacket hf hI hs M k S good i) volume:=by
  cases i with
  | inl q =>
    by_cases h:q∈S ∧ good q=false
    · change Integrable (fun y=>if q∈S ∧ good q=false then
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0) volume
      simp_rw [if_pos h]
      exact (cancellationResidual volume _ _ k q).integrable_val
    · change Integrable (fun y=>if q∈S ∧ good q=false then
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0) volume
      simp_rw [if_neg h]
      exact integrable_zero _ _ _
  | inr t =>
    by_cases h:t.1∈S
    · change Integrable (fun y=>if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0) volume
      simp_rw [if_pos h]
      exact (cancellationError volume _ _ t.2.1.val t.2.2).integrable_val.const_mul _
    · change Integrable (fun y=>if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0) volume
      simp_rw [if_neg h]
      exact integrable_zero _ _ _

/-- The exact source local scalar decomposition when the chosen local
hat partition sums to one. The finite index is literally a disjoint
sum of bad residual cells and finer descendant cells. -/
theorem localGrid_packet_identity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (y:X d) (hpart:∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1):
    f y=localPositiveDensity hf hI hs M k S good y+
      ∑i:GridPacketIndex d M k,localErrorPacket hf hI hs M k S good i y:=by
  let ρ:=fun q:LatticeIndex d M=>(cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y
  let β:=fun (l:ℕ) (q:LatticeIndex d M)=>(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) l q).val y
  let C:=composedCoeff (@actualGridWeight d s₀ M)
  have H:∀q:LatticeIndex d M,tensorHat (physicalScale s₀ k) q.1 y*f y=
      ρ q+∑l∈range (k+1),∑z,C k l q z*β l z:=by
    intro q
    rw [←gridScalar_raw_identity hf hI hs M hbox k q y]
    exact full_cancellation_expansion volume _ _ k q y
  have Hsum: (∑q∈S,tensorHat (physicalScale s₀ k) q.1 y*f y)=
      (∑q∈S,ρ q)+∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z:=by
    simp_rw [H]
    rw [sum_add_distrib]
  rw [←sum_mul,hpart,one_mul] at Hsum
  rw [Hsum,Fintype.sum_sum_type]
  unfold localPositiveDensity localErrorPacket
  change (∑q∈S,ρ q)+∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z =
    (∑q∈S.filter (fun q=>good q),ρ q)+
      ((∑q,if q∈S ∧ good q=false then ρ q else 0)+
       ∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0)
  have Hρ:(∑q∈S,ρ q)=(∑q∈S.filter (fun q=>good q),ρ q)+
      ∑q,if q∈S ∧ good q=false then ρ q else 0:=by
    rw [sum_filter_add_sum_filter_not (s:=S) (p:=fun q=>good q) (f:=ρ) |>.symm]
    congr 1
    rw [sum_filter]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    cases h:good q <;> simp [h,hq]
  have Hβ:(∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z)=
      ∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0:=by
    rw [Fintype.sum_prod_type]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    rw [Fintype.sum_prod_type]
    simp only [if_pos hq]
    exact (Fin.sum_univ_eq_sum_range (fun l:ℕ=>∑z,C k l q z*β l z) (n:=k+1)).symm
  rw [Hρ,Hβ]
  ring

end
end R17

end

/-! ## R17.GridNeighborhood -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def gridNeighborhood {M:ℕ} (L:ℕ) (p:LatticeIndex d M):Finset (LatticeIndex d M) :=
    univ.filter (fun q=>coordNeighbor L p.1 q.1)

lemma gridNeighborhood_self {M:ℕ} (L:ℕ) (p:LatticeIndex d M):p∈gridNeighborhood L p:=by
  simp [gridNeighborhood,coordNeighbor_refl]

lemma gridNeighborhood_symm {M:ℕ} (L:ℕ) (p q:LatticeIndex d M):
    q∈gridNeighborhood L p↔p∈gridNeighborhood L q:=by
  simp only [gridNeighborhood,mem_filter,Finset.mem_univ,true_and]
  exact ⟨coordNeighbor_symm,coordNeighbor_symm⟩

/-- Actual grid-neighbour multiplicity depends only on the coordinate
radius L and the ambient dimension, not on the padded spatial box. -/
theorem gridNeighborhood_card {M:ℕ} (L:ℕ) (p:LatticeIndex d M):
    (gridNeighborhood L p).card≤(2*L+1)^d := by
  let S:=gridNeighborhood L p
  let F:S→Fin d→Fin (2*L+1):=fun q i=>⟨(q.1.1 i-p.1 i+(L:ℤ)).toNat,by
    have H:coordNeighbor L p.1 q.1.1:=(mem_filter.mp q.2).2
    have Hi:=abs_le.mp (H i)
    omega⟩
  have hF:Function.Injective F:=by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have H1:coordNeighbor L p.1 a.1.1:=(mem_filter.mp a.2).2
    have H2:coordNeighbor L p.1 b.1.1:=(mem_filter.mp b.2).2
    have h1:=abs_le.mp (H1 i)
    have h2:=abs_le.mp (H2 i)
    have HH:=congrArg Fin.val (congrFun h i)
    change (a.1.1 i-p.1 i+(L:ℤ)).toNat=(b.1.1 i-p.1 i+(L:ℤ)).toNat at HH
    omega
  have H:=Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using H

/-- Genuine local partition around a finite grid point. If x is in the
interior of the padded cube and within relative distance R of p, every
nonzero hat is from its integer L-neighbourhood for L≥ R+1. -/
theorem gridNeighborhood_partition {s R:ℝ} (hs:0< s) {M L:ℕ}
    {p:LatticeIndex d M} {x:X d} (hx:∀i,|x i|< s*(M:ℝ))
    (hR:‖x-gridCenter s p.1‖≤ s*R) (hL:R+1≤(L:ℝ)):
    (∑q∈gridNeighborhood L p,tensorHat s q.1 x)=1:=by
  have H : (∑q:LatticeIndex d M,tensorHat s q.1 x)=1:=by
    change (∑q∈(gridBox d M).attach,tensorHat s q.1 x)=1
    rw [sum_attach (gridBox d M) (fun q=>tensorHat s q x)]
    exact gridBox_partition_interior hs hx
  have hactive:∀q:LatticeIndex d M,tensorHat s q.1 x≠0→ q∈gridNeighborhood L p:=by
    intro q hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i
    have h1:=tensorHat_support_coordinate hs hq i
    have h2:|x i-s*(p.1 i:ℝ)|≤ s*R:=(show |(x-gridCenter s p.1) i|≤‖x-gridCenter s p.1‖ from
      by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x-gridCenter s p.1) i)).trans hR
    have H:=abs_sub (x i-s*(q.1 i:ℝ)) (x i-s*(p.1 i:ℝ))
    rw [show x i-s*(q.1 i:ℝ)-(x i-s*(p.1 i:ℝ))=s*((p.1 i:ℝ)-(q.1 i:ℝ)) by ring,
      abs_mul,abs_of_pos hs] at H
    have H':s*|(p.1 i:ℝ)-(q.1 i:ℝ)|≤ s*(L:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hL hs.le]
    have HH:|(p.1 i:ℝ)-(q.1 i:ℝ)|≤(L:ℝ):=(mul_le_mul_iff_of_pos_left hs).mp H'
    exact_mod_cast HH
  rw [←H]
  apply sum_subset (subset_univ _)
  intro q _ hq
  exact not_not.mp (fun hh=>hq (hactive q hh))

/-- Choose maximum mass in the exact neighbour set (ties are arbitrary
but fixed). Every candidate within the prescribed radius has no larger
mass than the selected actual grid point. -/
def maxMassNeighbor {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p:LatticeIndex d M):LatticeIndex d M :=
  Classical.choose ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)

lemma maxMassNeighbor_mem {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p:LatticeIndex d M):
    maxMassNeighbor L a p∈gridNeighborhood L p:=
  (Classical.choose_spec ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)).1
lemma maxMassNeighbor_ge {M:ℕ} (L:ℕ) (a:LatticeIndex d M→ℝ) (p q:LatticeIndex d M)
    (hq:q∈gridNeighborhood L p):a q≤ a (maxMassNeighbor L a p):=
  (Classical.choose_spec ((gridNeighborhood L p).exists_max_image a ⟨p,gridNeighborhood_self L p⟩)).2 q hq

/-- Source 80+128=208 coarse spatial comparison, with actual maximizing
choice rather than an assumed arbitrary high-mass reference. -/
theorem nearMaxMass_208 {M:ℕ} (a:LatticeIndex d M→ℝ) {q z:LatticeIndex d M}
    (hz:z∈gridNeighborhood 80 q):
    let w:=maxMassNeighbor 128 a z
    coordNeighbor 208 q.1 w.1∧a q≤ a w := by
  let w:=maxMassNeighbor 128 a z
  have hqz:coordNeighbor 80 q.1 z.1:=(mem_filter.mp hz).2
  have hzw:coordNeighbor 128 z.1 w.1:=(mem_filter.mp (maxMassNeighbor_mem 128 a z)).2
  refine ⟨coordNeighbor_trans hqz hzw,?_⟩
  apply maxMassNeighbor_ge
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i
  have H:=coordNeighbor_symm hqz i
  exact H.trans (by norm_num)

end
end R17

end

/-! ## R17.GridMassDefect -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Exact actual vector-moment composition across arbitrary levels. -/
theorem gridVector_composed {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    ∀k l,l≤ k→ ∀p:LatticeIndex d M,
      gridVector (physicalScale s₀ k) p.1 v =
        ∑q:LatticeIndex d M,composedCoeff (actualGridWeight s₀ M) k l p q •
          gridVector (physicalScale s₀ l) q.1 v := by
  intro k
  induction k with
  | zero =>
    intro l hl p
    have he:l=0:=by omega
    subst l
    simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
    simp
  | succ k ih =>
    intro l hl p
    by_cases h:l=k+1
    · subst l
      simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
      simp
    · have hle:l≤ k:=by omega
      rw [actual_gridVector_refine hv hs hbox k p]
      simp_rw [ih l hle,composedCoeff_succ hle,smul_sum,Finset.sum_smul,smul_smul]
      rw [sum_comm]

def totalGridMass (s₀:ℝ) (M k:ℕ) (v:X d→X d):ℝ :=
  ∑p:LatticeIndex d M,gridMass (physicalScale s₀ k) p.1 v

theorem totalGridMass_mono {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hM:0< M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ):
    totalGridMass s₀ M (k+1) v≤ totalGridMass s₀ M k v := by
  unfold totalGridMass
  have H (p:LatticeIndex d M):gridMass (physicalScale s₀ (k+1)) p.1 v≤
      ∑q:LatticeIndex d M,actualGridWeight s₀ M k p q*gridMass (physicalScale s₀ k) q.1 v := by
    unfold gridMass
    rw [actual_gridVector_refine hv hs hbox k p]
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro q _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤ actualGridWeight s₀ M k p q from interpolationCoeff_nonneg _ _ _)]
  exact (sum_le_sum fun p _=>H p).trans_eq (sum_refinement_columns _ _ (actualGridWeight_columns hs hM k))

lemma totalGridMass_nonneg (s₀:ℝ) (M k:ℕ) (v:X d→X d):
    0≤ totalGridMass s₀ M k v:=sum_nonneg fun p _=>gridMass_nonneg _ _ _

/-- True preferred angular direction at each literal grid cell, found
by taking its exact maximum-mass 128-neighbour. -/
def preferredDirection {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (z:LatticeIndex d M):X d:=θ (maxMassNeighbor 128 a z)

def worstAngularChoice {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):LatticeIndex d M :=
  Classical.choose ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)

def spatialDefect {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):ℝ:=
  ‖preferredDirection a θ (worstAngularChoice a θ q)-θ q‖^2

lemma worstAngularChoice_mem {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):worstAngularChoice a θ q∈gridNeighborhood 80 q:=
  (Classical.choose_spec ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)).1

lemma spatialDefect_dominates {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    {q z:LatticeIndex d M} (hz:z∈gridNeighborhood 80 q):
    ‖preferredDirection a θ z-θ q‖^2≤ spatialDefect a θ q:=
  (Classical.choose_spec ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)).2 z hz

lemma spatialDefect_nonneg {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):0≤ spatialDefect a θ q:=sq_nonneg _

lemma spatialDefect_le_four {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (hu:∀q,‖θ q‖=1) (q:LatticeIndex d M):spatialDefect a θ q≤4 := by
  unfold spatialDefect preferredDirection
  have H:=norm_sub_le (θ (maxMassNeighbor 128 a (worstAngularChoice a θ q))) (θ q)
  rw [hu,hu] at H
  have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
  norm_num at H2
  exact H2

def gridAngularDefect (e:X d) (s₀:ℝ) (M k:ℕ) (v:X d→X d) (q:LatticeIndex d M):ℝ :=
    spatialDefect (fun p=>gridMass (physicalScale s₀ k) p.1 v)
      (fun p=>gridDirection e (physicalScale s₀ k) p.1 v) q

lemma physicalScale_eleven (s₀:ℝ) (k:ℕ):
    physicalScale s₀ (k+11)=2048*physicalScale s₀ k:=by
  unfold physicalScale
  rw [pow_add]
  norm_num
  ring

/-- Actual source §4.2 spatial angular charge, paid by the *genuine*
difference of the geometric grid mass at two levels eleven apart.
All neighbour maximizations, actual interpolation, and multiplicity
are taken on the fixed finite padded lattice. -/
theorem gridAngularDefect_paid {v:X d→X d} (hv:Integrable v volume)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hM:0< M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ):
    (∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*gridAngularDefect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*(totalGridMass s₀ M k v-totalGridMass s₀ M (k+11) v) := by
  let a:=fun q:LatticeIndex d M=>gridMass (physicalScale s₀ k) q.1 v
  let θ:=fun q:LatticeIndex d M=>gridDirection e (physicalScale s₀ k) q.1 v
  let A:=fun p:LatticeIndex d M=>gridMass (physicalScale s₀ (k+11)) p.1 v
  let θp:=fun p:LatticeIndex d M=>gridDirection e (physicalScale s₀ (k+11)) p.1 v
  let w:LatticeIndex d M→LatticeIndex d M→ℝ:=fun p q=>composedCoeff (actualGridWeight s₀ M) (k+11) k p q
  let W:LatticeIndex d M→LatticeIndex d M:=fun q=>maxMassNeighbor 128 a (worstAngularChoice a θ q)
  have hvect:∀p,(∑q,(w p q*a q) • θ q)=A p • θp p := by
    intro p
    unfold a θ A θp
    simp_rw [mul_smul,gridDirection_vector]
    exact (gridVector_composed hv hs hbox (k+11) k (by omega) p).symm
  have hW:∀q,coordNeighbor 208 q.1 (W q).1 ∧ a q≤ a (W q):=fun q=>
    nearMaxMass_208 a (worstAngularChoice_mem a θ q)
  have hlower(q z:LatticeIndex d M)(hn:coordNeighbor 208 q.1 z.1):
      (1/3:ℝ)^d≤ w (nearest11Index q) z:=by
    unfold w
    rw [actualGrid_composedCoeff hs M (k+11) k (by omega),physicalScale_eleven,mul_comm (2048:ℝ)]
    exact neighbor208_coarse_hat_lower hn (physicalScale_pos hs k)
  have H:=spatial_direction_charge w a θ A θp nearest11Index W (2048^d:ℕ)
    (c:=(1/3:ℝ)^d) (by positivity)
    (fun p q=>composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
    (fun q=>gridMass_nonneg _ _ _)
    (fun q=>gridDirection_unit e he _ _ _) (fun p=>gridDirection_unit e he _ _ _) hvect
    (composedCoeff_column _ (actualGridWeight_columns hs hM) _ _ (by omega))
    (fun q=>(hW q).2) (fun q=>hlower q q (coordNeighbor_refl 208 _)) (fun q=>hlower q _ (hW q).1)
    nearest11_fiber_card
  simpa only [Nat.cast_pow,Nat.cast_ofNat,gridAngularDefect,spatialDefect,preferredDirection,totalGridMass,
    a,θ,A,θp,W] using H

end
end R17

end

/-! ## R17.StoppedForest -/

@[expose] public section

namespace R17
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stoppedEdgeWeight (parent:I→Option I) (p q:I):ℝ :=
  if parent q=some p then 1 else 0

/-- A stopped forest never duplicates a child's mass because every actual
nonroot node has exactly one declared parent. The total weighted child
mass minus internal mass is exactly terminal mass minus root mass. -/
theorem stoppedForest_mass_telescope (parent:I→Option I) (P:Finset I) (a:I→ℝ)
    (hp:∀p q,parent q=some p→p∈P):
    (∑ p∈P,((∑ q,stoppedEdgeWeight parent p q*a q)-a p)) =
      (∑ q∈univ\P,a q)-(∑ q∈univ.filter (fun q=>parent q=none),a q) := by
  rw [sum_sub_distrib,sum_comm]
  have Hchild :
      (∑ q,∑ p∈P,stoppedEdgeWeight parent p q*a q)=
        ∑ q∈univ.filter (fun q=>parent q≠none),a q := by
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    cases h:parent q with
    | none => simp [stoppedEdgeWeight,h]
    | some p =>
      simp_rw [stoppedEdgeWeight,h,Option.some.injEq,ite_mul,one_mul,zero_mul]
      rw [sum_ite_eq,if_pos (hp p q h)]
      simp
  rw [Hchild]
  have hRoot :
    (∑ q∈univ.filter (fun q=>parent q≠none),a q)+
      (∑ q∈univ.filter (fun q=>parent q=none),a q) = ∑ q,a q := by
    rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun q=>parent q=none) (f:=a),add_comm]
  have hLeaf :
    (∑ q∈univ\P,a q)+(∑q∈P,a q)=∑q,a q :=
      sum_sdiff (subset_univ P)
  linarith

/-- The exact squared-angle stopping cost for an arbitrary finite forest
of actual stopped nodes. Vector conservation is the only hypothesis:
ties/terminal leaves are allowed, and no scalar mass conservation is
assumed. This supplies the telescope in the marked-path proof of §4. -/
theorem stoppedForest_mark_charge (parent:I→Option I) (P M:Finset I)
    (a:I→ℝ) (θ:I→E) (ha:∀i,0≤ a i) (hunit:∀i,‖θ i‖=1)
    (hp:∀p q,parent q=some p→p∈P)
    (hvec:∀p∈P,(∑q,(stoppedEdgeWeight parent p q*a q) • θ q)=a p • θ p)
    {ε:ℝ} (he:0<ε)
    (hmarked:∀q∈M,∃p,parent q=some p ∧ ε≤‖θ q-θ p‖) :
    (ε^2/2)*(∑ q∈M,a q)≤∑ q∈univ\P,a q := by
  have hdef (p:I) (hp':p∈P) :
    (∑ q,stoppedEdgeWeight parent p q*a q)-a p=
      (1/2:ℝ)*∑q,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 :=
    refinement_defect (stoppedEdgeWeight parent p) a θ (a p) (θ p) hunit (hunit p) (hvec p hp')
  have htotal:=stoppedForest_mass_telescope parent P a hp
  have H :
      (1/2:ℝ)*(∑ q,∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2) =
      (∑q∈univ\P,a q)-(∑q∈univ.filter (fun q=>parent q=none),a q) := by
    rw [sum_comm,mul_sum]
    refine (sum_congr rfl (fun p hp' => (hdef p hp').symm)).trans htotal
  have hweight (p q:I):0≤ stoppedEdgeWeight parent p q:=by unfold stoppedEdgeWeight;split_ifs <;> norm_num
  have hsumnon (q:I):0≤∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 :=
    sum_nonneg (fun p _=>mul_nonneg (mul_nonneg (hweight p q) (ha q)) (sq_nonneg _))
  have hq (q:I) (hq:q∈M): ε^2*a q≤∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 := by
    obtain ⟨p,hqp,hθ⟩:=hmarked q hq
    have hpp := hp p q hqp
    have Hsingle:=single_le_sum (fun p _=>mul_nonneg
      (mul_nonneg (hweight p q) (ha q)) (sq_nonneg ‖θ q-θ p‖)) hpp
    have hf : stoppedEdgeWeight parent p q=1:=by simp [stoppedEdgeWeight,hqp]
    rw [hf,one_mul] at Hsingle
    exact (show ε^2*a q≤ a q*‖θ q-θ p‖^2 from by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hθ 2) (ha q)).trans Hsingle
  have HS: ε^2*(∑q∈M,a q)≤∑q,∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 := by
    rw [mul_sum]
    exact (sum_le_sum (fun q hq'=>hq q hq')).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun q _ _=>hsumnon q))
  have hRootnon :0≤∑q∈univ.filter (fun q=>parent q=none),a q:=
    sum_nonneg (fun q _=>ha q)
  linarith

end
end R17

end

/-! ## R17.BirthFlow -/

@[expose] public section

namespace R17
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I:Type*} [Fintype I] [DecidableEq I]

def childTotal (parent:I→Option I) (a:I→ℝ) (p:I):ℝ:=
    ∑ q,stoppedEdgeWeight parent p q*a q

def retainedTransition (parent:I→Option I) (a:I→ℝ) (p q:I):ℝ:=
  if parent q=some p then a q/(childTotal parent a p) else 0

def birthMass (parent:I→Option I) (a:I→ℝ) (q:I):ℝ:=
  a q-∑ p,a p*retainedTransition parent a p q

lemma childTotal_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤ a i) (p:I):
    0≤ childTotal parent a p :=
  sum_nonneg fun q _=>mul_nonneg (by unfold stoppedEdgeWeight;split_ifs <;> norm_num) (ha q)

lemma retainedTransition_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤ a i) (p q:I) :
    0≤ retainedTransition parent a p q := by
  unfold retainedTransition
  split_ifs
  · exact div_nonneg (ha q) (childTotal_nonneg parent ha p)
  · exact le_rfl

lemma retainedTransition_formula (parent:I→Option I) (a:I→ℝ) (p q:I) :
    retainedTransition parent a p q=stoppedEdgeWeight parent p q*a q/(childTotal parent a p) := by
  unfold retainedTransition stoppedEdgeWeight
  split_ifs <;> simp

/-- A true finite proportionally-distributed row either sums to one, or
has zero child mass and thus zero row. A positive parent can never be a
zero row under the genuine scalar mass-growth hypothesis. -/
theorem retainedTransition_mass (parent:I→Option I) (a:I→ℝ) (p:I):
    ∑q,retainedTransition parent a p q =
      if childTotal parent a p=0 then 0 else 1 := by
  simp_rw [retainedTransition_formula]
  rw [←sum_div,←childTotal]
  split_ifs with h
  · simp [h]
  · exact div_self h

lemma incoming_retained_unique (parent:I→Option I) (a u:I→ℝ) (q:I):
    (∑p,u p*retainedTransition parent a p q)=
      match parent q with
      | none=>0
      | some p=>u p*(a q/childTotal parent a p) := by
  cases h:parent q with
  | none => simp [retainedTransition,h]
  | some p =>
    simp_rw [retainedTransition,h,Option.some.injEq,mul_ite,mul_zero]
    rw [sum_ite_eq]
    simp

/-- Birth mass is the actual missing scalar mass after retaining every
pre-existing parent's mass and distributing it in proportion to child
masses. The proof covers a zero total without division assumptions. -/
theorem birthMass_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤ a i)
    (hgrowth:∀p q,parent q=some p→a p≤ childTotal parent a p)
    (q:I):0≤ birthMass parent a q:=by
  unfold birthMass
  rw [incoming_retained_unique]
  cases h:parent q
  · simp [ha q]
  · rename_i p
    have hs:=childTotal_nonneg parent ha p
    by_cases hz:childTotal parent a p=0
    · simp [hz,ha q]
    · have hpos:0< childTotal parent a p:=lt_of_le_of_ne hs (Ne.symm hz)
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_right (hgrowth p q h) (div_nonneg (ha q) hs)).trans_eq
        (by field_simp [hz])

lemma birthMass_balance (parent:I→Option I) (a:I→ℝ) (q:I):
    (∑p,a p*retainedTransition parent a p q)+birthMass parent a q=a q:=by
  unfold birthMass
  ring

/-- Total mass of a genuine distributed submeasure is unchanged when its
support consists of parents whose pre-existing mass is bounded by their
total child mass. This is the no-loss part of the forward path receiver. -/
theorem retained_mass_preservation (parent:I→Option I) {a u:I→ℝ}
    (ha:∀i,0≤ a i) (hu:∀i,0≤ u i) (hle:∀p,u p≤ a p)
    (hgrowth:∀p,u p≠0 → a p≤ childTotal parent a p):
    (∑q,∑p,u p*retainedTransition parent a p q)=∑p,u p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [←mul_sum,retainedTransition_mass]
  by_cases h:u p=0
  · simp [h]
  · have hchild:childTotal parent a p≠0:=by
      intro hn
      exact h (le_antisymm ((hle p).trans ((hgrowth p h).trans_eq hn)) (hu p))
    rw [if_neg hchild,mul_one]

/-- Actual time-indexed population of unrolled forest nodes under
proportional continuation and births. -/
def arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ):ℕ→I→ℝ
  | 0=>fun q=>if lev q=0 then birthMass parent a q else 0
  | k+1=>fun q=>(∑p,arrival parent a lev k p*retainedTransition parent a p q)+
      if lev q=k+1 then birthMass parent a q else 0

/-- The exact occupation identity at every level. This is a finite
actual measure-flow construction; the only forest hypothesis is that
each declared parent edge raises level by one. -/
theorem arrival_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1):
    ∀ k q,arrival parent a lev k q=if lev q=k then a q else 0 := by
  intro k
  induction k with
  | zero =>
    intro q
    by_cases h:lev q=0
    · have hp:parent q=none := by
        cases hh:parent q
        · rfl
        · exfalso;have H:=hlev _ q hh;omega
      simp [arrival,h,birthMass,incoming_retained_unique,hp]
    · simp [arrival,h]
  | succ k ih =>
    intro q
    simp only [arrival,ih]
    have hsum : (∑p,(if lev p=k then a p else 0)*retainedTransition parent a p q)=
        if lev q=k+1 then ∑p,a p*retainedTransition parent a p q else 0 := by
      by_cases hq:lev q=k+1
      · rw [if_pos hq]
        apply sum_congr rfl
        intro p hp
        by_cases h:parent q=some p
        · have he:lev p=k:=by have H:=hlev p q h;omega
          rw [if_pos he]
        · simp [retainedTransition,h]
      · rw [if_neg hq]
        apply sum_eq_zero
        intro p hp
        by_cases h:parent q=some p
        · have he:lev p≠k:=by intro H;apply hq;rw [hlev p q h,H]
          rw [if_neg he,zero_mul]
        · simp [retainedTransition,h]
    rw [hsum]
    split_ifs
    · exact birthMass_balance parent a q
    · norm_num

end
end R17

end

/-! ## R17.RefinementPaths -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unrolled actual refinement path coefficient: a path of length k+1
has the product of its consecutive interpolation weights. The recursive
form exactly matches the append operation on finite tuples. -/
def prefixCoeff (w:ℕ→I→I→ℝ):(k:ℕ)→(Fin (k+1)→I)→ℝ
  | 0,p => 1
  | k+1,p => prefixCoeff w k (Fin.init p)*w k ((Fin.init p) (Fin.last k)) (p (Fin.last (k+1)))

lemma prefixCoeff_snoc (w:ℕ→I→I→ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixCoeff w (k+1) (Fin.snoc p q)=prefixCoeff w k p*w k (p (Fin.last k)) q := by
  rw [prefixCoeff,Fin.init_snoc,Fin.snoc_last]

lemma prefixCoeff_nonneg (w:ℕ→I→I→ℝ) (hw:∀k p q,0≤ w k p q):
    ∀k p,0≤ prefixCoeff w k p:=by
  intro k
  induction k with
  | zero => intro p;norm_num [prefixCoeff]
  | succ k ih =>
    intro p
    exact mul_nonneg (ih _) (hw k _ _)

/-- Exact path coefficient marginal at every terminal label: refinement
columns stochastic imply the coefficients of all paths ending there sum
to one, with no independence or uniform-path assumption. -/
theorem prefixCoeff_column (w:ℕ→I→I→ℝ) (hc:∀k q,∑p,w k p q=1):
    ∀k q,(∑p:Fin (k+1)→I,if p (Fin.last k)=q then prefixCoeff w k p else 0)=1 := by
  intro k
  induction k with
  | zero =>
    intro q
    rw [sum_eq_single (fun _=>q)]
    · simp [prefixCoeff]
    · intro p hp hne
      have hn:p (Fin.last 0)≠q:=by
        intro he
        apply hne
        funext i
        have hi : i = Fin.last 0 := by apply Fin.ext; omega
        rw [hi,he]
      rw [if_neg hn]
    · simp
  | succ k ih =>
    intro q
    let E:=Fin.snocEquiv (fun _ :Fin (k+2)=>I)
    have hEq:
      (∑p:Fin (k+2)→I,if p (Fin.last (k+1))=q then prefixCoeff w (k+1) p else 0)=
        ∑t:I×(Fin (k+1)→I),if t.1=q then prefixCoeff w k t.2*w k (t.2 (Fin.last k)) t.1 else 0 := by
      apply Fintype.sum_equiv E.symm
      intro p
      change (if p (Fin.last (k+1))=q then prefixCoeff w (k+1) p else 0)=
        if p (Fin.last (k+1))=q then prefixCoeff w k (Fin.init p)*w k ((Fin.init p) (Fin.last k)) (p (Fin.last (k+1))) else 0
      rw [prefixCoeff]
    rw [hEq,Fintype.sum_prod_type]
    -- Sum over the terminal q first.
    have h1:(∑a:I,∑p:Fin (k+1)→I,if a=q then prefixCoeff w k p*w k (p (Fin.last k)) a else 0)=
        ∑p:Fin (k+1)→I,prefixCoeff w k p*w k (p (Fin.last k)) q := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single q]
      · simp
      · intro b _ hne
        simp [hne]
      · simp
    -- regroup prefix tuples by their last label.
    have h2:(∑p:Fin (k+1)→I,prefixCoeff w k p*w k (p (Fin.last k)) q)=
        ∑i:I,w k i q*(∑p:Fin (k+1)→I,if p (Fin.last k)=i then prefixCoeff w k p else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single (p (Fin.last k))]
      · simp [mul_comm]
      · intro b hb hne
        rw [if_neg (Ne.symm hne),mul_zero]
      · simp
    rw [h1,h2]
    simp_rw [ih,mul_one]
    exact hc k q

def prefixMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (k:ℕ) (p:Fin (k+1)→I):ℝ :=
  prefixCoeff w k p*a k (p (Fin.last k))

lemma prefixMass_snoc (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMass w a (k+1) (Fin.snoc p q)=prefixCoeff w k p*w k (p (Fin.last k)) q*a (k+1) q:=by
  rw [prefixMass,prefixCoeff_snoc,Fin.snoc_last]

/-- The actual children of every unrolled prefix preserve its vector,
while the scalar mass may increase. This is the exact conservation
used by the stopped-angle forest. -/
theorem prefixMass_vector_refine (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (k:ℕ) (p:Fin (k+1)→I):
    (∑q,prefixMass w a (k+1) (Fin.snoc p q) • θ (k+1) q)=
      prefixMass w a k p • θ k (p (Fin.last k)) := by
  simp_rw [prefixMass_snoc,mul_assoc,mul_smul]
  rw [←smul_sum]
  simp_rw [←mul_smul]
  rw [hvec,prefixMass,mul_smul]

theorem prefixMass_scalar_refine (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k i j,0≤ w k i j)
    (ha:∀k i,a k i≤∑q,w k i q*a (k+1) q)
    (k:ℕ) (p:Fin (k+1)→I):
    prefixMass w a k p≤∑q,prefixMass w a (k+1) (Fin.snoc p q) := by
  unfold prefixMass
  simp_rw [prefixCoeff_snoc,Fin.snoc_last,mul_assoc,←mul_sum]
  exact mul_le_mul_of_nonneg_left (ha k _) (prefixCoeff_nonneg w hw k p)

/-- Exact scalar total mass at a level of the unrolled tree. -/
theorem prefixMass_level_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hc:∀k q,∑p,w k p q=1) (k:ℕ):
    (∑p:Fin (k+1)→I,prefixMass w a k p)=∑q,a k q := by
  unfold prefixMass
  have H:(∑p:Fin (k+1)→I,prefixCoeff w k p*a k (p (Fin.last k)))=
    ∑q:I,a k q*(∑p:Fin (k+1)→I,if p (Fin.last k)=q then prefixCoeff w k p else 0):=by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p (Fin.last k))]
    · simp [mul_comm]
    · intro b hb hne
      rw [if_neg (Ne.symm hne),mul_zero]
    · simp
  rw [H]
  simp_rw [prefixCoeff_column w hc,mul_one]

end
end R17

end

/-! ## R17.TerminalBirthOccupation -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Actual forward population with births permitted through level
cut only. This is a positive subpopulation of the original birth flow. -/
def cappedArrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ):ℕ→I→ℝ
  | 0 => fun q=>if lev q=0 then birthMass parent a q else 0
  | k+1 => fun q=>(∑p,cappedArrival parent a lev cut k p*retainedTransition parent a p q)+
      if lev q=k+1∧k+1≤ cut then birthMass parent a q else 0

lemma cappedArrival_eq_before_cut (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ):
    ∀k,k≤ cut→∀q,cappedArrival parent a lev cut k q=arrival parent a lev k q:=by
  intro k
  induction k with
  | zero=>intro _ q;rfl
  | succ k ih=>
    intro hk q
    rw [cappedArrival,arrival]
    simp_rw [ih (by omega)]
    simp [hk]

lemma cappedArrival_nonneg (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ) (ha:∀p,0≤ a p)
    (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p):
    ∀k q,0≤ cappedArrival parent a lev cut k q:=by
  intro k
  induction k with
  | zero=>
    intro q
    unfold cappedArrival
    split_ifs
    · exact birthMass_nonneg parent ha hgrowth _
    · norm_num
  | succ k ih=>
    intro q
    rw [cappedArrival]
    apply add_nonneg (sum_nonneg fun p _=>mul_nonneg (ih p) (retainedTransition_nonneg parent ha _ _))
    split_ifs
    · exact birthMass_nonneg parent ha hgrowth _
    · norm_num

lemma cappedArrival_mono (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) {cut cut':ℕ} (hc:cut≤ cut')
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p):
    ∀k q,cappedArrival parent a lev cut k q≤ cappedArrival parent a lev cut' k q:=by
  intro k
  induction k with
  | zero=>intro q;rfl
  | succ k ih=>
    intro q
    simp only [cappedArrival]
    apply add_le_add (sum_le_sum fun p _=>mul_le_mul_of_nonneg_right (ih p) (retainedTransition_nonneg parent ha _ _))
    by_cases h:lev q=k+1∧k+1≤ cut
    · rw [if_pos h,if_pos ⟨h.1,h.2.trans hc⟩]
    · rw [if_neg h]
      split_ifs
      · exact birthMass_nonneg parent ha hgrowth _
      · norm_num

lemma cappedArrival_le_arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ) (ha:∀p,0≤ a p)
    (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p) (k:ℕ) (q:I):
    cappedArrival parent a lev cut k q≤ arrival parent a lev k q := by
  rw [←cappedArrival_eq_before_cut parent a lev (max cut k) k (le_max_right _ _) q]
  exact cappedArrival_mono parent a lev (le_max_left _ _) ha hgrowth _ _

/-- Terminal measure indexed by exact birth time, constructed as
successive differences of the positive capped populations. -/
def terminalBirthMass (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ) (m:ℕ) (q:I):ℝ :=
  match m with
  | 0 => cappedArrival parent a lev 0 N q
  | j+1 => cappedArrival parent a lev (j+1) N q-cappedArrival parent a lev j N q

lemma terminalBirthMass_nonneg (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p) (m:ℕ) (q:I):
    0≤ terminalBirthMass parent a lev N m q:=by
  cases m with
  | zero=>exact cappedArrival_nonneg parent a lev 0 ha hgrowth _ _
  | succ j=>exact sub_nonneg.mpr (cappedArrival_mono parent a lev (Nat.le_succ j) ha hgrowth _ _)

lemma terminalBirthMass_partial (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ):
    ∀cut q,(∑m∈range (cut+1),terminalBirthMass parent a lev N m q)=cappedArrival parent a lev cut N q:=by
  intro cut
  induction cut with
  | zero=>intro q;simp [terminalBirthMass]
  | succ j ih=>
    intro q
    rw [sum_range_succ,ih,terminalBirthMass]
    ring

/-- Parent pullback to an earlier stage; outside an existing ancestor
it returns zero. On the unrolled actual prefix tree this is precisely
evaluation at the prefix indexed by the earlier level. -/
def ancestralPullback (parent:I→Option I) (f:I→ℝ):ℕ→I→ℝ
  | 0 => f
  | k+1 => fun q=>match parent q with
    | none => 0
    | some p => ancestralPullback parent f k p

lemma ancestralPullback_parent (parent:I→Option I) (f:I→ℝ) (l:ℕ) {p q:I}
    (h:parent q=some p):
    ancestralPullback parent f (l+1) q=ancestralPullback parent f l p:=by simp [ancestralPullback,h]

/-- Conservation of a capped subpopulation paired with an actual
ancestor test along a later edge. Positive parent nodes must have
positive total child mass. This is the true finite-tree formulation. -/
theorem capped_ancestor_step (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N cut j l:ℕ)
    (hcut:cut≤ j) (hj:j< N)
    (hlev:∀p q,parent q=some p→lev q=lev p+1) (hN:∀p,lev p≤ N)
    (ha:∀p,0≤ a p) (hgrowth:∀p,lev p< N→ a p≤ childTotal parent a p)
    (f:I→ℝ):
    (∑q,cappedArrival parent a lev cut (j+1) q*ancestralPullback parent f (l+1) q)=
      ∑p,cappedArrival parent a lev cut j p*ancestralPullback parent f l p := by
  have hg:∀p q,parent q=some p→ a p≤ childTotal parent a p:=by
    intro p q hp
    exact hgrowth p (by have H:=hlev p q hp;have HN:=hN q;omega)
  let u:=fun p=>cappedArrival parent a lev cut j p
  have hu:∀p,0≤ u p:=cappedArrival_nonneg parent a lev cut ha hg j
  have hule:∀p,u p≤ a p:=by
    intro p
    refine (cappedArrival_le_arrival parent a lev cut ha hg j p).trans ?_
    rw [arrival_occupation parent a lev hlev]
    split_ifs
    · exact le_rfl
    · exact ha p
  have huLevel:∀p,u p≠0→lev p=j:=by
    intro p hp
    by_contra hne
    have H:=cappedArrival_le_arrival parent a lev cut ha hg j p
    rw [arrival_occupation parent a lev hlev,if_neg hne] at H
    exact hp (le_antisymm H (hu p))
  have huRow:∀p,u p≠0→(∑q,retainedTransition parent a p q)=1:=by
    intro p hp
    have hpos:childTotal parent a p≠0:=by
      intro hz
      have hJ:=huLevel p hp
      have H:=hgrowth p (by omega)
      rw [hz] at H
      exact hp (le_antisymm ((hule p).trans H) (hu p))
    rw [retainedTransition_mass,if_neg hpos]
  have hcap:∀q,cappedArrival parent a lev cut (j+1) q=
      ∑p,u p*retainedTransition parent a p q:=by
    intro q
    change (∑ p, u p * retainedTransition parent a p q) + (if lev q = j+1 ∧ j+1≤ cut then birthMass parent a q else 0) = _
    rw [if_neg (by omega : ¬(lev q=j+1∧j+1≤ cut)),add_zero]
  simp_rw [hcap,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have H:∀q,u p*retainedTransition parent a p q*ancestralPullback parent f (l+1) q=
        (u p*ancestralPullback parent f l p)*retainedTransition parent a p q:=by
    intro q
    by_cases he:parent q=some p
    · rw [ancestralPullback_parent parent f l he]
      ring
    · simp [retainedTransition,he]
  simp_rw [H,←mul_sum]
  by_cases hz:u p=0
  · change _ = u p * ancestralPullback parent f l p
    rw [hz,zero_mul,zero_mul]
  · rw [huRow p hz,mul_one]

/-- Full terminal birth occupation for every time k. The subpopulation
born by k is transported to the terminal level with the genuine
ancestor test; it realizes exactly the scalar mass prescribed at level k. -/
theorem terminalBirth_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N k:ℕ)
    (hk:k≤ N) (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (hN:∀p,lev p≤ N) (ha:∀p,0≤ a p)
    (hgrowth:∀p,lev p< N→ a p≤ childTotal parent a p) (f:I→ℝ):
    (∑q,(∑m∈range (k+1),terminalBirthMass parent a lev N m q)*ancestralPullback parent f (N-k) q)=
      ∑q∈univ.filter (fun q=>lev q=k),a q*f q := by
  simp_rw [terminalBirthMass_partial]
  have H:∀l,k+l≤ N→
      (∑q,cappedArrival parent a lev k (k+l) q*ancestralPullback parent f l q)=
      ∑q∈univ.filter (fun q=>lev q=k),a q*f q:=by
    intro l
    induction l with
    | zero=>
      intro _
      simp only [add_zero,ancestralPullback]
      simp_rw [cappedArrival_eq_before_cut parent a lev k k le_rfl,arrival_occupation parent a lev hlev]
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      split_ifs <;> simp
    | succ l ih=>
      intro h
      rw [show k+(l+1)=k+l+1 by omega,capped_ancestor_step parent a lev N k (k+l) l
        (by omega) (by omega) hlev hN ha hgrowth f]
      exact ih (by omega)
  have H' := H (N-k) (by omega)
  rwa [show k+(N-k)=N by omega] at H'

end
end R17

end

/-! ## R17.PrefixForest -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual finite unrolled forest, with every possible prefix
present (zero coefficients simply produce zero-mass nodes). -/
def PrefixNode (N:ℕ) (I:Type*):=Σ k:Fin (N+1),Fin (k.val+1)→I

instance (N:ℕ):Fintype (PrefixNode N I):=inferInstanceAs (Fintype (Σ k:Fin (N+1),Fin (k.val+1)→I))
instance (N:ℕ):DecidableEq (PrefixNode N I):=Classical.decEq _

def prefixLevel {N:ℕ} (p:PrefixNode N I):ℕ:=(p:Σ k:Fin (N+1),Fin (k.val+1)→I).1.val

def prefixLabel {N:ℕ} (p:PrefixNode N I):I:=p.2 (Fin.last p.1.val)

def prefixParent {N:ℕ} (q:PrefixNode N I):Option (PrefixNode N I):=
  if h:0< q.1.val then some ⟨⟨q.1.val-1,by omega⟩,fun i=>q.2 ⟨i.val,by have hi:=i.isLt; change i.val< q.1.val-1+1 at hi;omega⟩⟩ else none

def prefixChild {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N) (i:I):PrefixNode N I:=
  ⟨⟨p.1.val+1,by unfold prefixLevel at hp;omega⟩,Fin.snoc p.2 i⟩

lemma prefixLevel_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N) (i:I):
    prefixLevel (prefixChild p hp i)=prefixLevel p+1:=rfl

lemma prefixLabel_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N) (i:I):
    prefixLabel (prefixChild p hp i)=i:=by
  change Fin.snoc (α:=fun _=>I) p.2 i (Fin.last (p.1.val+1))=i
  simp

lemma prefixNode_ext {N:ℕ} {p q:PrefixNode N I} (h:prefixLevel p=prefixLevel q)
    (hv:∀i:Fin (prefixLevel p+1),p.2 i=q.2 ⟨i.val,by have hi:=i.isLt;unfold prefixLevel at *;omega⟩):p=q:=by
  rcases p with ⟨p,u⟩
  rcases q with ⟨q,v⟩
  have H:p=q:=Fin.ext h
  subst q
  congr
  funext i
  exact hv i

lemma prefixParent_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N) (i:I):
    prefixParent (prefixChild p hp i)=some p:=by
  unfold prefixParent
  rw [dif_pos (by change 0< p.1.val+1;omega)]
  congr 1
  refine prefixNode_ext (by simp [prefixLevel,prefixChild]) ?_
  intro j
  have hj : j.val < p.1.val+1 := by
    have H := j.isLt
    simp only [prefixLevel,prefixChild] at H
    omega
  let J : Fin (p.1.val+1) := ⟨j.val,hj⟩
  change Fin.snoc (α:=fun _=>I) p.2 i ⟨j.val, _⟩ = p.2 ⟨j.val, _⟩
  have he : (⟨j.val, by omega⟩ : Fin (p.1.val+2)) = J.castSucc := Fin.ext rfl
  rw [he,Fin.snoc_castSucc]

lemma prefixParent_level {N:ℕ} {p q:PrefixNode N I} (h:prefixParent q=some p):
    prefixLevel q=prefixLevel p+1:=by
  unfold prefixParent at h
  split_ifs at h with H
  · cases h
    change q.1.val=q.1.val-1+1
    omega

lemma prefixChild_parent {N:ℕ} {p q:PrefixNode N I} (h:prefixParent q=some p)
    (hp:prefixLevel p< N):prefixChild p hp (prefixLabel q)=q:=by
  rcases q with ⟨⟨k,hk⟩,v⟩
  cases k with
  | zero => simp [prefixParent] at h
  | succ k =>
    have H : prefixParent (⟨⟨k+1,hk⟩,v⟩:PrefixNode N I)=
        some ⟨⟨k,by omega⟩,Fin.init v⟩:=by
      unfold prefixParent
      rw [dif_pos (by exact Nat.zero_lt_succ k)]
      rfl
    rw [H] at h
    have he:p=(⟨⟨k,by omega⟩,Fin.init v⟩:PrefixNode N I):=(Option.some.inj h).symm
    revert hp
    rw [he]
    intro hp
    change (⟨⟨k+1,hk⟩,Fin.snoc (Fin.init v) (v (Fin.last (k+1)))⟩:PrefixNode N I)=_
    rw [Fin.snoc_init_self]

/-- Exactly the append-children, each once, in the actual global forest. -/
def prefixChildEquiv {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N):
    I ≃ {q:PrefixNode N I // prefixParent q=some p} where
  toFun i:=⟨prefixChild p hp i,prefixParent_child p hp i⟩
  invFun q:=prefixLabel q.val
  left_inv:=prefixLabel_child p hp
  right_inv q:=Subtype.ext (prefixChild_parent q.property hp)

lemma prefixNode_mass_children {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N)
    (a:PrefixNode N I→ℝ):
    childTotal prefixParent a p=∑i:I,a (prefixChild p hp i):=by
  unfold childTotal stoppedEdgeWeight
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  refine Finset.sum_bij (fun q _=>prefixLabel q) ?_ ?_ ?_ ?_
  · intro q hq;exact mem_univ _
  · intro q hq r hr he
    have Hq:prefixParent q=some p:=(mem_filter.mp hq).2
    have Hr:prefixParent r=some p:=(mem_filter.mp hr).2
    change prefixLabel q=prefixLabel r at he
    rw [←prefixChild_parent Hq hp,←prefixChild_parent Hr hp,he]
  · intro i hi
    exact ⟨prefixChild p hp i,mem_filter.mpr ⟨mem_univ _,prefixParent_child p hp i⟩,prefixLabel_child p hp i⟩
  · intro q hq
    rw [prefixChild_parent (mem_filter.mp hq).2 hp]

end
end R17

end

/-! ## R17.PrefixMarkBudget -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last marked direction of the actual finite prefix, resetting
precisely when its direction changes by more than epsilon. -/
def prefixMarkDirection (θ:ℕ→I→E) (ε:ℝ):(k:ℕ)→(Fin (k+1)→I)→E
  | 0,p=>θ 0 (p (Fin.last 0))
  | k+1,p=>let v:=prefixMarkDirection θ ε k (Fin.init p)
           let z:=θ (k+1) (p (Fin.last (k+1)))
           if ε<‖z-v‖ then z else v

def prefixMarked (θ:ℕ→I→E) (ε:ℝ):(k:ℕ)→(Fin (k+1)→I)→Prop
  | 0,_=>True
  | k+1,p=> ε<‖θ (k+1) (p (Fin.last (k+1)))-prefixMarkDirection θ ε k (Fin.init p)‖

lemma prefixMarked_snoc (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMarked θ ε (k+1) (Fin.snoc p q) ↔ ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖:=by
  rw [prefixMarked,Fin.snoc_last,Fin.init_snoc]

lemma prefixMarkDirection_snoc (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMarkDirection θ ε (k+1) (Fin.snoc p q)=
    if ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖ then θ (k+1) q else prefixMarkDirection θ ε k p:=by
  rw [prefixMarkDirection,Fin.snoc_last,Fin.init_snoc]

lemma prefixMarkDirection_unit (θ:ℕ→I→E) (hθ:∀k i,‖θ k i‖=1) (ε:ℝ):
    ∀k p,‖prefixMarkDirection θ ε k p‖=1:=by
  intro k
  induction k with
  | zero=>intro p;exact hθ _ _
  | succ k ih=>
    intro p
    rw [prefixMarkDirection]
    dsimp only
    split_ifs
    · exact hθ _ _
    · exact ih _

lemma prefixMarkDirection_close (θ:ℕ→I→E) {ε:ℝ} (hε:0≤ε):
    ∀k p,‖θ k (p (Fin.last k))-prefixMarkDirection θ ε k p‖≤ε:=by
  intro k p
  cases k with
  | zero=>simp [prefixMarkDirection,hε]
  | succ k=>
    rw [prefixMarkDirection]
    dsimp only
    split_ifs with h
    · simpa using hε
    · exact le_of_not_gt h

lemma prefixMarkPotential_eq (b:ℝ) (u v:E) (hu:‖u‖=1) (hv:‖v‖=1):
    b*(1-@inner ℝ _ _ v u)=(b/2)*‖u-v‖^2:=by
  rw [norm_sub_sq_real,hu,hv,real_inner_comm u v]
  norm_num
  ring

def prefixMarkPotential (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):ℝ:=
  prefixMass w a k p*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ k (p (Fin.last k))))

lemma prefixMarkPotential_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hθ:∀k q,‖θ k q‖=1)
    (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):
    0≤ prefixMarkPotential w a θ ε k p:=by
  unfold prefixMarkPotential
  rw [prefixMarkPotential_eq _ _ _ (hθ _ _) (prefixMarkDirection_unit θ hθ ε _ _)]
  apply mul_nonneg
  · unfold prefixMass
    exact div_nonneg (mul_nonneg (prefixCoeff_nonneg w hw k p) (ha k _)) (by norm_num)
  · positivity

/-- The reset cost at a child is exactly the square-angle energy
discarded by replacing the old reference direction. No stopped-forest
construction or selection hypothesis is needed. -/
theorem prefixMark_step (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hθ:∀k q,‖θ k q‖=1)
    (ε:ℝ) (he:0≤ε) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    (ε^2/2)*(if prefixMarked θ ε (k+1) (Fin.snoc p q) then prefixMass w a (k+1) (Fin.snoc p q) else 0)
       +prefixMarkPotential w a θ ε (k+1) (Fin.snoc p q)≤
    prefixMass w a (k+1) (Fin.snoc p q)*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ (k+1) q)):=by
  rw [prefixMarked_snoc]
  unfold prefixMarkPotential
  rw [Fin.snoc_last,prefixMarkDirection_snoc]
  by_cases h:ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖
  · rw [if_pos h,if_pos h,real_inner_self_eq_norm_sq,hθ,one_pow,sub_self,mul_zero,add_zero]
    rw [prefixMarkPotential_eq _ _ _ (hθ _ _) (prefixMarkDirection_unit θ hθ ε _ _)]
    have hm:0≤ prefixMass w a (k+1) (Fin.snoc p q):=by
      unfold prefixMass
      exact mul_nonneg (prefixCoeff_nonneg w hw _ _) (ha _ _)
    have H:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h.le 2) (show 0≤ prefixMass w a (k+1) (Fin.snoc p q)/2 by positivity)
    convert H using 1 <;> ring
  · rw [if_neg h,if_neg h,mul_zero,zero_add]

/-- The exact energy before each reset, summed across all children:
vector moment conservation pays all increments of this energy. -/
theorem prefixMark_before_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):
    (∑q,prefixMass w a (k+1) (Fin.snoc p q)*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ (k+1) q)))=
    (∑q,prefixMass w a (k+1) (Fin.snoc p q))-prefixMass w a k p + prefixMarkPotential w a θ ε k p:=by
  simp_rw [mul_sub,mul_one,sum_sub_distrib]
  have H:=congrArg (fun z:E=>@inner ℝ _ _ (prefixMarkDirection θ ε k p) z)
    (prefixMass_vector_refine w a θ hvec k p)
  simp only [inner_sum,real_inner_smul_right] at H
  rw [H]
  unfold prefixMarkPotential
  ring

lemma sum_prefix_children {B:Type*} [AddCommMonoid B] (k:ℕ) (f:(Fin (k+2)→I)→B):
    (∑p:Fin (k+1)→I,∑q:I,f (Fin.snoc p q))=∑p:Fin (k+2)→I,f p:=by
  rw [sum_comm]
  let E:=Fin.snocEquiv (fun _ :Fin (k+2)=>I)
  calc
    _=∑t:I×(Fin (k+1)→I),f (Fin.snoc t.2 t.1):=(Fintype.sum_prod_type (fun t:I×(Fin (k+1)→I)=>f (Fin.snoc t.2 t.1))).symm
    _=_:=Fintype.sum_equiv E (fun t=>f (Fin.snoc t.2 t.1)) f (fun t=>rfl)

def markedLevelMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ):ℝ:=
  ∑p:Fin (k+1)→I,if prefixMarked θ ε k p then prefixMass w a k p else 0

def markLevelPotential (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ):ℝ:=
  ∑p:Fin (k+1)→I,prefixMarkPotential w a θ ε k p

/-- Actual nonroot marked mass is paid by the growth of total mass.
This proves the stopped-angle inequality directly by the local
reset energy, without a separate contracted-forest interface. -/
theorem prefixMark_level_step (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (he:0≤ε) (k:ℕ):
    (ε^2/2)*markedLevelMass w a θ ε (k+1)+markLevelPotential w a θ ε (k+1)≤
      (∑q,a (k+1) q)-(∑q,a k q)+markLevelPotential w a θ ε k:=by
  classical
  have H:=(sum_le_sum fun p (_:p∈(univ:Finset (Fin (k+1)→I)))=>
    sum_le_sum fun q (_:q∈(univ:Finset I))=>prefixMark_step w a θ hw ha hθ ε he k p q)
  simp_rw [sum_add_distrib,←mul_sum,prefixMark_before_total w a θ hvec ε] at H
  simp_rw [sum_add_distrib,sum_sub_distrib] at H
  rw [sum_prefix_children k (fun p=>if prefixMarked θ ε (k+1) p then prefixMass w a (k+1) p else 0),
      sum_prefix_children k (prefixMarkPotential w a θ ε (k+1)),sum_prefix_children k (prefixMass w a (k+1)),
      prefixMass_level_total w a hc,prefixMass_level_total w a hc] at H
  exact H

theorem prefixMark_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (he:0≤ε) (N:ℕ):
    (ε^2/2)*(∑k∈range N,markedLevelMass w a θ ε (k+1))≤∑q,a N q:=by
  have H:∀n,(ε^2/2)*(∑k∈range n,markedLevelMass w a θ ε (k+1))+markLevelPotential w a θ ε n≤
      (∑q,a n q)-(∑q,a 0 q):=by
    intro n
    induction n with
    | zero=>
      have H0:markLevelPotential w a θ ε 0=0:=by
        unfold markLevelPotential prefixMarkPotential prefixMarkDirection
        simp [real_inner_self_eq_norm_sq,hθ]
      rw [H0]
      simp
    | succ n ih=>
      rw [sum_range_succ,mul_add]
      linarith [prefixMark_level_step w a θ hw ha hc hθ hvec ε he n]
  have hP:0 ≤ markLevelPotential w a θ ε N:=
    sum_nonneg (fun p _=>prefixMarkPotential_nonneg w a θ hw ha hθ ε N p)
  have h0:0≤∑q,a 0 q:=sum_nonneg (fun q _=>ha 0 q)
  linarith [H N]

end
end R17

end
/-! ## R17.PrefixBirth -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualPrefixMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I):ℝ:=
  prefixMass w a (prefixLevel p) p.2

lemma actualPrefixMass_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) {N:ℕ} (p:PrefixNode N I):
    0≤ actualPrefixMass w a p:=by
  unfold actualPrefixMass prefixMass
  exact mul_nonneg (prefixCoeff_nonneg w hw _ _) (ha _ _)

lemma actualPrefixMass_child (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I)
    (hp:prefixLevel p< N) (q:I):
    actualPrefixMass w a (prefixChild p hp q)=
      prefixMass w a (prefixLevel p+1) (Fin.snoc p.2 q):=rfl

lemma actualPrefixMass_growth (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N):
    actualPrefixMass w a p≤ childTotal prefixParent (actualPrefixMass w a) p:=by
  rw [prefixNode_mass_children p hp]
  simp_rw [actualPrefixMass_child]
  exact prefixMass_scalar_refine w a hw ha (prefixLevel p) p.2

def prefixAt {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):PrefixNode N I:=
  ⟨⟨k,by omega⟩,p⟩

lemma prefixAt_level {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):prefixLevel (prefixAt hk p)=k:=rfl

lemma prefixAt_mass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):
    actualPrefixMass w a (prefixAt hk p)=prefixMass w a k p:=rfl

/-- Sum over the actual nodes of one level is exactly sum over all
finite prefixes of that length. -/
lemma sum_prefixAt {B:Type*} [AddCommMonoid B] {N k:ℕ} (hk:k≤ N) (f:PrefixNode N I→B):
    (∑p:Fin (k+1)→I,f (prefixAt hk p))=
      ∑q∈(univ:Finset (PrefixNode N I)).filter (fun q=>prefixLevel q=k),f q:=by
  refine Finset.sum_bij (fun p _=>prefixAt hk p) ?_ ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro p hp q hq he
    have H:=heq_of_eq he
    have HV:HEq (prefixAt hk p).2 (prefixAt hk q).2 := by
      cases he
      exact HEq.rfl
    exact eq_of_heq HV
  · intro q hq
    have h:= (mem_filter.mp hq).2
    let p:Fin (k+1)→I:=fun i=>q.2 ⟨i.val,by have hi:=i.isLt;unfold prefixLevel at h;omega⟩
    refine ⟨p,mem_univ _,?_⟩
    refine prefixNode_ext (by simpa [prefixAt,prefixLevel] using h.symm) ?_
    intro i
    rfl
  · intro p _
    rfl

/-- The exact weighted marginal of an actual unrolled tree with any
scalar observable depending on the terminal label of each prefix. -/
lemma prefixMass_label_sum (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hc:∀k q,∑p,w k p q=1) (k:ℕ) (f:I→ℝ):
    (∑p:Fin (k+1)→I,prefixMass w a k p*f (p (Fin.last k)))=∑q,a k q*f q:=by
  have H:=prefixMass_level_total w (fun k q=>a k q*f q) hc k
  simpa only [prefixMass,mul_assoc] using H

/-- The terminal born-by-k population exactly recovers the per-level
observable of the original all-grid refinement. This is the actual
source path occupation, not an assumption on a terminal-path law. -/
theorem actualPrefix_terminal_occupation (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N k:ℕ} (hk:k≤ N) (f:I→ℝ):
    (∑q:PrefixNode N I,(∑m∈range (k+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)*ancestralPullback prefixParent (fun p=>f (prefixLabel p)) (N-k) q)=
        ∑q,a k q*f q:=by
  have H:=terminalBirth_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N k hk
    (fun p q h=>prefixParent_level h) (fun p=>by change p.1.val≤ N;exact Nat.le_of_lt_succ p.1.isLt)
    (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (fun p=>f (prefixLabel p))
  rw [H,←sum_prefixAt hk]
  exact prefixMass_label_sum w a hc k f

/-- Nonnegative terminal masses; total terminal population is the
true mass at the finest level, with no extraneous normalization. -/
theorem actualPrefix_terminal_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)=∑q,a N q:=by
  have H:=actualPrefix_terminal_occupation w a hw ha hc hg (N:=N) (k:=N) le_rfl (fun _=>1)
  simp only [Nat.sub_self,ancestralPullback,mul_one] at H
  exact H

end
end R17

end

/-! ## R17.PrefixGeometry -/

@[expose] public section

namespace R17
open Finset Real Metric
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {d:ℕ}

lemma prefixCoeff_nonzero_init (w:ℕ→I→I→ℝ) (k:ℕ) (p:Fin (k+2)→I)
    (h:prefixCoeff w (k+1) p≠0):
    prefixCoeff w k (Fin.init p)≠0:=by
  rw [prefixCoeff] at h
  exact left_ne_zero_of_mul h

lemma prefixCoeff_edge_nonzero (w:ℕ→I→I→ℝ):
    ∀k (p:Fin (k+1)→I),prefixCoeff w k p≠0→∀l (hl:l< k),
      w l (p ⟨l,by omega⟩) (p ⟨l+1,by omega⟩)≠0:=by
  intro k
  induction k with
  | zero=>intro p h l hl;omega
  | succ k ih=>
    intro p hp l hl
    by_cases h:l=k
    · subst l
      rw [prefixCoeff] at hp
      have H:=right_ne_zero_of_mul hp
      exact H
    · have H:=ih (Fin.init p) (prefixCoeff_nonzero_init w k p hp) l (by omega)
      exact H

lemma interpolation_center_close {s:ℝ} (hs:0< s) {p q:Fin d→ℤ}
    (h:interpolationCoeff s p q≠0) (i:Fin d):
    |gridCenter s p i-gridCenter (s/2) q i|≤ s/2:=by
  obtain ⟨j,rfl⟩:=nonzero_interpolation_child hs h
  have H:gridCenter s p i-gridCenter (s/2) (fineChild p j) i=
      -(s/2)*(childShift (j i):ℝ):=by
    simp only [gridCenter,fineChild,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [H,abs_mul,abs_neg,abs_of_pos (by positivity:0< s/2)]
  have H':|(childShift (j i):ℝ)|≤1:=by
    generalize hj:j i=z
    fin_cases z <;> norm_num [childShift]
  simpa using mul_le_mul_of_nonneg_left H' (by positivity:0≤ s/2)

/-- The exact source geometric bound: across a real nonzero refinement
path, adjacent centre shifts are at most half a coarse scale; the
total distance to a terminal prefix is bounded by the scale drop. -/
theorem refinementPath_center_drop {M:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2):
    ∀k (p:Fin (k+1)→LatticeIndex d M),
      prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) k p≠0→
      ∀l (hl:l≤ k) (i:Fin d),
      |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p (Fin.last k)).1 i|≤ s l-s k:=by
  intro k
  induction k with
  | zero=>
    intro p hp l hl i
    have h:l=0:=by omega
    subst l
    simp
  | succ k ih=>
    intro p hp l hl i
    by_cases h:l=k+1
    · subst l
      simp [Fin.last]
    · have hk:l≤ k:=by omega
      have H:=ih (Fin.init p) (prefixCoeff_nonzero_init _ k p hp) l hk i
      change |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤ s l-s k at H
      have hn:=prefixCoeff_edge_nonzero (fun l (p q:LatticeIndex d M)=>interpolationCoeff (s l) p.1 q.1)
        (k+1) p hp k (by omega)
      have Ha:=interpolation_center_close (hs k) hn i
      rw [←hhalf k] at Ha
      have Htri:=abs_sub_le (gridCenter (s l) (p ⟨l,by omega⟩).1 i)
        (gridCenter (s k) (p ⟨k,by omega⟩).1 i)
        (gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i)
      change |gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i|≤ s (k+1) at Ha
      rw [hhalf k] at Ha ⊢ Htri
      linarith

/-- Every active hat at the terminal endpoint or in a level-k receiver
cube is within the honest comparison neighborhood of its ancestor.
The exact bound 51 is smaller than the source's radius 80. -/
theorem refinementPath_active_near {M N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤ k) (hk:k≤ N) (x:X d) (z:LatticeIndex d M)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hz:tensorHat (s l) z.1 x≠0):
    ∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
  have hmono:∀a b,a≤ b→s b≤ s a:=by
    intro a b h
    induction b,h using Nat.le_induction with
    | base=>rfl
    | succ b hb ih=>
      rw [hhalf b]
      linarith [hs b]
  intro i
  let y:=gridCenter (s N) (p (Fin.last N)).1 i
  let a:=gridCenter (s l) (p ⟨l,by omega⟩).1 i
  let b:=gridCenter (s k) (p ⟨k,by omega⟩).1 i
  have H1:|a-y|≤ s l-s N:=refinementPath_center_drop s hs hhalf N p hp l (hl.trans hk) i
  have H2:|b-y|≤ s k-s N:=refinementPath_center_drop s hs hhalf N p hp k hk i
  have H3:|x i-b|≤24*s k:=hx i
  have H4:=tensorHat_support_coordinate (hs l) hz i
  have H5:|gridCenter (s l) z.1 i-x i|< s l:=by
    rw [abs_sub_comm]
    exact H4
  have H6:=abs_sub_le (gridCenter (s l) z.1 i) (x i) a
  have H7:=abs_sub_le (x i) b a
  have H8:=abs_sub_le b y a
  rw [abs_sub_comm y a] at H8
  have H9:|gridCenter (s l) z.1 i-a|≤51*s l:=by
    calc
      _ ≤ |gridCenter (s l) z.1 i-x i|+(|x i-b|+(|b-y|+|a-y|)):=H6.trans (add_le_add_right (H7.trans (add_le_add_right H8 _)) _)
      _ ≤ s l+(24*s k+(s k-s N+(s l-s N))):=add_le_add H5.le (add_le_add H3 (add_le_add H2 H1))
      _ ≤ 51*s l:=by linarith only [hmono l k hl,hs N,hs l]
  dsimp [a,gridCenter] at H9
  rw [←mul_sub,abs_mul,abs_of_pos (hs l)] at H9
  apply (mul_le_mul_iff_of_pos_left (hs l)).mp
  simpa [mul_comm] using H9

end
end R17

end

/-! ## R17.MarkovGradient -/

@[expose] public section

namespace R17
open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι : Type*} [Fintype ι]

/-- Differentiate the TRUE finite transition at a position where every
input marginal and transition row is differentiable, then bound the l¹
sum of derivative norms without differentiating later path factors.
This is the grouped-history derivative bound of source §5 in one step. -/
theorem rowPush_gradient {m:ι→X d→ℝ} {P:ι→ι→X d→ℝ} {x:X d}
    (hm:∀i,DifferentiableAt ℝ (m i) x)
    (hP:∀i j,DifferentiableAt ℝ (P i j) x)
    (hn:∀i,0 ≤ m i x) (hs:RowStochastic (fun i j=>P i j x)) :
    (∑ j,‖fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x‖)≤
      (∑ i,‖fderiv ℝ (m i) x‖)+(∑ i,m i x*∑ j,‖fderiv ℝ (P i j) x‖) := by
  let D:ι→(X d→L[ℝ]ℝ):=fun i=>fderiv ℝ (m i) x
  let E:ι→ι→(X d→L[ℝ]ℝ):=fun i j=>fderiv ℝ (P i j) x
  have hder (j:ι) : fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x =
      ∑ i,(m i x • E i j + P i j x • D i) := by
    apply HasFDerivAt.fderiv
    unfold rowPush
    exact HasFDerivAt.fun_sum fun i hi=>(hm i).hasFDerivAt.fun_mul (hP i j).hasFDerivAt
  simp_rw [hder]
  calc
    _ ≤ ∑ j,∑ i,(m i x*‖E i j‖ + P i j x*‖D i‖) := by
      apply sum_le_sum
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i hi
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (hn i),Real.norm_of_nonneg (hs.1 i j)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_add_distrib,←mul_sum,←sum_mul,hs.2,one_mul]
      simp [D,E,add_comm]

/-- Spatial transition probabilities and all finite marginals are
genuine differentiable functions at points of simultaneous differentiability.
The complete derivative cost telescope follows by induction. -/
theorem marginals_gradient (P:ℕ→ι→ι→X d→ℝ) (u:ι→ℝ) {x:X d}
    (hu:∀i,0≤ u i) (hs:∀n,RowStochastic (fun i j=>P n i j x))
    (hd:∀n i j,DifferentiableAt ℝ (P n i j) x) :
    ∀ k,(∑ j,‖fderiv ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x‖)≤
      ∑ l∈range k,∑ i,marginals (fun n i j=>P n i j x) u l i*
        ∑ j,‖fderiv ℝ (P l i j) x‖ := by
  have hdiff : ∀ k j,DifferentiableAt ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x := by
    intro k
    induction k with
    | zero =>
      intro j
      exact differentiableAt_const _
    | succ k ih =>
      intro j
      change DifferentiableAt ℝ (fun z=>∑ i,
        marginals (fun n i j=>P n i j z) u k i*P k i j z) x
      exact DifferentiableAt.fun_sum fun i hi=>(ih i).fun_mul (hd k i j)
  intro k
  induction k with
  | zero => simp [marginals]
  | succ k ih =>
    have H:=rowPush_gradient
      (m:=fun i z=>marginals (fun n i j=>P n i j z) u k i)
      (P:=fun i j z=>P k i j z) (x:=x) (hdiff k) (hd k)
      (marginals_nonneg (fun n i j=>P n i j x) u hu hs k) (hs k)
    change (∑ j,‖fderiv ℝ (fun z=>rowPush
      (marginals (fun n i j=>P n i j z) u k) (fun i j=>P k i j z) j) x‖)≤_
    rw [sum_range_succ]
    exact H.trans (add_le_add_left ih _)

end
end R17

end

