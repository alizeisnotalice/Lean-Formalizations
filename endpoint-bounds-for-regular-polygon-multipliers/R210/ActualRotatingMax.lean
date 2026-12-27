module

public import R210.Basic
public import R248.ActualConvolution
public import R210.ActualRotatingVariation

/-! ## R210.ActualSpectralSupport -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def CompactFrequency (m:Symbol):Prop:=∃ R:ℝ,∀ ξ,ξ∉closedBall (0:Plane) R→m ξ=0

lemma integrable_of_support_ball {f:Plane→ℂ} (hf:MemLp f 2 volume)
    {R:ℝ} (hR:∀ ξ,ξ∉closedBall (0:Plane) R→f ξ=0):Integrable f:=by
  let K:=closedBall (0:Plane) R
  haveI : IsFiniteMeasure (volume.restrict K):=⟨by simpa [K] using (isCompact_closedBall (0:Plane) R).measure_lt_top (μ:=(volume:Measure Plane))⟩
  have H:MemLp f 2 (volume.restrict K):=hf.mono_measure Measure.restrict_le_self
  have H1:IntegrableOn f K:=memLp_one_iff_integrable.mp (H.mono_exponent (by norm_num))
  have h:K.indicator f=f:=by funext ξ;by_cases hx:ξ∈K;simp [hx];rw [indicator_of_notMem hx,hR ξ hx]
  rw [←h,integrable_indicator_iff measurableSet_closedBall]
  exact H1

def pointwiseT (m:Symbol) (f:L2) (x:Plane):ℂ:=
  𝓕⁻ (fun ξ=>m ξ*F f ξ) x

theorem compact_frequency_integrable (m:Symbol) (hm:CompactFrequency m) (f:L2):
    Integrable (fun ξ=>m ξ*F f ξ):=by
  obtain ⟨R,h⟩:=hm
  exact integrable_of_support_ball (frequency_mem m (F f)) (fun ξ hξ=>by rw [h ξ hξ,zero_mul])

theorem pointwiseT_continuous (m:Symbol) (hm:CompactFrequency m) (f:L2):Continuous (pointwiseT m f):=
  R493.fupInverse_continuous (compact_frequency_integrable m hm f)

theorem pointwiseT_ae (m:Symbol) (hm:CompactFrequency m) (f:L2):
    pointwiseT m f=ᵐ[volume] T m f:=
  R493.fupInverse_ae (compact_frequency_integrable m hm f) (frequency_mem m (F f))

theorem pointwiseT_bound (m:Symbol) (hm:CompactFrequency m) (f:L2) (x:Plane):
    ‖pointwiseT m f x‖≤∫ ξ,‖m ξ*F f ξ‖:=by
  unfold pointwiseT
  rw [Real.fourierInv_eq']
  apply norm_integral_le_of_norm_le (compact_frequency_integrable m hm f).norm
  filter_upwards with ξ
  simp [norm_smul,Complex.norm_exp]

lemma bandlimited_Lp4 {g:Plane→ℂ} (hG:MemLp g 2 volume) {C:ℝ} (hC:∀ x,‖g x‖≤C):
    MemLp g 4 volume:=by
  have htop:=memLp_top_of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)
  have hi:MemLp (g*g) 2 volume:=hG.mul htop
  have hsq:MemLp (fun x=>‖g x‖^(2:ℝ)) 2 volume:=by
    have H:=hi.norm
    convert H using 1
    funext x
    simp [Real.rpow_two,Pi.mul_apply,norm_mul,pow_two]
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  -- use exact rpow formula, with exponent four
  have he:eLpNorm (fun x=>‖g x‖^(2:ℝ)) 2 volume=(eLpNorm g 4 volume)^(2:ℝ):=by
    convert (eLpNorm_norm_rpow g hG.aestronglyMeasurable (p:=2) (q:=2) (μ:=(volume:Measure Plane)) (by norm_num :0<(2:ℝ))) using 1 <;> norm_num
  have H:=hsq.eLpNorm_lt_top
  rw [he] at H
  exact lt_top_iff_ne_top.mpr (fun htop'=>by rw [htop'] at H; simp at H)

theorem pointwiseT_Lp4 (m:Symbol) (hm:CompactFrequency m) (f:L2):
    MemLp (pointwiseT m f) 4 volume:=
  bandlimited_Lp4 ((Lp.memLp (T m f)).ae_eq (pointwiseT_ae m hm f).symm) (pointwiseT_bound m hm f)

lemma inverse_translate (w:Plane→ℂ) (x z:Plane):
    𝓕⁻ w (x-z)=𝓕⁻ (fun ξ=>Complex.exp ((↑(-2*Real.pi*inner ℝ ξ z):ℂ)*Complex.I)*w ξ) x:=by
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  congr 1
  funext ξ
  simp only [smul_eq_mul,inner_sub_right]
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

lemma actual_inv_conj (w:Plane→ℂ) (x:Plane):
    star (𝓕⁻ w x)=𝓕⁻ (fun ξ=>star (w (-ξ))) x:=by
  rw [←R493.actual_fourier_conj_inverse,Real.fourier_eq',Real.fourierInv_eq']
  rw [←integral_neg_eq_self (fun ξ:Plane=>Complex.exp ((↑(2*Real.pi*inner ℝ ξ x):ℂ)*Complex.I) • star (w (-ξ)))]
  congr 1
  funext ξ
  rw [inner_neg_left,neg_neg]
  congr 2
  push_cast
  ring

/-- Actual inverse Fourier transform of an L¹ convolution using the true
Fubini Fourier convolution identity (not a support assumption). -/
lemma inverse_convolution {w z:Plane→ℂ} (hw:Integrable w) (hwM:Measurable w)
    (hz:Integrable z) (hzM:Measurable z) (x:Plane):
    𝓕⁻ (R248.Actual.convolution w z) x=(𝓕⁻ w x)*(𝓕⁻ z x):=by
  have hfun (g:Plane→ℂ):𝓕⁻ g x=𝓕 g (-x):=by
    rw [Real.fourierInv_eq',Real.fourier_eq']
    congr 1
    funext ξ
    rw [inner_neg_right]
    congr 2
    push_cast
    ring
  rw [hfun,hfun,hfun,R248.Actual.convolution_fourier hw hwM hz hzM]

end
end R210.Actual

end

/-! ## R210.ActualRotatingMax -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma coord_tac_sq (θ:ℝ) (ξ:Plane):coord θ ξ^2+tac θ ξ^2=‖ξ‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  unfold coord tac
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma rotate_compact (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ u v:ℝ) (H:Bool):
    CompactFrequency (rotateSymbol β γ lam mu θ u v H):=by
  obtain ⟨Rβ,Bβ,Kβ,hRβ,hBβ0,hKβ0,hBβ,hzβ,hKβ⟩:=cutoff_constants β
  obtain ⟨Rγ,Bγ,Kγ,hRγ,hBγ0,hKγ0,hBγ,hzγ,hKγ⟩:=cutoff_constants γ
  have hRβ0:0≤Rβ:=by linarith
  have hRγ0:0≤Rγ:=by linarith
  refine ⟨Rβ*lam+Rγ*mu,?_⟩
  intro ξ h
  have hξ: Rβ*lam+Rγ*mu<‖ξ‖:=by
    have E:ξ∈closedBall (0:Plane) (Rβ*lam+Rγ*mu)↔‖ξ‖≤Rβ*lam+Rγ*mu:=by simp [Metric.mem_closedBall,dist_zero_right]
    exact lt_of_not_ge (fun hh=>h (E.mpr hh))
  change rotateWave β γ lam mu θ u v H ξ=0
  by_cases hβ:Rβ≤|tac θ ξ/lam|
  · unfold rotateWave wave
    rw [hzβ _ hβ];simp
  by_cases hγ:Rγ≤|coord θ ξ/mu|
  · unfold rotateWave wave
    rw [hzγ _ hγ];simp
  have hb:|tac θ ξ|<Rβ*lam:=by have H:=not_le.mp hβ; rw [abs_div,abs_of_pos hlam,div_lt_iff₀ hlam] at H; exact H
  have hc:|coord θ ξ|<Rγ*mu:=by have H:=not_le.mp hγ; rw [abs_div,abs_of_pos hmu,div_lt_iff₀ hmu] at H; exact H
  have hS:‖ξ‖≤ |tac θ ξ| + |coord θ ξ|:=by
    have Q:=coord_tac_sq θ ξ
    have hnn:0≤|tac θ ξ| + |coord θ ξ|:=by positivity
    have hnn':0≤‖ξ‖:=norm_nonneg _
    nlinarith [sq_abs (tac θ ξ),sq_abs (coord θ ξ),mul_nonneg (abs_nonneg (tac θ ξ)) (abs_nonneg (coord θ ξ))]
  linarith

def shift (lam mu θ u v:ℝ):Plane:=(u/lam)•tangent θ+(v/mu)•normal θ

lemma shift_inner (lam mu θ u v:ℝ) (ξ:Plane):
    inner ℝ ξ (shift lam mu θ u v)=u*(tac θ ξ/lam)+v*(coord θ ξ/mu):=by
  rw [shift,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have ht:inner ℝ ξ (tangent θ)=tac θ ξ:=(real_inner_comm _ _).trans (tangent_inner θ ξ)
  have hn:inner ℝ ξ (normal θ)=coord θ ξ:=(real_inner_comm _ _).trans (normal_inner θ ξ)
  rw [ht,hn]
  ring

lemma rotate_phase_product (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (ξ:Plane):
    rotateSymbol β γ lam mu θ u v H ξ=
    Complex.exp ((↑(-2*Real.pi*inner ℝ ξ (shift lam mu θ u v)):ℂ)*Complex.I)*
      rotateSymbol β γ lam mu θ 0 0 H ξ:=by
  change rotateWave β γ lam mu θ u v H ξ=_*rotateWave β γ lam mu θ 0 0 H ξ
  unfold rotateWave wave phase
  simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  rw [shift_inner]
  have E: ((↑(-2*Real.pi*(u*(tac θ ξ/lam)+v*(coord θ ξ/mu))):ℂ)*Complex.I)=
      (↑(-2*Real.pi*u*(tac θ ξ/lam)):ℂ)*Complex.I+(↑(-2*Real.pi*v*(coord θ ξ/mu)):ℂ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_add];ring

lemma rotate_translation (β γ:Cutoff) (lam mu θ u v:ℝ) (H:Bool) (f:L2) (x:Plane):
    pointwiseT (rotateSymbol β γ lam mu θ u v H) f x=
      pointwiseT (rotateSymbol β γ lam mu θ 0 0 H) f (x-shift lam mu θ u v):=by
  unfold pointwiseT
  rw [inverse_translate]
  have he : (fun ξ : Plane => (rotateSymbol β γ lam mu θ u v H).fn ξ * (F f) ξ) =
      (fun ξ : Plane => Complex.exp ((↑(-2*Real.pi*inner ℝ ξ (shift lam mu θ u v)):ℂ)*Complex.I)*
        ((rotateSymbol β γ lam mu θ 0 0 H).fn ξ * (F f) ξ)) := by
    funext ξ
    change rotateSymbol β γ lam mu θ u v H ξ * (F f) ξ = _
    rw [rotate_phase_product β γ lam mu θ u v H ξ]; ring
  rw [he]

def finiteMax (g:ℕ→Plane→ℝ):ℕ→Plane→ℝ
  | 0 => g 0
  | n+1 => fun x=>max (finiteMax g n x) (g (n+1) x)

lemma finiteMax_select (g:ℕ→Plane→ℝ) (M:ℕ) (x:Plane):∃ j≤M,finiteMax g M x=g j x:=by
  induction M with
  | zero=>exact ⟨0,le_rfl,rfl⟩
  | succ M ih=>
    obtain ⟨j,hj,he⟩:=ih
    rw [finiteMax]
    by_cases h:g (M+1) x≤finiteMax g M x
    · exact ⟨j,hj.trans (Nat.le_succ M),(max_eq_left h).trans he⟩
    · exact ⟨M+1,le_rfl,max_eq_right (le_of_not_ge h)⟩

lemma finiteMax_ge (g:ℕ→Plane→ℝ) {M j:ℕ} (hj:j≤M) (x:Plane):g j x≤finiteMax g M x:=by
  induction M with
  | zero=>
    have hj0:j=0:=by omega
    subst j
    exact le_rfl
  | succ M ih=>
    rw [finiteMax]
    by_cases h:j≤M
    · exact (ih h).trans (le_max_left _ _)
    · have he:j=M+1:=by omega
      subst j
      exact le_max_right _ _

lemma finiteMax_continuous (g:ℕ→Plane→ℝ) (hg:∀ j,Continuous (g j)) (M:ℕ):Continuous (finiteMax g M):=by
  induction M with
  | zero=>exact hg 0
  | succ M ih=>exact ih.max (hg (M+1))

def translatedMax (β γ:Cutoff) (lam mu u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):ℝ:=
  finiteMax (fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-shift lam mu (θ j) u v)‖) M x

lemma translatedMax_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    Continuous (translatedMax β γ lam mu u v H θ f M):=by
  unfold translatedMax
  apply finiteMax_continuous
  intro j
  exact ((pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f).comp
    (continuous_id.sub continuous_const)).norm

/-- Lemma 2.1, first inequality on the actual completed Fourier L² space,
including its genuine spatial translations. The list M+1 is indexed 0,...,M. -/
theorem actual_rotating_max (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu u v:ℝ),0 < lam→0 < mu→∀ H (θ:ℕ→ℝ),
    Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
    Integrable (fun x=>translatedMax β γ lam mu u v H θ f M x^2)∧
      (∫ x,translatedMax β γ lam mu u v H θ f M x^2)≤
        (C*(1 + |u| + |v|)*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨C,hC,h⟩:=actual_rotating_selector β γ
  refine ⟨C,hC,?_⟩
  intro lam mu u v hlam hmu H θ hm hθ M f
  apply h lam mu u v hlam hmu H θ hm hθ M f _ (translatedMax_continuous β γ hlam hmu u v H θ f M).aestronglyMeasurable
  have hAE:∀ᵐ x ∂(volume:Measure Plane),∀ j,
      pointwiseT (rotateSymbol β γ lam mu (θ j) u v H) f x=T (rotateSymbol β γ lam mu (θ j) u v H) f x:=by
    rw [ae_all_iff]
    intro j
    exact pointwiseT_ae _ (rotate_compact β γ hlam hmu (θ j) u v H) f
  filter_upwards [hAE] with x hx
  obtain ⟨j,hj,he⟩:=finiteMax_select (fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-shift lam mu (θ j) u v)‖) M x
  refine ⟨j,hj,?_⟩
  change finiteMax _ M x=_
  rw [he,←rotate_translation,hx j]

end
end R210.Actual

end
