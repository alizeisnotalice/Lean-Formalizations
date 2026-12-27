module

public import R17.MovingBall
public import R136.ActualDifferentiation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! ## R17.BallBands -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Pointwise
noncomputable section
set_option maxHeartbeats 1500000

variable {d : ℕ} [Nonempty (Fin d)]

/-- Rescaled literal signed Euclidean ball average. -/
def unitAvg (g : X d → ℝ) (c : X d) (r : ℝ) : ℝ :=
  R136.ballAvg (fun u => g (c + r • u)) 0 1

/-- Exact change of variables (no positivity assumption on the integrand). -/
theorem unitAvg_eq_ballAvg (g : X d → ℝ) (c : X d)
    {r : ℝ} (hr : 0 < r) : unitAvg g c r = R136.ballAvg g c r := by
  unfold unitAvg R136.ballAvg
  have htrans : ∫ y in ball c r, g y ∂volume =
      ∫ w in ball (0 : X d) r, g (c+w) ∂volume := by
    have hm := measurePreserving_add_left (volume : Measure (X d)) c
    have hpre : (fun w => c+w) ⁻¹' ball c r = ball 0 r := by
      ext w; simp [mem_ball, dist_eq_norm]
    have h := hm.setIntegral_preimage_emb (measurableEmbedding_addLeft c) g (ball c r)
    rw [hpre] at h
    exact h.symm
  have hball : r • ball (0 : X d) 1 = ball 0 r := by
    rw [_root_.smul_ball hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (X d))
    (fun w => g (c+w)) (ball 0 1) hr
  simp only [finrank_euclideanSpace_fin, hball, smul_eq_mul] at hscale
  have hv : (volume (ball c r)).toReal =
      r^d * (volume (ball (0:X d) 1)).toReal := by
    rw [R136.volume_ball_scale c hr, R136.unitVolume]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [htrans, hv, hscale]
  have hp := pow_pos hr d
  field_simp [hp.ne']

lemma unitVolume_real_pos (d : ℕ) :
    0 < (volume (ball (0 : X d) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

lemma continuous_unitAvg (g : X d → ℝ) (hg : Continuous g) :
    Continuous (fun p : X d × ℝ => unitAvg g p.1 p.2) := by
  unfold unitAvg R136.ballAvg
  have hSet : ball (0 : X d) 1 =ᵐ[(volume : Measure (X d))] closedBall 0 1 := by
    exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hI : (fun p : X d × ℝ =>
      ∫ u in ball (0 : X d) 1, g (p.1+p.2 • u) ∂volume) =
      fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, g (p.1+p.2 • u) ∂volume := by
    funext p
    exact setIntegral_congr_set hSet
  have hc : Continuous (fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, g (p.1+p.2 • u) ∂volume) := by
    apply continuous_parametric_integral_of_continuous (μ := (volume : Measure (X d)))
      (f := fun p : X d × ℝ => fun u : X d => g (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
    fun_prop
  rw [← hI] at hc
  exact hc.div_const _

lemma unitAvg_lipschitz_center {g : X d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (r : ℝ) :
    LipschitzWith K (fun c => unitAvg g c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ : IntegrableOn (fun u : X d => g (x+r • u)) (ball 0 1) volume :=
    ((show Continuous (fun u : X d => g (x+r • u)) from hg.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
  have h₂ : IntegrableOn (fun u : X d => g (y+r • u)) (ball 0 1) volume :=
    ((show Continuous (fun u : X d => g (y+r • u)) from hg.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1)).mono_set ball_subset_closedBall
  change |unitAvg g x r-unitAvg g y r| ≤ (K:ℝ)*dist x y
  refine (R136.ballAvg_sub_abs_le h₁ h₂).trans ?_
  have hmono :
      (∫ u in ball (0:X d) 1, |g (x+r • u)-g (y+r • u)| ∂volume) ≤
        ∫ _u in ball (0:X d) 1, (K:ℝ)*dist x y ∂volume := by
    apply setIntegral_mono_on (h₁.sub h₂).abs (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball
    intro u hu
    simpa [Real.dist_eq, dist_add_right] using hg.dist_le_mul (x+r • u) (y+r • u)
  apply (div_le_iff₀ (unitVolume_real_pos d)).mpr
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm
    (volume (ball (0:X d) 1)).toReal] at hmono
  exact hmono

/-- Actual signed restricted-radius aperture average, parameterized by all
allowed center offsets b, not by a discretization. -/
def bandParam (J : Set ℝ) (α : ℝ) : Set (ℝ × X d) :=
  J ×ˢ closedBall (0 : X d) α

def bandValue (g : X d → ℝ) (x : X d) (p : ℝ × X d) : ℝ :=
  unitAvg g (x-p.1 • p.2) p.1

def signedBand (J : Set ℝ) (α : ℝ) (g : X d → ℝ) (x : X d) : ℝ :=
  sSup (bandValue g x '' bandParam (d:=d) J α)

theorem bandValue_continuous (g : X d → ℝ) (hg : Continuous g) (x : X d) :
    Continuous (bandValue g x) := by
  unfold bandValue
  exact (continuous_unitAvg g hg).comp (show Continuous (fun p : ℝ × X d => (x-p.1 • p.2,p.1)) by fun_prop)

lemma bandParam_compact {J : Set ℝ} (hJ : IsCompact J) (α : ℝ) :
    IsCompact (bandParam (d:=d) J α) :=
  hJ.prod (isCompact_closedBall 0 α)

lemma bandParam_nonempty {J : Set ℝ} (hJ : J.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
    (bandParam (d:=d) J α).Nonempty :=
  hJ.prod ⟨0, by simpa using hα⟩

lemma band_bddAbove (g : X d → ℝ) (hg : Continuous g) {J : Set ℝ} (hJ : IsCompact J)
    (α : ℝ) (x : X d) :
    BddAbove (bandValue g x '' bandParam (d:=d) J α) :=
  (bandParam_compact hJ α).bddAbove_image (bandValue_continuous g hg x).continuousOn

lemma band_ge_value (g : X d → ℝ) (hg : Continuous g) {J : Set ℝ} (hJ : IsCompact J)
    (α : ℝ) (x : X d) {p : ℝ × X d} (hp : p∈bandParam J α) :
    bandValue g x p ≤ signedBand J α g x :=
  le_csSup (band_bddAbove g hg hJ α x) ⟨p,hp,rfl⟩

/-- A maximizing pair exists for every actual x and any nonempty compact
radius band with nonnegative aperture. No regularity is assumed of the
set of maximizing parameters. -/
theorem band_exists_maximizer (g : X d → ℝ) (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (x : X d) :
    ∃ p ∈ bandParam J α, signedBand J α g x = bandValue g x p := by
  obtain ⟨p,hp,hm⟩ := (bandParam_compact (d:=d) hJ α).exists_isMaxOn
    (bandParam_nonempty hJn hα) (bandValue_continuous g hg x).continuousOn
  refine ⟨p,hp,le_antisymm ?_ (band_ge_value g hg hJ α x hp)⟩
  apply csSup_le ((bandParam_nonempty (d:=d) hJn hα).image _)
  rintro t ⟨q,hq,rfl⟩
  exact hm hq

/-- Genuine all-center signed band is Lipschitz whenever the input is
Lipschitz, with the SAME constant. -/
theorem signedBand_lipschitz {g : X d → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) : LipschitzWith K (signedBand J α g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have haux : ∀ a b : X d, signedBand J α g a-signedBand J α g b ≤ (K:ℝ)*dist a b := by
    intro a b
    obtain ⟨p,hp,ha⟩ := band_exists_maximizer g hg.continuous hJ hJn hα a
    have hb := band_ge_value g hg.continuous hJ α b hp
    have hc := (unitAvg_lipschitz_center hg p.1).dist_le_mul (a-p.1 • p.2) (b-p.1 • p.2)
    have hcd : bandValue g a p-bandValue g b p ≤ (K:ℝ)*dist a b := by
      unfold bandValue
      have hh : |unitAvg g (a-p.1 • p.2) p.1-unitAvg g (b-p.1 • p.2) p.1| ≤
          (K:ℝ)*dist a b := by simpa [Real.dist_eq, dist_sub_right] using hc
      exact (le_abs_self _).trans hh
    rw [ha]
    linarith
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have h := haux y x
    rw [dist_comm] at h
    linarith
  · exact haux x y

/-- At any actual maximizing pair, the same average is available at every
point of the genuine containing closed ball. -/
theorem band_maximizer_body_min (g : X d → ℝ) (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) {α : ℝ} {x : X d} {p : ℝ × X d}
    (hp : p∈bandParam J α) (hr : 0< p.1)
    (hm : signedBand J α g x = bandValue g x p) :
    ∀ y ∈ closedBall (x-p.1 • p.2) (p.1*α), signedBand J α g x≤ signedBand J α g y := by
  intro y hy
  let c := x-p.1 • p.2
  let b' := p.1⁻¹ • (y-c)
  have hb' : ‖b'‖ ≤ α := by
    rw [show b' = p.1⁻¹ • (y-c) by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have h : ‖y-c‖≤ p.1*α := by simpa [mem_closedBall,dist_eq_norm,c] using hy
    apply (inv_mul_le_iff₀ hr).mpr h
  let p' : ℝ × X d := (p.1,b')
  have hp' : p'∈bandParam J α := ⟨hp.1,by simpa [p',mem_closedBall,dist_zero_right] using hb'⟩
  have havg : bandValue g y p' = bandValue g x p := by
    unfold bandValue
    have hcenter : y-p.1 • b' = c := by
      simp [b', smul_smul, hr.ne']
    simpa [p',c] using congrArg (fun t => unitAvg g t p.1) hcenter
  rw [hm,←havg]
  exact band_ge_value g hg hJ α y hp'

end
end R17

end

/-! ## R17.BallBandGradient -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {d : ℕ} [Nonempty (Fin d)]

/-- The actual gradient of a finite-radius band at a nonzero gradient point is
the inward supporting normal of EVERY actual maximizing ball of centers. -/
theorem band_maximizer_normal {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) {α : ℝ} (hα : 0<α)
    {x p : X d} (hgrad : HasGradientAt (signedBand J α g) p x) (hpn : p≠0)
    {par : ℝ × X d} (hp : par∈bandParam J α) (hr : 0< par.1)
    (hm : signedBand J α g x=bandValue g x par) :
    x-(x-par.1 • par.2)=(-(par.1*α/‖p‖)) • p := by
  let c := x-par.1 • par.2
  let ρ := par.1*α
  have hc : x-c=par.1 • par.2 := by dsimp [c]; abel
  have hb : ‖x-c‖≤ρ := by
    rw [hc,norm_smul, Real.norm_of_nonneg hr.le]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have ht := hp.2
    simpa [bandParam,mem_closedBall,dist_zero_right] using ht
  have hx : x∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hb
  have hmin : ∀ y∈closedBall c ρ, signedBand J α g x≤ signedBand J α g y :=
    band_maximizer_body_min g hg hJ hp hr hm
  have hsup : ∀ z : X d, ‖z‖≤ρ → 0≤@inner ℝ _ _ p (z-(x-c)) := by
    intro z hz
    have hy : c+z∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hz
    have H := gradient_body_support hx hy (convex_closedBall c ρ) hmin hgrad
    have he : c+z-x=z-(x-c) := by abel
    rw [←he]
    exact H
  exact ball_support_point (mul_pos hr hα) hpn hb hsup

/-- Geometric no-rise part of the one-sided ordering in Lemma 3.1:
at a later actual maximizing point and a negative directional derivative,
move the earlier point into the same ball of admissibility. -/
theorem band_order_backward {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    (rmin : ℝ) (hrmin : 0< rmin) (hsub : J⊆Set.Ici rmin)
    {α : ℝ} (hα : 0<α)
    {x p w : X d} (hgrad : HasGradientAt (signedBand J α g) p x)
    (hp : p≠0) (hw : ‖w‖=1) {η t : ℝ} (hη : 0≤η) (ht : 0≤ t)
    (ht' : t≤2*rmin*α*η)
    (hn : @inner ℝ _ _ p w≤ -η*‖p‖) :
    signedBand J α g x≤ signedBand J α g (x-t • w) := by
  obtain ⟨par,hpar,hm⟩ := band_exists_maximizer g hg hJ hJn hα.le x
  have ha : rmin≤ par.1:=hsub hpar.1
  have hr : 0< par.1:=hrmin.trans_le ha
  have ht'' : t≤2*(par.1*α)*η := by
    have hmul : 2*rmin*α*η≤2*par.1*α*η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hα.le) hη
    linarith
  have hnrm := band_maximizer_normal hg hJ hα hgrad hp hpar hr hm
  have hback := ball_backward_segment (ρ:=par.1*α) (η:=η) (t:=t)
    (mul_pos hr hα) hη ht ht'' hp hw hn
  have hmem : x-t • w∈closedBall (x-par.1 • par.2) (par.1*α) := by
    rw [mem_closedBall,dist_eq_norm]
    have he : x-t • w-(x-par.1 • par.2)=x-(x-par.1 • par.2)-t • w := by abel
    rw [he,hnrm]
    exact hback
  exact band_maximizer_body_min g hg hJ hpar hr hm _ hmem

/-- Differentiability a.e. for the actual (continuum-parameter) signed band. -/
theorem signedBand_ae_differentiable {g : X d→ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {J : Set ℝ} (hJ : IsCompact J)
    (hJn : J.Nonempty) {α : ℝ} (hα : 0≤α) :
    ∀ᵐ x ∂(volume : Measure (X d)), DifferentiableAt ℝ (signedBand J α g) x :=
  (signedBand_lipschitz hg hJ hJn hα).ae_differentiableAt

/-- Equality of gradients for an actual active component of a maximum,
as used in §5's maximizing-component argument. -/
theorem equal_gradient_of_touching {G H : X d→ℝ} {x p q : X d}
    (hG : HasGradientAt G p x) (hH : HasGradientAt H q x)
    (h : ∀ y,G y≥ H y) (hx : G x=H x) : p=q := by
  have hm : IsLocalMin (fun y=>G y-H y) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ)
    · apply isMinOn_iff.mpr
      intro y _
      rw [hx,sub_self]
      exact sub_nonneg.mpr (h y)
    · exact univ_mem
  have hder := hm.hasFDerivAt_eq_zero (hG.hasFDerivAt.sub hH.hasFDerivAt)
  have hh : InnerProductSpace.toDual ℝ (X d) p =
      InnerProductSpace.toDual ℝ (X d) q := sub_eq_zero.mp hder
  exact (InnerProductSpace.toDual ℝ (X d)).injective hh

end
end R17

end
