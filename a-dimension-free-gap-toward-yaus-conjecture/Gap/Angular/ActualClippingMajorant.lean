module

public import Gap.Angular.SobolevClipping
public import Gap.Endpoint.ActualObstacleComparison
public import Gap.Geometry.GraphContractions

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Actual absolute value in the common density-weighted scalar (L²). -/
noncomputable def absoluteWeighted (f : Lp ℝ 2 (weighted ρ)) : Lp ℝ 2 (weighted ρ) :=
  ((Lp.memLp f).norm).toLp (fun x ↦ ‖f x‖)

theorem absoluteWeighted_ae (f : Lp ℝ 2 (weighted ρ)) :
    absoluteWeighted f =ᵐ[weighted ρ] fun x ↦ |f x| := by
  simpa only [absoluteWeighted,Real.norm_eq_abs] using ((Lp.memLp f).norm).coeFn_toLp

theorem weightedPhysicalResolvent_eq_obstacle (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (f : Lp ℝ 2 (weighted ρ)) :
    weightedPhysicalResolvent hn p h.1.continuous hs f =
      obstacleValueResolvent hn p h hs zero_lt_one f := by
  let u := (weightedGraphShift hn p h.1.continuous hs).symm f
  have hZ : obstacleZ p h s 1 u = f := by
    rw [obstacleZ,one_smul]
    change weightedH2Value p u + weightedH2X p h.1.continuous s u = f
    rw [← weightedGraphShift_apply hn p h.1.continuous hs]
    exact (weightedGraphShift hn p h.1.continuous hs).apply_symm_apply f
  change weightedH2Value p u = _
  rw [← hZ, obstacleValueResolvent_equation hn p h hs zero_lt_one]

theorem weightedPhysicalResolvent_mono_ae (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {f g : Lp ℝ 2 (weighted ρ)}
    (hfg : ∀ᵐ x ∂weighted ρ, f x ≤ g x) :
    ∀ᵐ x ∂weighted ρ,
      weightedPhysicalResolvent hn p h.1.continuous hs f x ≤
        weightedPhysicalResolvent hn p h.1.continuous hs g x := by
  simp_rw [weightedPhysicalResolvent_eq_obstacle hn p h hs]
  exact obstacleValueResolvent_mono hn p h hs zero_lt_one hfg

theorem weightedPhysicalResolvent_abs_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (f : Lp ℝ 2 (weighted ρ)) :
    ∀ᵐ x ∂weighted ρ, |weightedPhysicalResolvent hn p h.1.continuous hs f x| ≤
      weightedPhysicalResolvent hn p h.1.continuous hs (absoluteWeighted f) x := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  have hf : ∀ᵐ x ∂weighted ρ, f x ≤ absoluteWeighted f x :=
    (absoluteWeighted_ae f).mono fun x hx ↦ hx.symm ▸ le_abs_self _
  have hnf : ∀ᵐ x ∂weighted ρ, (-f) x ≤ absoluteWeighted f x := by
    filter_upwards [Lp.coeFn_neg f,absoluteWeighted_ae f] with x hx hy
    rw [hx,hy]
    exact neg_le_abs _
  have h₁ := weightedPhysicalResolvent_mono_ae hn p h hs hf
  have h₂ := weightedPhysicalResolvent_mono_ae hn p h hs hnf
  change ∀ᵐ x ∂weighted ρ, P (-f) x ≤ P (absoluteWeighted f) x at h₂
  rw [map_neg] at h₂
  filter_upwards [h₁,h₂,Lp.coeFn_neg (P f)] with x hx hy hz
  rw [hz, Pi.neg_apply] at hy
  exact abs_le.mpr ⟨by linarith only [hy],hx⟩

/-- Graph realization of the paper's positive majorant. -/
noncomputable def actualAmplitudeMajorant (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (a b c : RoundDomain n) : RoundDomain n :=
  let V := weightedH2Value p
  let R := weightedGraphShift hn p h.1.continuous hs
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  letI := h.2.2.1.1
  let a₀ := absoluteWeighted (V a)
  let b₀ := absoluteWeighted (V b)
  let c₀ := absoluteWeighted (V c)
  R.symm (Lp.const 2 (weighted ρ) 1 + (a₀ + (2 : ℝ) • b₀ + c₀) + P a₀ + P (P a₀))

theorem actualAmplitudeMajorant_order (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (a b c : RoundDomain n)
    (ha : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hb : weightedH2X p h.1.continuous s b = weightedH2Value p c) :
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let M := actualAmplitudeMajorant hn p h hs a b c
    (∀ᵐ y ∂weighted ρ, |V a y|+|V b y| ≤ V M y) ∧
      ∀ᵐ y ∂weighted ρ, -(V M y) ≤ X M y := by
  letI := h.2.2.1.1
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let R := weightedGraphShift hn p h.1.continuous hs
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let a₀ := absoluteWeighted (V a)
  let b₀ := absoluteWeighted (V b)
  let c₀ := absoluteWeighted (V c)
  let one := Lp.const 2 (weighted ρ) (1:ℝ)
  let F := one + (a₀ + (2 : ℝ) • b₀ + c₀) + P a₀ + P (P a₀)
  let M := actualAmplitudeMajorant hn p h hs a b c
  have hRa : R a = V a + V b := by rw [weightedGraphShift_apply,ha]
  have hRb : R b = V b + V c := by rw [weightedGraphShift_apply,hb]
  have hPa : P (V a+V b) = V a := by
    rw [← hRa]
    exact congrArg V (R.symm_apply_apply a)
  have hPb : P (V b+V c) = V b := by
    rw [← hRb]
    exact congrArg V (R.symm_apply_apply b)
  have hPM : V M = P F := rfl
  have hRM : V M + X M = F := by
    rw [← weightedGraphShift_apply hn p h.1.continuous hs]
    exact R.apply_symm_apply F
  have hNon (f : Lp ℝ 2 (weighted ρ)) (hf : ∀ᵐ y ∂weighted ρ, 0 ≤ f y) :
      ∀ᵐ y ∂weighted ρ, 0 ≤ P f y := by
    have h₀ : ∀ᵐ y ∂weighted ρ, (0 : Lp ℝ 2 (weighted ρ)) y ≤ f y := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (weighted ρ), hf] with y hy hfy
      rwa [hy]
    have hm := weightedPhysicalResolvent_mono_ae hn p h hs h₀
    change ∀ᵐ y ∂weighted ρ, P 0 y ≤ P f y at hm
    simp only [map_zero] at hm
    filter_upwards [hm,Lp.coeFn_zero ℝ 2 (weighted ρ)] with y hy h0
    rwa [h0] at hy
  have hAbsNon (f : Lp ℝ 2 (weighted ρ)) : ∀ᵐ y ∂weighted ρ, 0 ≤ absoluteWeighted f y :=
    (absoluteWeighted_ae f).mono (fun _ hy ↦ hy.symm ▸ abs_nonneg _)
  have hTriangle (f g : Lp ℝ 2 (weighted ρ)) : ∀ᵐ y ∂weighted ρ,
      absoluteWeighted (f+g) y ≤ (absoluteWeighted f+absoluteWeighted g) y := by
    filter_upwards [absoluteWeighted_ae (f+g),absoluteWeighted_ae f,absoluteWeighted_ae g,
      Lp.coeFn_add f g,Lp.coeFn_add (absoluteWeighted f) (absoluteWeighted g)] with y hy hf hg hfg hsum
    rw [hy, hfg, hsum, Pi.add_apply, Pi.add_apply, hf, hg]
    exact abs_add_le _ _
  have hBoundA := (weightedPhysicalResolvent_abs_le hn p h hs (V a+V b)).mp
    ((weightedPhysicalResolvent_mono_ae hn p h hs (hTriangle (V a) (V b))).mono
      (fun y hy hx ↦ hx.trans hy))
  have hBoundB := (weightedPhysicalResolvent_abs_le hn p h hs (V b+V c)).mp
    ((weightedPhysicalResolvent_mono_ae hn p h hs (hTriangle (V b) (V c))).mono
      (fun y hy hx ↦ hx.trans hy))
  change ∀ᵐ y ∂weighted ρ, |P (V a+V b) y| ≤ P (a₀+b₀) y at hBoundA
  change ∀ᵐ y ∂weighted ρ, |P (V b+V c) y| ≤ P (b₀+c₀) y at hBoundB
  rw [hPa,map_add] at hBoundA
  rw [hPb,map_add] at hBoundB
  have hOne : P one = one := weighted_resolvent_one hn h p hs
  have hSum : V M = one + (P a₀ + (2 : ℝ) • P b₀ + P c₀) + P (P a₀) + P (P (P a₀)) := by
    rw [hPM]
    simp only [F,map_add,map_smul,hOne]
  refine ⟨?_,?_⟩
  · rw [hSum]
    filter_upwards [hBoundA,hBoundB,Lp.coeFn_add (P a₀) (P b₀),Lp.coeFn_add (P b₀) (P c₀),
      Lp.coeFn_add (one + (P a₀ + (2 : ℝ) • P b₀ + P c₀) + P (P a₀)) (P (P (P a₀))),
      Lp.coeFn_add (one + (P a₀ + (2 : ℝ) • P b₀ + P c₀)) (P (P a₀)),
      Lp.coeFn_add one (P a₀ + (2 : ℝ) • P b₀ + P c₀),
      Lp.coeFn_add (P a₀ + (2 : ℝ) • P b₀) (P c₀),
      Lp.coeFn_add (P a₀) ((2 : ℝ) • P b₀),Lp.coeFn_smul (2 : ℝ) (P b₀),
      Lp.coeFn_const 2 (weighted ρ) (1 : ℝ),
      hNon _ (hNon _ (hAbsNon (V a))), hNon _ (hNon _ (hNon _ (hAbsNon (V a))))] with y
      hα hβ hα' hβ' hO₁ hO₂ hO₃ hO₄ hO₅ h₂ h1 hPa2 hPa3
    have hone : one y = 1 := h1
    rw [hα',Pi.add_apply] at hα
    rw [hβ',Pi.add_apply] at hβ
    simp only [hO₁,hO₂,hO₃,hO₄,hO₅,Pi.add_apply,h₂,Pi.smul_apply,hone,
      smul_eq_mul]
    linarith only [hα,hβ,hPa2,hPa3]
  · have hF : ∀ᵐ y ∂weighted ρ, 0 ≤ F y := by
      filter_upwards [hAbsNon (V a),hAbsNon (V b),hAbsNon (V c),
        hNon _ (hAbsNon (V a)),hNon _ (hNon _ (hAbsNon (V a))),
        Lp.coeFn_add (one + (a₀+(2 : ℝ) • b₀+c₀) + P a₀) (P (P a₀)),
        Lp.coeFn_add (one + (a₀+(2 : ℝ) • b₀+c₀)) (P a₀),Lp.coeFn_add one (a₀+(2 : ℝ) • b₀+c₀),
        Lp.coeFn_add (a₀+(2 : ℝ) • b₀) c₀,Lp.coeFn_add a₀ ((2 : ℝ) • b₀),
        Lp.coeFn_smul (2 : ℝ) b₀,Lp.coeFn_const 2 (weighted ρ) (1 : ℝ)] with
        y hA hB hC hPa' hPa'' hO₁ hO₂ hO₃ hO₄ hO₅ h₂ h1
      have hone : one y = 1 := h1
      simp only [F,hO₁,hO₂,hO₃,hO₄,hO₅,Pi.add_apply,h₂,Pi.smul_apply,hone,
        smul_eq_mul]
      linarith only [hA,hB,hC,hPa',hPa'']
    rw [← hRM] at hF
    filter_upwards [hF,Lp.coeFn_add (V M) (X M)] with y hy hy'
    rw [hy',Pi.add_apply] at hy
    linarith only [hy]

end YauGap.Selection
