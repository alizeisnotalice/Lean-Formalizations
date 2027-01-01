module

public import Gap.Endpoint.ActivationProfiles
public import Gap.Endpoint.FiveFactorHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport Limit
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The nested initial cutoffs can be chosen within the published
regions by fixed rational endpoints. The operand profiles agree with
the exact base activation on the physical bounded variables. -/
theorem exists_explicit_nested_recovery_eta {b R : ℝ} (_hb₀ : 0 ≤ b) (hb : b < 1/16) (hR : 1 ≤ R) :
    ∃ cost₀ cost₁ cost₂ : ℝ → ℝ → ℝ → ℝ,
      ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
        i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b → (Q.component i).M ≤ R →
        (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
        ∀ {T t : ℝ}, (B : Transport.Range Q (1/256) 64 T) → t ∈ Ioc 0 T →
          let O := Q.component i
          let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
          let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
            (resolvedClippedInput p (2*O.b) O.u)
          ∃ W : NestedBaseActivation Q (1/256) 64 t (Q.c i*(1/8-b)^4),
            W.cost₀ = cost₀ O.M O.ε (Q.c i) ∧ W.cost₁ = cost₁ O.M O.ε (Q.c i) ∧
            W.cost₂ = cost₂ O.M O.ε (Q.c i) ∧
            W.w₀.value = (fun y => activationPlateau (1/8) (1/4) 10 16 (Q.scale t y/s)*
              activationPlateau (1/4) (5/16) R (R+1) (roundH2Value O.u y)*
              activationPlateau (1/4) (5/16) R (R+1) (roundH2Value F y)) := by
  let ψA := activationPlateau (3/32) (1/8) R (R+1)
  let ψ₀ := activationPlateau (1/4) (5/16) R (R+1)
  let ψ₁ := activationPlateau (3/16) (1/4) R (R+1)
  let ψ₂ := activationPlateau (1/8) (3/16) R (R+1)
  let φ₀ := activationPlateau (1/8) (1/4) 10 16
  let φ₁ := activationPlateau (1/16) (1/8) 16 24
  let φ₂ := activationPlateau (1/32) (1/16) 24 40
  let a := (1/8:ℝ)-b
  let a₀ := (3/32:ℝ)-b
  have ha : 0 < a := by unfold a; linarith only [hb]
  have ha₀ : 0 < a₀ := by unfold a₀; linarith only [hb]
  have hR' : R < R+1 := by linarith only
  have hsmooth (l₁ l₂ : ℝ) : ContDiff ℝ 2 (activationPlateau l₁ l₂ R (R+1)) :=
    (activationPlateau_smooth ..).of_le (by simp)
  have hA0 : ∀ x ≤ b+a₀, ψA x = 0 := fun x hx =>
    activationPlateau_zero_left (by norm_num) (by unfold a₀ at hx; linarith only [hx])
  have hA1 : ∀ x ∈ Icc (b+a) R, ψA x = 1 := fun x hx =>
    activationPlateau_one (by norm_num) hR' ⟨by have := hx.1; unfold a at this; linarith only [this],hx.2⟩
  have hCut {l r x : ℝ} (hl : 1/8 ≤ l) (hlr : l < r) (hx : x ≤ b+a) :
      activationPlateau l r R (R+1) x = 0 :=
    activationPlateau_zero_left hlr (by unfold a at hx; linarith only [hx,hl])
  have hBand {l b c r x : ℝ} (hl : 1/32 ≤ l) (hr : r ≤ 40) (hlb : l < b) (hcr : c < r)
      (hx : x ∉ Icc (1/32:ℝ) 40) :
      activationPlateau l b c r x = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := activationPlateau_support hlb hcr hn
    exact hx ⟨hl.trans h₁.le,h₂.le.trans hr⟩
  obtain ⟨C₀,hC₀,hW₀⟩ := actual_exact_base_factors_heat (c := 1/256) (ci := 1/128) (di := 1/32) (Di := 40) (Ci := 48) (C := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha ha₀
    (φ := φ₀) (ψ := ψ₀) (ψ₀ := ψA) (θ := ψ₀) (activationPlateau_smooth ..)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => hBand (l := 1/8) (b := 1/4) (c := 10) (r := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx)
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x)
    (fun _ hx => hCut (l := 1/4) (r := 5/16) (by norm_num) (by norm_num) hx) (hsmooth ..)
    (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x) hA0 hA1
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (m := 1/8) (by norm_num)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => activationPlateau_zero_left (by norm_num)
      (hx.trans (by norm_num : (1:ℝ)/8 ≤ 1/4)))
  obtain ⟨C₁,hC₁,hW₁⟩ := actual_exact_base_factors_heat (c := 1/256) (ci := 1/128) (di := 1/32) (Di := 40) (Ci := 48) (C := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha ha₀
    (φ := φ₁) (ψ := ψ₁) (ψ₀ := ψA) (θ := ψ₁) (activationPlateau_smooth ..)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => hBand (l := 1/16) (b := 1/8) (c := 16) (r := 24)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx)
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x)
    (fun _ hx => hCut (l := 3/16) (r := 1/4) (by norm_num) (by norm_num) hx) (hsmooth ..)
    (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x) hA0 hA1
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (m := 1/8) (by norm_num)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => activationPlateau_zero_left (by norm_num)
      (hx.trans (by norm_num : (1:ℝ)/8 ≤ 3/16)))
  obtain ⟨C₂,hC₂,hW₂⟩ := actual_exact_base_factors_heat (c := 1/256) (ci := 1/128) (di := 1/32) (Di := 40) (Ci := 48) (C := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha ha₀
    (φ := φ₂) (ψ := ψ₂) (ψ₀ := ψA) (θ := ψ₂) (activationPlateau_smooth ..)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => hBand (l := 1/32) (b := 1/16) (c := 24) (r := 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx)
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x)
    (fun _ hx => hCut (l := 1/8) (r := 3/16) (by norm_num) (by norm_num) hx) (hsmooth ..)
    (activationPlateau_compact (by norm_num) hR') (by intro x; exact activationPlateau_between _ _ _ _ x) hA0 hA1
    (hsmooth ..) (activationPlateau_compact (by norm_num) hR') (m := 1/8) (by norm_num)
    (by intro x; exact activationPlateau_between _ _ _ _ x) (fun _ hx => activationPlateau_zero_left (by norm_num) hx)
  refine ⟨C₀,C₁,C₂,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hbO hOR hX T t B ht
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
    (resolvedClippedInput p (2*O.b) O.u)
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hOC : ∀ᵐ y ∂round n, roundH2Value O.u y ≤ R := by
    filter_upwards [hAC.ae_le (commonObstacle_weight_bounds O B.hs.le),
      hAC.ae_le (p.volumeToWeighted_ae (roundH2Value O.u))] with y hy hRep
    exact (hRep ▸ hy).trans hOR
  have hFC : ∀ᵐ y ∂round n, roundH2Value F y ≤ R :=
    ((actual_resolvent_bounded_laplacian hn p h B.hs (half_pos O.ε_pos) _
      (commonObstacle_resolved_input_bounds O B.hs.le)).2).mono fun y hy => hy.1.2.trans hOR
  obtain ⟨w₀,h₀,_,hB₀⟩ := hW₀ Q hi hε hbO hOR hX B ht
  obtain ⟨w₁,h₁,_,hB₁⟩ := hW₁ Q hi hε hbO hOR hX B ht
  obtain ⟨w₂,h₂,hS₂,hB₂⟩ := hW₂ Q hi hε hbO hOR hX B ht
  let W : NestedBaseActivation Q (1/256) 64 t (Q.c i*a^4) :=
    { w₀ := w₀, w₁ := w₁, w₂ := w₂
      cost₀ := C₀ O.M O.ε (Q.c i), cost₁ := C₁ O.M O.ε (Q.c i), cost₂ := C₂ O.M O.ε (Q.c i)
      nonneg₀ := hC₀ O.M_nonneg O.ε_pos (Q.positive i hi)
      nonneg₁ := hC₁ O.M_nonneg O.ε_pos (Q.positive i hi)
      nonneg₂ := hC₂ O.M_nonneg O.ε_pos (Q.positive i hi)
      budget₀ := hB₀, budget₁ := hB₁, budget₂ := hB₂
      nested₀ := by
        filter_upwards [hOC,hFC] with y hyU hyF hne
        rw [h₀] at hne
        rw [h₁]
        obtain ⟨hprod,hPf⟩ := mul_ne_zero_iff.mp hne
        obtain ⟨hPv,hPu⟩ := mul_ne_zero_iff.mp hprod
        have hV := activationPlateau_support (by norm_num) (by norm_num) hPv
        have hU := activationPlateau_support (by norm_num : (1:ℝ)/4 < 5/16) hR' hPu
        have hF := activationPlateau_support (by norm_num : (1:ℝ)/4 < 5/16) hR' hPf
        change φ₁ (Q.scale t y/s)*ψ₁ (roundH2Value O.u y)*ψ₁ (roundH2Value F y) = 1
        rw [show φ₁ (Q.scale t y/s) = 1 from
          activationPlateau_one (by norm_num) (by norm_num) ⟨hV.1.le,hV.2.le⟩,
          show ψ₁ (roundH2Value O.u y) = 1 from
            activationPlateau_one (by norm_num) hR' ⟨hU.1.le,hyU⟩,
          show ψ₁ (roundH2Value F y) = 1 from
            activationPlateau_one (by norm_num) hR' ⟨hF.1.le,hyF⟩,one_mul,one_mul]
      nested₁ := by
        filter_upwards [hOC,hFC] with y hyU hyF hne
        rw [h₁] at hne
        rw [h₂]
        obtain ⟨hprod,hPf⟩ := mul_ne_zero_iff.mp hne
        obtain ⟨hPv,hPu⟩ := mul_ne_zero_iff.mp hprod
        have hV := activationPlateau_support (by norm_num) (by norm_num) hPv
        have hU := activationPlateau_support (by norm_num) hR' hPu
        have hF := activationPlateau_support (by norm_num) hR' hPf
        change φ₂ (Q.scale t y/s)*ψ₂ (roundH2Value O.u y)*ψ₂ (roundH2Value F y) = 1
        rw [show φ₂ (Q.scale t y/s) = 1 from
          activationPlateau_one (by norm_num) (by norm_num) ⟨hV.1.le,hV.2.le⟩,
          show ψ₂ (roundH2Value O.u y) = 1 from
            activationPlateau_one (by norm_num) hR' ⟨hU.1.le,hyU⟩,
          show ψ₂ (roundH2Value F y) = 1 from
            activationPlateau_one (by norm_num) hR' ⟨hF.1.le,hyF⟩,one_mul,one_mul]
      outer := by
        filter_upwards [hS₂] with y hy hne
        obtain ⟨hBand,_,_,hWeight⟩ := hy hne
        exact ⟨⟨(mul_le_mul_of_nonneg_right (by norm_num) B.hs.le).trans hBand.1,
          hBand.2.trans (mul_le_mul_of_nonneg_right (by norm_num) B.hs.le)⟩,hWeight⟩ }
  exact ⟨W,rfl,rfl,rfl,h₀⟩

end YauGap.Endpoint
