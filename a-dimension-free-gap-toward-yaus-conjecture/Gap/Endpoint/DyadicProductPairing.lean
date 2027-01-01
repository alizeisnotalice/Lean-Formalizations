module

public import Gap.Endpoint.DyadicMixedForms

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Exact signed product pairing over the round or stress measure and
the actual untruncated time bracket. -/
theorem dyadic_product_pairing (μ : Measure X) [SFinite μ] (I : Finset ℕ) (T : ℝ)
    {F : X × (ℕ × ℝ) → V} (hF : MemLp F 2 (μ.prod (dyadicLogTime I T)))
    (S : Set (X × (ℕ × ℝ))) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ, dyadicLogTime I T {t : ℕ × ℝ | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂μ.prod (dyadicLogTime I T), z ∉ S → F z=0)
    {g : X → V} (hg : MemLp g 2 μ) (q : ℕ × ℝ → X → V)
    (hQ : ∀ᵐ t ∂dyadicLogTime I T, q t =ᵐ[μ] fun x => F (x,t)) :
    Integrable (fun z => ⟪g z.1,F z⟫_ℝ) (μ.prod (dyadicLogTime I T)) ∧
      (∫ z,⟪g z.1,F z⟫_ℝ ∂μ.prod (dyadicLogTime I T)) =
        ∑ i ∈ I,∫ t,∫ x,⟪g x,q (i,t) x⟫_ℝ ∂μ ∂logTime T := by
  let ν := dyadicLogTime I T
  let H (z : X × (ℕ × ℝ)) := ⟪g z.1,F z⟫_ℝ
  have hH : Integrable H (μ.prod ν) := by
    have he := (Measure.quasiMeasurePreserving_fst (ν := ν)).ae hg.coeFn_toLp
    refine (overlap_product_inner_integrable μ ν hF S hS hO hSupp (hg.toLp _)).congr ?_
    filter_upwards [he] with y hy
    exact congrArg (fun v : V => ⟪v,F y⟫_ℝ) hy
  have he : (fun t => ∫ x,H (x,t) ∂μ) =ᵐ[ν] fun t => ∫ x,⟪g x,q t x⟫_ℝ ∂μ := by
    filter_upwards [hQ] with t ht
    exact integral_congr_ae (ht.mono fun x hx => congrArg (fun v : V => ⟪g x,v⟫_ℝ) hx.symm)
  exact ⟨hH,(integral_prod_symm H hH).trans ((integral_congr_ae he).trans
    (integral_dyadic_logTime I T _ (hH.integral_prod_right.congr he)))⟩

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}
  {I : Finset ℕ} {T : ℝ}

/-- The true stress pairing used in (P:24) equals the finite sum of
untruncated time slices, with the original stationary stress measure. -/
theorem dyadic_stress_product_pairing (pair : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a)
    {F : Amb n × (ℕ × ℝ) → Amb n} (hF : MemLp F 2 ((round n).prod (dyadicLogTime I T)))
    (S : Set (Amb n × (ℕ × ℝ))) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂round n, dyadicLogTime I T {t : ℕ × ℝ | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂(round n).prod (dyadicLogTime I T), z ∉ S → F z=0)
    (q : ℕ × ℝ → Form n)
    (hQ : ∀ᵐ t ∂dyadicLogTime I T, ⇑(q t) =ᵐ[round n] fun x => F (x,t)) :
    Integrable (fun z => ⟪A z.1 (gradS a z.1),F z⟫_ℝ) ((weighted ρ).prod (dyadicLogTime I T)) ∧
      (∫ z,⟪A z.1 (gradS a z.1),F z⟫_ℝ ∂(weighted ρ).prod (dyadicLogTime I T)) =
        ∑ i ∈ I,∫ t,mixedStressPair (weighted ρ) A a (q (i,t)) ∂logTime T := by
  let ν := dyadicLogTime I T
  let τ := weighted ρ
  let vol := round n
  have hτ : τ ≪ vol := withDensity_absolutelyContinuous _ _
  obtain ⟨P⟩ := exists_roundDensityBounds pair.1.continuous (fun x hx => (pair.2.2.2 x hx).1)
  have hFτ : MemLp F 2 (τ.prod ν) := by
    apply (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono P.weighted_le le_rfl
  let _ := pair.2.2.1.1
  have hg : MemLp (fun x => A x (gradS a x)) 2 τ :=
    memLp_roundSupport pair.2.2.1.2.1 ((pair.2.1.continuous).clm_apply (contDiff_gradS ha).continuous)
  have hQτ : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[τ] fun x => F (x,t) := hQ.mono fun _ ht => hτ.ae_le ht
  exact dyadic_product_pairing τ I T hFτ S hS (hτ.ae_le hO)
    ((hτ.prod Measure.AbsolutelyContinuous.rfl).ae_le hSupp) hg (fun t => ⇑(q t)) hQτ

end YauGap.Endpoint
