module

public import Gap.Selection.GraphMajorantWeak

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {ι : Type*} [Fintype ι] {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem roughMajorant_integral {w : Amb n → ℝ} (hw : AEMeasurable w (weighted ρ))
    (hW : ∀ x, 0 ≤ w x) (f : Amb n → ℝ) :
    (∫ x, f x ∂majorantLaw ρ w) = ∫ x, w x*f x ∂weighted ρ := by
  unfold majorantLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (hW _),smul_eq_mul]

theorem bandGraph_weight_mass {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    (r : ι → ℝ) (u : ι → Lp ℝ 2 μ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i ≤ 4/5)
    (hOrth : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = 0) :
    (∫ x, geometricBandForm r (fun i => u i x) (fun i => u i x) ∂μ) ≤
      (25/9)*massSq μ (fun x => ∑ i, u i x) := by
  classical
  let J (i j : ι) := ∫ x, u i x*u j x ∂μ
  let k (i j : ι) := (1-r i*r j)⁻¹
  have hI (i j : ι) : Integrable (fun x => u i x*u j x) μ := by
    simpa only [one_mul] using represented_mul_integrable hμ (φ := fun _ => (1:ℝ))
      continuous_const (u i) (u j)
  have hDiag (i : ι) : 0 ≤ J i i := integral_nonneg (fun x => mul_self_nonneg (u i x))
  have hCross (i j : ι) (hne : j ≠ i) : J i j = 0 := by
    have h := hOrth i j hne.symm
    rw [L2.inner_def] at h
    simpa only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm] using h
  have hCoeff (i : ι) : k i i ≤ 25/9 := by
    have hSq : r i*r i ≤ (4/5 : ℝ)*(4/5) :=
      mul_le_mul (hr₁ i) (hr₁ i) (hr₀ i) (by norm_num)
    have hPos : 0 < 1-r i*r i := by linarith only [hSq]
    dsimp only [k]
    rw [← one_div]
    exact (div_le_iff₀ hPos).mpr (by linarith only [hSq])
  have hSum (c : ι → ι → ℝ) :
      (∫ x, ∑ i, ∑ j, c i j*(u i x*u j x) ∂μ) = ∑ i, c i i*J i i := by
    have hc (i j : ι) : Integrable (fun x => c i j*(u i x*u j x)) μ := (hI i j).const_mul _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hc i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hc i j)]
    simp_rw [integral_const_mul]
    change ∑ j, c i j * J i j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hCross i j hj,mul_zero])]
    simp
  have hMass : massSq μ (fun x => ∑ i, u i x) = ∑ i, J i i := by
    have h := hSum (fun _ _ => (1:ℝ))
    simpa only [one_mul,← Finset.mul_sum,← Finset.sum_mul,← pow_two,massSq] using h
  calc
    _ = ∑ i,k i i*J i i := hSum k
    _ ≤ ∑ i,(25/9)*J i i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hCoeff i) (hDiag i)
    _ = _ := by rw [← Finset.mul_sum,hMass]

theorem rough_low_band_tail_le_cutoff {w z v : Amb n → ℝ} [IsFiniteMeasure (weighted ρ)]
    (hw : Integrable w (weighted ρ)) (hw₀ : ∀ x, 0 ≤ w x)
    (hz : MemLp z 2 (weighted ρ)) (hzW : ∀ᵐ x ∂weighted ρ, z x^2 ≤ w x)
    (hv : AEMeasurable v (round n)) {L : ℝ} (hL : 0 < L) :
    (∫ x in {x | L < |v x|}, z x^2 ∂weighted ρ) ≤
      ∫ x, (amplitudeCutoff L (v x))^2 ∂majorantLaw ρ w := by
  let τ := weighted ρ
  let S := {x | L < |v x|}
  let F := fun x => amplitudeCutoff L (v x)^2
  have hvτ := hv.mono_ac (withDensity_absolutelyContinuous (round n) (fun x => ENNReal.ofReal (ρ x)))
  have hAbs := continuous_abs.measurable.comp_aemeasurable hvτ
  have hS : NullMeasurableSet S τ := hAbs.nullMeasurableSet_preimage measurableSet_Ioi
  have hWF : Integrable (fun x => w x*F x) τ := by
    refine hw.mono' (hw.aemeasurable.mul
      (((amplitudeCutoff_smooth L).continuous.measurable.comp_aemeasurable hvτ).pow_const 2)
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    change ‖w x*F x‖ ≤ w x
    have h := amplitudeCutoff_range hL (v x)
    have hF : F x ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2 2
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (sq_nonneg _))]
    exact mul_le_of_le_one_right (hw₀ x) hF
  rw [roughMajorant_integral hw.aemeasurable hw₀]
  change (∫ x in S, z x^2 ∂τ) ≤ ∫ x, w x*F x ∂τ
  calc
    _ ≤ ∫ x in S, w x*F x ∂τ := by
      apply integral_mono_ae hz.integrable_sq.integrableOn hWF.integrableOn
      filter_upwards [ae_restrict_of_ae hzW,ae_restrict_mem₀ hS] with x hx hxs
      change L < |v x| at hxs
      change z x^2 ≤ w x*F x
      have hF : F x = 1 := by unfold F; rw [amplitudeCutoff_eq_one hL hxs.le,one_pow]
      simpa only [hF,mul_one] using hx
    _ ≤ _ := setIntegral_le_integral hWF (ae_of_all _ fun x => mul_nonneg (hw₀ x) (sq_nonneg _))

/-- The amplitude estimate for elements of the genuine finite intrinsic
spectral band. Domain vectors may have only graph Sobolev regularity. -/
theorem lemma33_graph_band :
    ∀ K ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∀ (ρ : Amb n → ℝ) (A : Amb n → End n) (hPair : SmoothPair ρ A)
        (p : RoundDensityBounds ρ), ∀ [IsFiniteMeasure (weighted ρ)],
      ∀ (ι : Type) [Fintype ι], ∀ (r : ι → ℝ) (u : ι → RoundDomain n),
      (∀ i, 0 ≤ r i ∧ r i ≤ 4/5) →
      (∀ i, weightedH2L p A hPair.2.1.continuous (u i) =
        ((3/4)*r i) • weightedH2Value p (u i)) →
      (∀ i j, i ≠ j → ⟪weightedH2Value p (u i),weightedH2Value p (u j)⟫_ℝ = 0) →
      ∀ (z : Lp ℝ 2 (weighted ρ)), z = ∑ i, weightedH2Value p (u i) → ‖z‖ ≤ 1 →
      ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n), VolumeHOne v dv →
      (∫ x, v x^2 ∂round n)+(∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
      ∀ J : ℕ, 3 ≤ J → ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
        (∫ x in {x | amplitude j < |v x|}, (z x)^2 ∂weighted ρ) ≤ C*(J:ℝ)^(-1/8:ℝ) := by
  intro K hK
  obtain ⟨C,hC,h⟩ := weakMajorant_hOne_cutoff_tail K hK
  refine ⟨C,hC,?_⟩
  intro n hn ρ A hPair p hFinite ι hι r u hR he hO z hz hzB v dv hv hNorm J hJ
  have hn₀ : 0 < n := by omega
  let τ := weighted ρ
  let V (i : ι) := weightedH2Value p (u i)
  let w (x : Amb n) := geometricBandForm r (fun i => V i x) (fun i => V i x)
  let ν := majorantLaw ρ w
  have hw : Integrable w τ := by
    simpa only [one_mul] using geometric_integral_integrable hPair.2.2.1.2.1
      (φ := fun _ => (1:ℝ)) continuous_const r V V
  have hr₀ := fun i => (hR i).1
  have hr₁ := fun i => (hR i).2.trans_lt (by norm_num : (4/5:ℝ) < 1)
  have hw₀ (x : Amb n) : 0 ≤ w x := geometricBandForm_nonneg r (fun i => V i x) hr₀ hr₁
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw.2
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le hPair.2.2.1.2.1
  have hWeak : WeakMajorant ν A := by
    intro φ hφ hφ₀
    rw [roughMajorant_integral hw.aemeasurable hw₀,roughMajorant_integral hw.aemeasurable hw₀]
    have H := bandGraph_weight_dual hn₀ p hPair r u hr₀ hr₁ he hφ hφ₀
    simp only [mul_comm (w _)] 
    exact H
  have hZa : z =ᵐ[τ] fun x => ∑ i,V i x := by
    rw [hz]
    exact (Lp.coeFn_finsetSum (s := Finset.univ) V).mono fun x hx => by
      simpa only [Finset.sum_apply] using hx
  have hZMass : massSq τ (fun x => ∑ i, V i x) ≤ 1 := by
    have hM : massSq τ (fun x => ∑ i, V i x) = ‖z‖^2 := by
      rw [YauGap.Recovery.real_Lp_normSq]
      exact integral_congr_ae (hZa.mono fun x hx => (congrArg (fun y : ℝ => y^2) hx).symm)
    rw [hM]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hzB 2
  have hWMass : ν.real univ ≤ 25/9 := by
    have hEq : ν.real univ = ∫ x,w x ∂τ := by
      simpa [Measure.real] using roughMajorant_integral hw.aemeasurable hw₀ (fun _ => (1:ℝ))
    rw [hEq]
    exact (bandGraph_weight_mass hPair.2.2.1.2.1 r V hr₀ (fun i => (hR i).2) hO).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZMass (show (0:ℝ) ≤ 25/9 by norm_num))
  have hZW : ∀ᵐ x ∂τ, z x^2 ≤ w x := hZa.mono fun x hx => by
    rw [hx]
    exact sq_le_geometricBandForm r (fun i => V i x) hr₀ hr₁
  obtain ⟨j,hj,hCut⟩ := h n hn ρ A hPair ν hν (majorantLaw_ac_round ρ w) hWeak hWMass v dv hv hNorm J hJ
  have hV : MemLp v 2 (round n) := (show MemLp v 2 (round n) ∧ _ from hv).1
  refine ⟨j,hj,?_⟩
  exact (mul_le_mul_of_nonneg_left (rough_low_band_tail_le_cutoff hw hw₀ (Lp.memLp z) hZW
    hV.aemeasurable (amplitude_pos j)) (sq_nonneg _)).trans hCut

end YauGap.Selection
