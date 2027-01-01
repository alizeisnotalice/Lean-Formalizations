module
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusScoreUniform
public import Gap.Recovery.Section10.ActualPhaseScoreIntegrability
public import Gap.Core.Transfer.QuadraticLine

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct Interval

set_option maxHeartbeats 1800000 in
/-- Actual M19 at the derivative's own line, including the zero line.
The unnormalized projection carries the full physical derivative mass
in exactly the Borel wedge-density used by the M22 comparison. -/
theorem actual_P31_annulus_score_wedge (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ)
      {J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc),
      ∀ i∈P.indices,∀t∈Ioc 0 T,
      2*t≤(P.Q i).U→
      ((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1→
      ∀h∈Ioc (0:ℝ) 1,∀x:Amb (I k).dim,‖x‖=Real.sqrt (I k).dim→
      ∀ zband:ℤ,x∈dyadicBand (r.s k) (P.Q i).scale zband t→
      ∀ a:Amb (I k).dim,⟪a,x⟫_ℝ=0→
      ∀ z:Amb (I k).dim→ℝ,Measurable z→(∀y,|z y|≤1)→
      let n:=(I k).dim
      let A:=(I k).A
      let τ:=weighted (I k).ρ
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let l:=h*t
      let d:=sphereBivector n x a
      let V:=∫ℓ in l/2..l,normalScoreVector n τ A g ℓ x
      ‖bivector d V‖^2≤C*(r.s k)*h^(49/100:ℝ)*
        Real.exp (-(Real.log 2)^2*(zband:ℝ)^2/491520000)*
        ((∫ℓ in l/2..l,wedgeDensity n ℓ (I k).ρ A (P.sec10Psi i t) x a)/l):=by
  obtain ⟨C,hC,hAnn⟩:=RecoveryRetainedSelection.sec10_phase_annulus_score_uniform j hj c hc hK
  refine ⟨C,hC,?_⟩
  intro I B r p L Nmin J k T α hJ P i hi t ht hTU hsmall h hh x hx zband hBand a ha z hz hzB n A τ g l d V
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hl:0<l:=mul_pos hh.1 ht.1
  have hle:l/2≤l:=by linarith
  let e:=(‖d‖)⁻¹ • d
  by_cases hd:d=0
  · have h0 : ∀ ℓ,wedgeDensity n ℓ (I k).ρ A (P.sec10Psi i t) x a=0 := by
      intro ℓ
      unfold wedgeDensity
      rw [show sphereBivector n x a=d from rfl,hd]
      simp [roundBivectorStressQuad,lineTensor]
    simp [hd,bivector_norm_sq_gram,h0]
  have he:‖e‖=1:=by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  let W:=P.sec10ScoreWeight i t
  let ψ:=P.sec10Psi i t
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  have hψL : MemLp ψ 2 τ := MemLp.of_bound (P.sec10Psi_measurable i t).aestronglyMeasurable 1
    (ae_of_all _ fun y=>by have h:=activationEnlargement_between K (P.ctx i t y);change ‖activationEnlargement K (P.ctx i t y)‖≤1;rw [Real.norm_of_nonneg h.1];exact h.2)
  have hWL : MemLp W 2 τ := by
    let U:=centralBand (1/8) 16 (r.s k) (P.Q i).scale t
    have hW := (P.Q i).weight_bounded (r.scale_pos k).le
    have hW₂ : MemLp (P.Q i).weight 2 τ := MemLp.of_bound hW.2.1 _
      (hW.2.2.mono fun y hy=>by rw [Real.norm_of_nonneg (hW.1 y)];exact hy)
    exact hW₂.indicator (Transport.band_measurable (P.Q i) (r.scale_pos k).le (1/8) 16 t).nullMeasurableSet
  have hDI := actual_phase_angle_integrable_time hn (I k).pair (x:=x) (e:=e) (half_pos hl) hle hψL
  have hQI := actual_phase_score_integrable_time hn (I k).pair hx (half_pos hl) hle hWL
  have hA:=hAnn I r p L Nmin hJ P i hi t ht hTU hsmall h hh x hx zband hBand e he z hz hzB hDI hQI
  have hVC : lineComplement e V=∫ℓ in l/2..l,lineComplement e (normalScoreVector n τ A g ℓ x) := by
    unfold V
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
    by_cases hI:IntegrableOn (fun ℓ=>normalScoreVector n τ A g ℓ x) (Ioc (l/2) l)
    · exact ((lineComplement e).integral_comp_comm hI).symm
    · have hgi : Integrable g τ := by
        have hg : Measurable g := (((risingCutoff_smooth (1/3) (2/3)).continuous.comp
          (activationWeight_smooth K).continuous).measurable.comp
            (Measurable.of_uncurry_left (P.ctx_measurable i))).mul hz
        exact Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun y=>by
          change |activatedFactor K (P.ctx i t y)*z y|≤1
          rw [abs_mul,abs_of_nonneg (show 0≤activatedFactor K (P.ctx i t y) from risingCutoff_nonneg _ _ _)]
          exact mul_le_one₀ (risingCutoff_le_one _ _ _) (abs_nonneg _) (hzB y))
      have hgl : MemLp g 2 τ := MemLp.of_bound hgi.aestronglyMeasurable 1 (ae_of_all _ fun y=>by
        change |activatedFactor K (P.ctx i t y)*z y|≤1
        rw [abs_mul,abs_of_nonneg (show 0≤activatedFactor K (P.ctx i t y) from risingCutoff_nonneg _ _ _)]
        exact mul_le_one₀ (risingCutoff_le_one _ _ _) (abs_nonneg _) (hzB y))
      obtain ⟨_,_,hc⟩ := weak_score_time_continuous hn (I k).pair (L:=l) (half_pos hl) hx hgl e
      exact False.elim (hI ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self))
  have hAxis (ℓ : ℝ):
      ‖d‖^2*(∫y,kernel n ℓ x y*ψ y*projectedLineGap n A e y∂τ)=
        wedgeDensity n ℓ (I k).ρ A ψ x a := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ‖d‖^2*(kernel n ℓ x y*ψ y*projectedLineGap n A e y)=
      kernel n ℓ x y*ψ y*roundBivectorStressQuad n A y d
    rw [←quad_axis d A y]
    unfold e
    ring
  have hInt : ‖d‖^2*(∫ℓ in l/2..l,∫y,kernel n ℓ x y*ψ y*projectedLineGap n A e y∂τ)=
        ∫ℓ in l/2..l,wedgeDensity n ℓ (I k).ρ A ψ x a := by
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext ℓ
    exact hAxis ℓ
  rw [bivector_norm_sq_projected,←show e=(‖d‖)⁻¹ • d from rfl,hVC]
  have hW:=mul_le_mul_of_nonneg_left hA (sq_nonneg ‖d‖)
  change _≤_ at hW
  convert hW using 1
  rw [←hInt]
  ring

end YauGap.Recovery
