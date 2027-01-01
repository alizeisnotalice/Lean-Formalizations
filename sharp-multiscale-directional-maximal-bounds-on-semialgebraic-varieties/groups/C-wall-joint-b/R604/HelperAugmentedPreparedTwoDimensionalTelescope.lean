module
public import R604.HelperAugmentedCanonicalInitial
public import R604.HelperAugmentedCanonicalTerminal
public import R604.HelperAugmentedCanonicalDyadicLevels
public import R604.HelperAugmentedTwoDimensionalTelescope
public import R604.ActualPreparedTwoDimensionalTelescope
public import R604.ActualCanonicalTerminal
public import R604.ActualCanonicalDyadicLevels

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4000000

def augmentedPrepared2InitialCost {n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])
    (M:ℕ)(C:ℝ≥0∞):ℝ≥0∞:=
  C*(ENNReal.ofReal (samplingAnalyticBudget 1 n (s+q) P.b Q E))^M*
    (((augmentedDyadicCurveCostPoly n s q P.b).eval E:ℕ):ℝ≥0∞)*
    (((augmentedCanonicalSampleGroupCountPoly 1 n s q 1 P.b).eval E:ℕ):ℝ≥0∞)

def augmentedPrepared2TerminalCost {n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])
    (M:ℕ)(C:ℝ≥0∞):ℝ≥0∞:=C*(ENNReal.ofReal (samplingAnalyticBudget 1 n (s+q) P.b Q E))^M

def augmentedPrepared2DifferenceCost {n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])
    (M:ℕ)(C:ℝ≥0∞):ℝ≥0∞:=
  C*(ENNReal.ofReal (samplingAnalyticBudget 1 n (s+q) P.b Q E))^M*
    (((augmentedDyadicCurveCostPoly n s q P.b).eval E:ℕ):ℝ≥0∞)*
    (((augmentedDyadicMomentCostPoly n s q P.b).eval E:ℕ):ℝ≥0∞)^(3/4:ℝ)

/-- Actual one common independent finite sample sequence, initial
and terminal comparison costs, and true old/fresh squared differences.
The exact N^(1/4) norm follows, with explicit quantitative prefactor.
This is the prepared-cell theorem, not yet the arbitrary semialgebraic
parameter-cell preparation of the full original assertion. -/
theorem actual_prepared_augmented_twoDimensional_telescope (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃Mi Mt Md:ℕ,∃Ci Ct Cd:ℝ≥0∞,Ci≠⊤∧Ct≠⊤∧Cd≠⊤∧
      ∀{E L:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell 1 (n+1) (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
      (col:ℕ→α)(idx:α→ℕ)(hIdx:∀z,idx z≤L∧P.y z=P.y (col (idx z)))
      (hy:∀j<L,(P.y (col j)) 0<(P.y (col (j+1))) 0)
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1))(hf:f≠0),
      ennL2Size volume (augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f)≤
        31*(augmentedPrepared2InitialCost (s:=s) (q:=q) P Q Mi Ci+augmentedPrepared2TerminalCost (s:=s) (q:=q) P Q Mt Ct+
             augmentedPrepared2DifferenceCost (s:=s) (q:=q) P Q Md Cd)^(1/2:ℝ)*
          ENNReal.ofReal ((Fintype.card α:ℝ)^(1/4:ℝ))*ENNReal.ofReal ‖f‖:=by
  obtain ⟨Mi,Ci,hCi,HI⟩:=actual_augmented_canonical_initial_majorant n s q Ψ hΨ
  obtain ⟨Mt,Ct,hCt,HT⟩:=actual_augmented_canonical_terminal_majorant 1 n s q Ψ hΨ
  obtain ⟨Md,Cd,hCd,HD⟩:=actual_augmented_dyadic_difference_majorant n s q Ψ hΨ
  refine ⟨Mi,Mt,Md,Ci,Ct,Cd,hCi,hCt,hCd,?_⟩
  intro E L α _ P Q src col idx hIdx hy hN f hf
  let N:=Fintype.card α
  obtain ⟨J,hSum,hTerm⟩:=twoDimensional_scale_choice hN
  let μ:=actualSpectralProbability f
  let ρ:=μ.prod conflictUniformPriority
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  letI:IsProbabilityMeasure ρ:=by dsimp [ρ];infer_instance
  let ν:=Measure.pi (fun _:Fin (2^J)=>ρ)
  let A₀:=augmentedPrepared2InitialCost (s:=s) (q:=q) P Q Mi Ci
  let A₁:=augmentedPrepared2TerminalCost (s:=s) (q:=q) P Q Mt Ct
  let A₂:=augmentedPrepared2DifferenceCost (s:=s) (q:=q) P Q Md Cd
  let A:ℝ≥0∞:=(A₀+A₁+A₂)^(1/2:ℝ)
  have hA:A^2=A₀+A₁+A₂:=ennreal_rpow_half_two _
  have hA₀:A₀≤A^2:=by rw [hA];exact (le_add_right (le_refl A₀)).trans (le_add_right (le_refl _))
  have hA₁:A₁≤A^2:=by rw [hA];exact (le_add_left (le_refl A₁)).trans (le_add_right (le_refl _))
  have hA₂:A₂≤A^2:=by rw [hA];exact le_add_left (le_refl A₂)
  let F:=fun (x:Fin (2^J)→Ambient (n+1)×ℝ) j=>augmentedCanonicalDyadicLevel (J:=J) src Ψ hΨ x j
  let E₀:Finset α:=Finset.univ
  let I:=fun _:Fin (2^J)→Ambient (n+1)×ℝ=>A₀*(ENNReal.ofReal (Real.log (2+(N:ℝ))))^2*ENNReal.ofReal ‖f‖^2
  let S₀:=spectralSamplePrefix (n:=n+1) (r:=1) (N:=2^J) (Nat.one_le_pow J 2 (by decide))
  have hMP0:=measurePreserving_spectralSamplePrefix μ (r:=1) (N:=2^J) (Nat.one_le_pow J 2 (by decide))
  have hInit:∀ᵐx∂ν,(∫⁻u,((F x 0).maxRat E₀ f u)^2∂volume)≤I x:=by
    filter_upwards [hMP0.quasiMeasurePreserving.ae (HI P Q src f hf)] with x hx
    rw [show F x 0=canonicalAugmentedTotalFamily src Ψ hΨ (S₀ x) from augmentedCanonicalDyadicLevel_eq src Ψ hΨ x 0 (Nat.zero_le _)]
    exact hx
  obtain ⟨T₀,hT₀,hLast₀,hET₀⟩:=HT (r:=2^J) P Q src f hf
  let S₁:=spectralSamplePrefix (n:=n+1) (r:=2^J) (N:=2^J) (le_refl _)
  have hMP1:=measurePreserving_spectralSamplePrefix μ (r:=2^J) (N:=2^J) (le_refl _)
  let T:=fun x=>T₀ (S₁ x)
  have hT:Measurable T:=hT₀.comp hMP1.measurable
  have hLast:∀ᵐx∂ν,(∫⁻u,((F x J).errMaxRat E₀ f u)^2∂volume)≤T x:=by
    filter_upwards [] with x
    rw [show F x J=canonicalAugmentedTotalFamily src Ψ hΨ (S₁ x) from augmentedCanonicalDyadicLevel_eq src Ψ hΨ x J le_rfl]
    exact hLast₀ _
  have hPair:∀j<J,2^j+2^j≤2^J:=fun j hj=>(dyadic_two_pow_add j).le.trans (pow_le_pow_right' (by decide:1≤(2:ℕ)) (by omega))
  have hDiff0:∀j:ℕ,∃X:((Fin (2^j)→Ambient (n+1)×ℝ)×(Fin (2^j)→Ambient (n+1)×ℝ))→ℝ≥0∞,
      Measurable X∧
      (∀ᵐw∂(Measure.pi (fun _:Fin (2^j)=>ρ)).prod (Measure.pi (fun _:Fin (2^j)=>ρ)),
        (∫⁻u,(augmentedComparisonDifferenceMax (canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral w.1))
          (canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral w.1 w.2)) E₀ f u)^2∂volume)≤X w)∧
      (∫⁻w,X w∂(Measure.pi (fun _:Fin (2^j)=>ρ)).prod (Measure.pi (fun _:Fin (2^j)=>ρ)))≤
        A₂*(N:ℝ≥0∞)^(1/4:ℝ)*((2^j:ℕ):ℝ≥0∞)^(1/2:ℝ)*ENNReal.ofReal ‖f‖^2:=
    fun j=>HD P Q src col idx hIdx hy f hf (by positivity)
  choose X hX hDiffX hEX using hDiff0
  let D:=fun j (x:Fin (2^J)→Ambient (n+1)×ℝ)=>
    if h:j<J then X j (samplePair (hPair j h) x) else 0
  have hDy:∀j<J,AEMeasurable (D j) ν:=by
    intro j hj
    have hMP:=measurePreserving_samplePair ρ (hPair j hj)
    simpa [D,hj,Function.comp_def] using ((hX j).comp hMP.measurable).aemeasurable
  have hDiff:∀ᵐx∂ν,∀j<J,(∫⁻u,(augmentedComparisonDifferenceMax (F x j) (F x (j+1)) E₀ f u)^2∂volume)≤D j x:=by
    apply ae_all_iff.mpr
    intro j
    by_cases hj:j<J
    · have hMP:=measurePreserving_samplePair ρ (hPair j hj)
      filter_upwards [hMP.quasiMeasurePreserving.ae (hDiffX j)] with x hx h
      have H:=augmentedCanonicalDyadicLevel_pair_eq src Ψ hΨ x j hj
      rw [show F x j=_ from H.1,show F x (j+1)=_ from H.2]
      simpa [D,hj] using hx
    · filter_upwards [] with x hx
      exact (hj hx).elim
  have hEI:(∫⁻x,I x∂ν)≤A^2*(ENNReal.ofReal (Real.log (2+(N:ℝ))))^2*ENNReal.ofReal ‖f‖^2:=by
    simp only [I,lintegral_const,measure_univ,mul_one]
    exact mul_le_mul' (mul_le_mul' hA₀ le_rfl) le_rfl
  have hET:(∫⁻x,T x∂ν)≤A^2*ENNReal.ofReal ((N:ℝ)/(2:ℝ)^J)*ENNReal.ofReal ‖f‖^2:=by
    rw [show (∫⁻x,T x∂ν)=_ from hMP1.lintegral_comp hT₀]
    apply hET₀.trans
    have hR:(N:ℝ≥0∞)*((((2^J:ℕ)+1:ℕ):ℝ≥0∞))⁻¹≤ENNReal.ofReal ((N:ℝ)/(2:ℝ)^J):=by
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,div_eq_mul_inv]
      apply mul_le_mul' le_rfl
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast (Nat.le_succ (2^J)))
    calc
      _=A₁*((N:ℝ≥0∞)*((((2^J:ℕ)+1:ℕ):ℝ≥0∞))⁻¹)*ENNReal.ofReal ‖f‖^2:=by unfold A₁ augmentedPrepared2TerminalCost N;ac_rfl
      _≤_:=mul_le_mul' (mul_le_mul' hA₁ hR) le_rfl
  have hED:∀j<J,(∫⁻x,D j x∂ν)≤A^2*
      ENNReal.ofReal ((N:ℝ)^(1/4:ℝ)*((2:ℝ)^j)^(1/2:ℝ))*ENNReal.ofReal ‖f‖^2:=by
    intro j hj
    have hMP:=measurePreserving_samplePair ρ (hPair j hj)
    have hEq:(fun x=>D j x)=fun x=>X j (samplePair (hPair j hj) x):=by funext x;simp [D,hj]
    rw [hEq,hMP.lintegral_comp (hX j)]
    apply (hEX j).trans
    rw [ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (show 0≤(N:ℝ) by positivity) (by norm_num:0≤(1/4:ℝ)),
      ←ENNReal.ofReal_rpow_of_nonneg (show 0≤(2:ℝ)^j by positivity) (by norm_num:0≤(1/2:ℝ)),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    calc
      _=A₂*((N:ℝ≥0∞)^(1/4:ℝ)*((2:ℝ≥0∞)^j)^(1/2:ℝ))*ENNReal.ofReal ‖f‖^2:=by rw [Nat.cast_pow,Nat.cast_ofNat];ac_rfl
      _≤_:=mul_le_mul' (mul_le_mul' hA₂ le_rfl) le_rfl
  have hΨT:∀x,(F x J).Ψ=Ψ:=by
    intro x
    rw [show F x J=canonicalAugmentedTotalFamily src Ψ hΨ (S₁ x) from augmentedCanonicalDyadicLevel_eq src Ψ hΨ x J le_rfl]
    exact (canonical_augmented_total_budget src Ψ hΨ _).1
  exact actual_augmented_twoDimensional_telescope ν F Ψ J hΨT E₀ f I T D A
    (by simpa [E₀] using hN) (by simpa [E₀,N] using hSum) (by simpa [E₀,N] using hTerm)
    aemeasurable_const hT.aemeasurable hDy hInit hLast hDiff
    (by simpa [E₀,N] using hEI) (by simpa [E₀,N] using hET) (fun j hj=>by simpa [E₀,N] using hED j hj)

end
end R604
