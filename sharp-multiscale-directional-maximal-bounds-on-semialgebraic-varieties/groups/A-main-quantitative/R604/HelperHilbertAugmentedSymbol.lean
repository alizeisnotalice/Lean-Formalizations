module
public import R604.HelperHilbertActualSignedPhysical
public import R604.HelperAugmentedOriginalProposition
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000

def hilbertJointValue (y:Ambient 1):ℂ:=smoothExtraCutoff (y 0)

theorem hilbertJointValue_smooth:ContDiff ℝ ∞ hilbertJointValue:=by
  unfold hilbertJointValue
  exact (smoothExtraCutoff.smooth ⊤).comp (jointCoord 1 0).contDiff

theorem hilbertJointValue_compact:HasCompactSupport hilbertJointValue:=by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient 1) 2) (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  have h:|y 0|≤2:=by by_contra! h;exact hy (smoothExtraCutoff_zero h.le)
  have hEq:‖y‖=|y 0|:=by
    apply le_antisymm <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;> rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one,sq_abs]
  rwa [hEq]

def hilbertJointPacket:AmbientPacket 1:=hilbertJointValue_compact.toSchwartzMap hilbertJointValue_smooth

theorem hilbertJointPacket_support:∀y,hilbertJointPacket y≠0→∀i:Fin 1,|y i|≤2:=by
  intro y hy i;fin_cases i
  by_contra! h
  exact hy (smoothExtraCutoff_zero h.le)

theorem hilbertJointPacket_derivative_bound (L:ℕ):
    ∃M:ℝ,0≤M∧jointPsiDerivativeClass hilbertJointPacket L M:=by
  let M:=∑j∈Finset.range (L+1),SchwartzMap.seminorm ℝ 0 j hilbertJointPacket
  refine ⟨M,by unfold M;positivity,?_⟩
  intro j hj y
  have h:‖iteratedFDeriv ℝ j hilbertJointPacket y‖≤SchwartzMap.seminorm ℝ 0 j hilbertJointPacket:=by simpa using SchwartzMap.le_seminorm ℝ 0 j hilbertJointPacket y
  exact h.trans (Finset.single_le_sum (f:=fun j=>SchwartzMap.seminorm ℝ 0 j hilbertJointPacket) (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega)))

theorem actualComplexSign_positive_scale (t r:ℝ)(hr:0<r):actualComplexSign (r*t)=actualComplexSign t:=by
  unfold actualComplexSign
  by_cases ht:0<t
  · simp [ht,mul_pos hr ht]
  · by_cases htn:t<0
    · simp [ht,htn,mul_neg_of_pos_of_neg hr htn,not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt ht))]
    · have he:t=0:=by linarith
      simp [he]

theorem actualCompactHilbert_augment_value {n:ℕ}(v ξ:Ambient n)(r:ℝ)(hr:0<r):
    (actualCompactHilbertSymbol (r • v)).value ξ=(-Complex.I)*(actualAugmentedPsiSymbol hilbertJointPacket
       (fun _:Fin 1=>v) (fun _:Fin 1=>v) (fun _:Fin 1=>r)).value ξ:=by
  rw [actualAugmentedPsiSymbol_value,Fin.prod_univ_one]
  change compactHilbertSymbol ⟪ξ,r • v⟫_ℝ=(-Complex.I)*(smoothExtraCutoff (r*⟪ξ,v⟫_ℝ)*actualComplexSign ⟪ξ,v⟫_ℝ)
  rw [inner_smul_right,compactHilbertSymbol,actualComplexSign_positive_scale _ r hr]
  ring

theorem actualCompactHilbert_augment_multiplier {n:ℕ}(v:Ambient n)(r:ℝ)(hr:0<r)(f:AmbientL2 n):
    actualBoundedMultiplier (actualCompactHilbertSymbol (r • v)) f=
      (-Complex.I) • actualBoundedMultiplier (actualAugmentedPsiSymbol hilbertJointPacket
        (fun _:Fin 1=>v) (fun _:Fin 1=>v) (fun _:Fin 1=>r)) f:=by
  let m:=actualCompactHilbertSymbol (r • v)
  let A:=actualAugmentedPsiSymbol hilbertJointPacket (fun _:Fin 1=>v) (fun _:Fin 1=>v) (fun _:Fin 1=>r)
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  change (Lp.fourierTransformₗᵢ (Ambient n) ℂ) (actualBoundedMultiplier m f)=(Lp.fourierTransformₗᵢ (Ambient n) ℂ) ((-Complex.I) • actualBoundedMultiplier A f)
  rw [map_smul]
  change (𝓕 (actualBoundedMultiplier m f):AmbientL2 n)=(-Complex.I) • (𝓕 (actualBoundedMultiplier A f):AmbientL2 n)
  apply Lp.ext
  filter_upwards [actualBoundedMultiplier_fourier_ae m f,actualBoundedMultiplier_fourier_ae A f,
    Lp.coeFn_smul (-Complex.I) (𝓕 (actualBoundedMultiplier A f):AmbientL2 n)] with ξ hM hA hS
  rw [hM,hS,Pi.smul_apply,smul_eq_mul,hA]
  rw [actualCompactHilbert_augment_value v ξ r hr]
  ring

end
end R604
