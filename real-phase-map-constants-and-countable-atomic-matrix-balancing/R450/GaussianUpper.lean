module

public import R450.GaussianState

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {d e r:ℕ} [NeZero d] [NeZero e] [NeZero r]
variable {ι:Type*}[Fintype ι]

def radialRatio (𝕜:Type*)[RCLike 𝕜](d:ℕ):ℝ:=gammaMean 𝕜 d/√(d:ℝ)
def sharpConst (𝕜:Type*)[RCLike 𝕜](d e r:ℕ):ℝ:=
  r*radialRatio 𝕜 d*radialRatio 𝕜 e/(gammaMean 𝕜 1*gammaMean 𝕜 r)

def uniformConst (𝕜:Type*)[RCLike 𝕜](r:ℕ):ℝ:=
  r/(gammaMean 𝕜 1*gammaMean 𝕜 r)

lemma gaussian_pair_integrable (v:EuclideanSpace 𝕜 (Fin e)):
    Integrable (fun y=>‖inner 𝕜 y v‖) (gaussian 𝕜 (Fin e)):=by
  apply ((gaussian_norm_integrable 𝕜 (Fin e)).mul_const ‖v‖).mono'
  · fun_prop
  · filter_upwards with y
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
      norm_inner_le_norm (𝕜:=𝕜) y v

lemma gaussian_densities_mass_bound (T:ι→Matrix (Fin e) (Fin d) 𝕜)(hR:∀i,(T i).rank≤r)
    (ρ:Matrix (Fin d) (Fin d) 𝕜)(σ:Matrix (Fin e) (Fin e) 𝕜)
    (hρ:Density ρ)(hσ:Density σ):
    densityMass T ρ σ≤ sharpConst 𝕜 d e r*(phaseNorm T).toReal:=by
  let S:=msqrt σ
  let R:=msqrt ρ
  let B:=fun i=>S*T i*R
  let b:=gammaMean 𝕜 1
  let C:=(phaseNorm T).toReal
  let Eρ:=∫x,‖matCLM R x‖ ∂gaussian 𝕜 (Fin d)
  let Eσ:=∫y,‖matCLM S y‖ ∂gaussian 𝕜 (Fin e)
  have hb:0<b:=gammaMean_pos 𝕜 (by norm_num)
  have hr:0<gammaMean 𝕜 r:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hC:0≤C:=ENNReal.toReal_nonneg
  have hEρ:0≤Eρ:=integral_nonneg fun x=>norm_nonneg _
  have hEσ:0≤Eσ:=integral_nonneg fun x=>norm_nonneg _
  have hpoint (x:EuclideanSpace 𝕜 (Fin d)) (y:EuclideanSpace 𝕜 (Fin e)):
      ∑i,‖inner 𝕜 y (matCLM (B i) x)‖≤C*‖matCLM R x‖*‖matCLM S y‖ :=by
    have he (i:ι):inner 𝕜 y (matCLM (B i) x)=inner 𝕜 (matCLM S y) (matCLM (T i) (matCLM R x)):=by
      change inner 𝕜 y (matCLM (S*T i*R) x)=_
      rw [matCLM_comp,matCLM_comp,←ContinuousLinearMap.adjoint_inner_left,
        ←matCLM_adjoint,show Sᴴ=S from msqrt_hermitian _]
    simp only [he]
    exact phase_pair_bound T _ _
  have hX (x:EuclideanSpace 𝕜 (Fin d)):
      b*(∑i,‖matCLM (B i) x‖)≤C*‖matCLM R x‖*Eσ:=by
    have H:=integral_mono
      (integrable_finsetSum _ fun i _=>gaussian_pair_integrable (matCLM (B i) x))
      ((gaussian_mat_integrable S).const_mul (C*‖matCLM R x‖)) (hpoint x)
    rw [integral_finsetSum,integral_const_mul] at H
    · have he (i:ι): (∫y,‖inner 𝕜 y (matCLM (B i) x)‖ ∂gaussian 𝕜 (Fin e))=
          b*‖matCLM (B i) x‖:=by
        simp_rw [norm_inner_symm (𝕜:=𝕜) _ (matCLM (B i) x)]
        exact gaussian_scalar_moment _
      simpa only [he,←Finset.mul_sum,Eσ] using H
    · intro i hi
      exact gaussian_pair_integrable _
  have H:=integral_mono
    ((integrable_finsetSum _ fun i _=>gaussian_mat_integrable (B i)).const_mul b)
    (((gaussian_mat_integrable R).const_mul C).mul_const Eσ) hX
  rw [integral_const_mul,integral_finsetSum,integral_mul_const,integral_const_mul] at H
  · have hbr (i:ι):(B i).rank≤r:=by
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hR i)
    have hsum: (gammaMean 𝕜 r/(r:ℝ))*densityMass T ρ σ≤
        ∑i,∫x,‖matCLM (B i) x‖ ∂gaussian 𝕜 (Fin d):=by
      unfold densityMass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _=>gaussian_rank_lower (B i) (hbr i)
    have hρ' : Eρ≤radialRatio 𝕜 d:=gaussian_density_upper ρ hρ
    have hσ' : Eσ≤radialRatio 𝕜 e:=gaussian_density_upper σ hσ
    have hRatD:0≤radialRatio 𝕜 d:=hEρ.trans hρ'
    have hRatE:0≤radialRatio 𝕜 e:=hEσ.trans hσ'
    have hd:0<(r:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
    have hsum' := (mul_le_mul_of_nonneg_left hsum hb.le).trans H
    have HE : C*Eρ*Eσ≤C*radialRatio 𝕜 d*radialRatio 𝕜 e:=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ' hC) hσ' hEσ (mul_nonneg hC hRatD)
    have hfinal:=hsum'.trans HE
    unfold sharpConst
    change densityMass T ρ σ≤(r:ℝ)*radialRatio 𝕜 d*radialRatio 𝕜 e/(b*gammaMean 𝕜 r)*C
    -- cancel the strictly positive scalar Gaussian moments
    have hx:b*(gammaMean 𝕜 r/(r:ℝ))*densityMass T ρ σ≤C*radialRatio 𝕜 d*radialRatio 𝕜 e:=by
      nlinarith only [hfinal]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hb hr)).mpr
    have hy:=mul_le_mul_of_nonneg_right hx hd.le
    field_simp [hd.ne'] at hy
    linarith
  · intro i hi
    exact gaussian_mat_integrable _

theorem finite_sharp_upper (T:ι→Matrix (Fin e) (Fin d) 𝕜)(hR:∀i,(T i).rank≤r):
    cbNorm T≤ENNReal.ofReal (sharpConst 𝕜 d e r*(phaseNorm T).toReal):=by
  have hgd:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hge:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))
  have hgr:=gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hb:=gammaMean_pos 𝕜 (by norm_num:0<1)
  apply cbNorm_le_density_bound T (by unfold sharpConst radialRatio;positivity)
  intro ρ σ hρ hσ
  exact gaussian_densities_mass_bound T hR ρ σ hρ hσ

end
end R450
