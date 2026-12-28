module
public import R529.ActualKakeya

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

lemma nat_le_two_pow_pred (m:ℕ):m+1≤2^m:=by
  induction m with
  | zero=>norm_num
  | succ m ih=>rw [pow_succ];omega

lemma linear_dimension_bound {C:ℝ}(hC:1≤C){m:ℕ}(hm:0<m):
    (ENNReal.ofReal (C*(m+1)))^(((m+1:ℕ):ℝ)/((m+1:ℕ)-1:ℝ))≤ENNReal.ofReal ((2*C^2)*(m+1)):=by
  let K:=ENNReal.ofReal C
  let N:ℝ≥0∞:=m+1
  let r:ℝ:=(m:ℝ)⁻¹
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hr:0≤r:=(inv_nonneg.mpr hmR.le)
  have hr1:r≤1:=by exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤m by omega))
  have hK:1≤K:=by dsimp [K];exact ENNReal.one_le_ofReal.mpr hC
  have hN:N≤(2:ℝ≥0∞)^m:=by dsimp [N];exact_mod_cast nat_le_two_pow_pred m
  have h1:N^r≤2:=(ENNReal.rpow_le_rpow hN hr).trans_eq (ENNReal.pow_rpow_inv_natCast hm.ne' 2)
  have h2:K^r≤K:=by simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hK hr1
  have h3:(K*N)^r≤K*2:=by rw [ENNReal.mul_rpow_of_nonneg _ _ hr];exact mul_le_mul' h2 h1
  have hE:(((m+1:ℕ):ℝ)/((m+1:ℕ)-1:ℝ))=1+r:=by
    push_cast
    dsimp [r]
    field_simp [hmR.ne'] <;> ring
  have hN0:ENNReal.ofReal ((m:ℝ)+1)=N:=by
    dsimp [N]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  have hN1:ENNReal.ofReal ((C:ℝ)*(m+1))=K*N:=by
    rw [ENNReal.ofReal_mul (by linarith),hN0]
  rw [hE,hN1,ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr,ENNReal.rpow_one]
  calc
    _≤(K*N)*(K*2):=mul_le_mul' le_rfl h3
    _=_:=by
      have H:ENNReal.ofReal (2*C^2*(m+1))=2*K^2*N:=by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_pow (by linarith)]
        norm_num
        rw [hN0]
      rw [H,pow_two]
      ac_rfl

/-- Literal original Corollary 1.2. The direction data live on the actual
orthogonal fiber bundle; fiberLIntegral_intrinsic identifies the chosen
measurable orthogonal chart with its intrinsic Lebesgue measure. -/
theorem actual_weighted_kakeya :
    ∃C:ℝ,0<C ∧ ∀m:ℕ,0<m→∀σ:Fin (m+1)→Measure (UnitDirection (m+1)),∀[∀i,SigmaFinite (σ i)],
      ∀f:Fin (m+1)→DirectionBundle (m+1)→ℝ≥0∞,(∀i,Measurable (f i))→
      (∫⁻x,kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ)))≤
        ENNReal.ofReal (C*(m+1))*∏i,directionMass (σ i) (f i)^((1:ℝ)/((m+1:ℕ)-1:ℝ)):=by
  refine ⟨2*fullFactorConstant^2,by nlinarith [fullFactorConstant_ge_one],?_⟩
  intro m hm σ hσ f hf
  exact (actual_weighted_endpoint_intermediate hm σ f hf).trans
    (mul_le_mul' (linear_dimension_bound fullFactorConstant_ge_one hm) le_rfl)

end
end R529
