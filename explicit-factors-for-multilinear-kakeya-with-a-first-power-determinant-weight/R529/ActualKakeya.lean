module
public import R529.KakeyaDensity

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def fullFactorConstant:ℝ:=2*StepDensity.stepAbsoluteConstant

lemma fullFactorConstant_ge_one:1≤fullFactorConstant:=by
  unfold fullFactorConstant StepDensity.stepAbsoluteConstant
  nlinarith [Real.pi_pos]

lemma normalized_truncated_factor {n:ℕ}(hn:0<n){T:Coord n→ℝ≥0∞}(hT:Measurable T)
    (hfin:∀x,T x<∞)(hI:(∫⁻x,T x)≠∞)(hI0:(∫⁻x,T x)≠0):
    ∃G:Coord n×Space n→ℝ≥0∞,Measurable G ∧ lineBound G 1 ∧
      (∀ᵐx ∂(volume:Measure (Coord n)),∀v:Fin n→Space n,(∀i,‖v i‖=1)→
        T x*determinantWeight v≤(∫⁻x,T x)*((ENNReal.ofReal (fullFactorConstant*n))^n*∏i,G (x,v i))):=by
  let I:=∫⁻x,T x
  have hIp:0<I.toReal:=ENNReal.toReal_pos hI0 hI
  let r:Residual n:={
    value:=fun x=>(T x).toReal/I.toReal
    nonneg:=fun x=>div_nonneg ENNReal.toReal_nonneg hIp.le
    integrable:=(integrable_toReal_of_lintegral_ne_top hT.aemeasurable hI).div_const _ }
  have hr:∫x,r.value x=1:=by
    change (∫x,(T x).toReal/I.toReal)=1
    rw [integral_div,integral_toReal hT.aemeasurable (Eventually.of_forall hfin),div_self hIp.ne']
  obtain ⟨G,hG,hGfin,hL,hpoint⟩:=actual_factorization_nonneg hn r hr
  refine ⟨G,hG,hL,?_⟩
  filter_upwards [hpoint] with x hx
  intro v hv
  have H:=hx v hv
  have he:I*ENNReal.ofReal (r.value x)=T x:=by
    change I*ENNReal.ofReal ((T x).toReal/I.toReal)=T x
    rw [ENNReal.ofReal_div_of_pos hIp,ENNReal.ofReal_toReal (hfin x).ne,ENNReal.ofReal_toReal hI,
      mul_comm,ENNReal.div_mul_cancel hI0 hI]
  rw [←he,mul_assoc]
  exact mul_le_mul' le_rfl H

lemma trunc_power_le_mul {n:ℕ}(hn:1<n){a t:ℝ≥0∞}(ht:t≤a^((1:ℝ)/(n-1:ℝ))):
    t^n≤t*a:=by
  have hn1:(1:ℝ)<(n:ℝ):=by exact_mod_cast hn
  have hnr:0<(n:ℝ)-1:=sub_pos.mpr hn1
  have H:=ENNReal.rpow_le_rpow ht hnr.le
  rw [←ENNReal.rpow_mul,show (1:ℝ)/(n-1:ℝ)*(n-1:ℝ)=1 by field_simp [hnr.ne'],ENNReal.rpow_one] at H
  have hcast:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by simpa only [Nat.cast_one] using (Nat.cast_sub (R:=ℝ) (show 1≤n by omega))
  rw [←hcast,ENNReal.rpow_natCast] at H
  calc
    t^n=t^(n-1)*t:=by rw [←pow_succ,Nat.sub_add_cancel (show 1≤n by omega)]
    _≤a*t:=mul_le_mul' H le_rfl
    _=t*a:=mul_comm _ _

theorem kakeya_truncated_witness {m:ℕ}(hm:0<m)
    (σ:Fin (m+1)→Measure (UnitDirection (m+1)))[∀i,SigmaFinite (σ i)]
    (f:Fin (m+1)→DirectionBundle (m+1)→ℝ≥0∞)(hf:∀i,Measurable (f i))(k:ℕ):
    let U:=fun x=>kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ))
    let T:=densityTruncation U k
    ∃B:Fin (m+1)→Coord (m+1)→ℝ≥0∞,(∀i,Measurable (B i)) ∧
      (∀i,(∫⁻x,B i x)≤directionMass (σ i) (f i)) ∧
      (∀ᵐx ∂(volume:Measure (Coord (m+1))),T x^(m+1)≤(∫⁻y,T y)*
        ((ENNReal.ofReal (fullFactorConstant*(m+1)))^(m+1)*∏i,B i x)):=by
  let n:=m+1
  let U:=fun x:Coord (m+1)=>kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ))
  let T:=densityTruncation U k
  have hU:Measurable U:=(kakeyaA_measurable σ hf).pow_const _
  have hT:Measurable T:=densityTruncation_measurable hU k
  let I:=∫⁻x,T x
  have hI:I≠∞:=(densityTruncation_mass_finite U k).ne
  by_cases hI0:I=0
  · refine ⟨fun _ _=>0,fun _=>measurable_const,fun i=>by simp,?_⟩
    have hzero:∀ᵐx ∂(volume:Measure (Coord (m+1))),T x=0:=(lintegral_eq_zero_iff' hT.aemeasurable).mp hI0
    filter_upwards [hzero] with x hx
    change T x^(m+1)≤_
    simp [hx]
  · obtain ⟨G,hG,hL,hpt⟩:=normalized_truncated_factor (show 0<m+1 by omega) hT
      (densityTruncation_lt_top U k) hI hI0
    refine ⟨fun i=>integratedFactor (σ i) (f i) G,
      fun i=>integratedFactor_measurable (σ i) (hf i) hG,
      fun i=>integratedFactor_mass (σ i) (hf i) hG hL,?_⟩
    filter_upwards [hpt] with x hx
    have H:=kakeya_factor_point σ hf hG x (T x) (ENNReal.ofReal (fullFactorConstant*(m+1)))
    -- Use the pointwise factor with the finite positive normalization directly.
    have hh:∀v:Fin (m+1)→Space (m+1),(∀i,‖v i‖=1)→(T x/I)*determinantWeight v≤
        (ENNReal.ofReal (fullFactorConstant*(m+1)))^(m+1)*∏i,G (x,v i):=by
      intro v hv
      have ht:=hx v hv
      have he:I*(T x/I)=T x:=by rw [mul_comm,ENNReal.div_mul_cancel hI0 hI]
      apply (ENNReal.mul_le_mul_iff_left hI0 hI).mp
      rw [mul_comm ((T x/I)*determinantWeight v) I,mul_comm ((ENNReal.ofReal (fullFactorConstant*(m+1)))^(m+1)*∏i,G (x,v i)) I,←mul_assoc,he]
      simpa only [Nat.cast_add,Nat.cast_one] using ht
    have H1:=kakeya_factor_point σ hf hG x (T x/I) (ENNReal.ofReal (fullFactorConstant*(m+1))) hh
    have H2:=mul_le_mul' (a:=I) (b:=I) le_rfl H1
    rw [←mul_assoc,mul_comm I (T x/I),ENNReal.div_mul_cancel hI0 hI] at H2
    exact (trunc_power_le_mul (show 1<m+1 by omega) (densityTruncation_le U k x)).trans H2

theorem actual_weighted_endpoint_intermediate {m:ℕ}(hm:0<m)
    (σ:Fin (m+1)→Measure (UnitDirection (m+1)))[∀i,SigmaFinite (σ i)]
    (f:Fin (m+1)→DirectionBundle (m+1)→ℝ≥0∞)(hf:∀i,Measurable (f i)):
    (∫⁻x,kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ)))≤
      (ENNReal.ofReal (fullFactorConstant*(m+1)))^(((m+1:ℕ):ℝ)/((m+1:ℕ)-1:ℝ))*
        ∏i,directionMass (σ i) (f i)^((1:ℝ)/((m+1:ℕ)-1:ℝ)):=by
  let U:=fun x:Coord (m+1)=>kakeyaA σ f x^((1:ℝ)/((m+1:ℕ)-1:ℝ))
  let T:=densityTruncation U
  have hU:Measurable U:=(kakeyaA_measurable σ hf).pow_const _
  choose B hB hmB hpoint using kakeya_truncated_witness hm σ f hf
  exact endpoint_from_normalized_truncations (show 1<m+1 by omega) _ _ U T B
    (fun k i=>(hB k i).aemeasurable) (fun k=>(densityTruncation_measurable hU k).aemeasurable)
    (densityTruncation_mono U) (densityTruncation_iSup U)
    (fun k=>(densityTruncation_mass_finite U k).ne) hmB hpoint

end
end R529
