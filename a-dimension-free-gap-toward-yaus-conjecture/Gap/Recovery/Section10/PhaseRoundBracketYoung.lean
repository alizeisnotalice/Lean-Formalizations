module
public import Gap.Recovery.Section10.ActualPhaseP32PairRows
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal InnerProductSpace Topology

set_option maxHeartbeats 1500000 in
theorem phase_round_bracket_young {n:ℕ}(I:Finset ℕ)(w:ℕ→ℝ≥0∞)(T:ℝ)
    {s:ℝ}(hs:0≤s)(u v:ℕ→ℝ→Amb n→Amb n)
    (hu:∀i∈I,Measurable (Function.uncurry (u i))){β:ℝ}(hβ:0<β):
    recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal (s*|⟪u i t x,v i t x⟫_ℝ|)∂round n)≤
      ENNReal.ofReal (β/2)*recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal (s*‖v i t x‖^2)∂round n)+
      ENNReal.ofReal (1/(2*β))*recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal (s*‖u i t x‖^2)∂round n):=by
  let a:=ENNReal.ofReal (β/2)
  let b:=ENNReal.ofReal (1/(2*β))
  let U (i:ℕ) (t:ℝ) (x:Amb n):= ENNReal.ofReal (s*‖u i t x‖^2)
  let V (i:ℕ) (t:ℝ) (x:Amb n):= ENNReal.ofReal (s*‖v i t x‖^2)
  have hUm (i:ℕ)(hi:i∈I):Measurable (Function.uncurry (U i)):=
    (((hu i hi).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hRow (i:ℕ)(hi:i∈I)(t:ℝ):
    (∫⁻x,ENNReal.ofReal (s*|⟪u i t x,v i t x⟫_ℝ|)∂round n)≤a*(∫⁻x,V i t x∂round n)+b*(∫⁻x,U i t x∂round n):=by
    have hm:Measurable (U i t):=Measurable.of_uncurry_left (hUm i hi)
    calc
      _≤∫⁻x,a*V i t x+b*U i t x∂round n:=by
        apply lintegral_mono
        intro x
        dsimp only
        have he:|⟪u i t x,v i t x⟫_ℝ|≤(β/2)*‖v i t x‖^2+(1/(2*β))*‖u i t x‖^2:=by
          have h₁:β*‖u i t x‖*‖v i t x‖≤(β^2*‖v i t x‖^2+‖u i t x‖^2)/2:=by nlinarith only [sq_nonneg (β*‖v i t x‖-‖u i t x‖)]
          have h₂:‖u i t x‖*‖v i t x‖≤(β/2)*‖v i t x‖^2+(1/(2*β))*‖u i t x‖^2:=by
            -- straightforward Young inequality after multiplying β
            apply (mul_le_mul_iff_right₀ hβ).mp
            calc
              _ ≤ (β^2*‖v i t x‖^2+‖u i t x‖^2)/2:=by nlinarith only [sq_nonneg (β*‖v i t x‖-‖u i t x‖)]
              _ = _:=by field_simp [hβ.ne']
          exact (abs_real_inner_le_norm _ _).trans h₂
        unfold a b V U
        rw [←ENNReal.ofReal_mul (by positivity:0≤β/2),←ENNReal.ofReal_mul (by positivity:0≤1/(2*β)),
          ←ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _)))
            (mul_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _)))]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left he hs).trans_eq (by ring))
      _=_:=by
        have hbM:Measurable (fun x=>b*U i t x):=measurable_const.mul hm
        rw [lintegral_add_right (fun x=>a*V i t x) hbM,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul _ hm]
  refine (recoveryBracket_mono_ae I w T (G:=fun i t=>a*(∫⁻x,V i t x∂round n)+b*(∫⁻x,U i t x∂round n)) ?_).trans ?_
  · intro i hi
    exact ae_of_all _ (hRow i hi)
  unfold recoveryBracket
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hm:Measurable (fun t=>∫⁻x,U i t x∂round n):=(hUm i hi).lintegral_prod_right'
  have hbM:Measurable (fun t=>b*∫⁻x,U i t x∂round n):=measurable_const.mul hm
  change w i*(∫⁻t,a*(∫⁻x,V i t x∂round n)+b*(∫⁻x,U i t x∂round n)∂logTime T)≤
    a*(w i*∫⁻t,∫⁻x,V i t x∂round n∂logTime T)+b*(w i*∫⁻t,∫⁻x,U i t x∂round n∂logTime T)
  rw [lintegral_add_right (fun t=>a*∫⁻x,V i t x∂round n) hbM,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul _ hm,mul_add]
  exact le_of_eq (by unfold a b;ac_rfl)
end YauGap.Recovery
