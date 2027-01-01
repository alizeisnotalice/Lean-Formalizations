module
public import R604.ActualGroupSubadditive

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem groupMaximalL2_aemeasurable {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):AEMeasurable (groupMaximal E v f) volume:=
  groupMaximal_aemeasurable E v f (Lp.aestronglyMeasurable f) (memLp_two_power_finite (Lp.memLp f))

theorem groupMaximalL2_integral_square {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):
    (∫⁻x,(groupMaximal E v f x)^2∂volume)≤(E.card:ℝ≥0∞)*24^s*ENNReal.ofReal ‖f‖^2:=by
  rw [ambientL2_square]
  exact actual_group_finite_strong_two n s E v f (Lp.aestronglyMeasurable f) (memLp_two_power_finite (Lp.memLp f))

theorem groupMaximalL2_finite_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):∀ᵐx:Ambient (n+1)∂volume,groupMaximal E v f x≠⊤:=by
  have hFin: (∫⁻x,(groupMaximal E v f x)^2∂volume)≠⊤:=
    ne_top_of_le_ne_top (by finiteness) (groupMaximalL2_integral_square E v f)
  filter_upwards [ae_lt_top' ((groupMaximalL2_aemeasurable E v f).pow_const 2) hFin] with x hx
  intro hc
  simp [hc] at hx

def groupMaximalL2Fun {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):Ambient (n+1)→ℂ:=fun x=>((groupMaximal E v f x).toReal:ℂ)

theorem groupMaximalL2Fun_memLp {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):MemLp (groupMaximalL2Fun E v f) 2 volume:=by
  have hmeas: AEStronglyMeasurable (groupMaximalL2Fun E v f) volume:=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable ((groupMaximalL2_aemeasurable E v f).ennreal_toReal)).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num:(2:ℝ≥0∞)≠0)]
  rw [eLpNorm_two_power hmeas]
  apply (ENNReal.rpow_lt_top_of_nonneg (by norm_num:0≤(1/2:ℝ)) _)
  apply ne_top_of_le_ne_top (by finiteness: (E.card:ℝ≥0∞)*24^s*ENNReal.ofReal ‖f‖^2≠⊤)
  apply (lintegral_mono_ae ?_).trans (groupMaximalL2_integral_square E v f)
  filter_upwards [groupMaximalL2_finite_ae E v f] with x hx
  simp [groupMaximalL2Fun,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx]

def groupMaximalL2 {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):AmbientL2 (n+1):=
  (groupMaximalL2Fun_memLp E v f).toLp _

theorem groupMaximalL2_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)): (groupMaximalL2 E v f:Ambient (n+1)→ℂ)=ᵐ[volume]groupMaximalL2Fun E v f:=
  MemLp.coeFn_toLp _

theorem groupMaximalL2_norm_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):∀ᵐx:Ambient (n+1)∂volume,
    ENNReal.ofReal ‖groupMaximalL2 E v f x‖=groupMaximal E v f x:=by
  filter_upwards [groupMaximalL2_ae E v f,groupMaximalL2_finite_ae E v f] with x hx htop
  rw [hx,groupMaximalL2Fun,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal htop]

theorem groupMaximalL2_norm {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):‖groupMaximalL2 E v f‖≤Real.sqrt ((E.card:ℝ)*24^s)*‖f‖:=by
  have hI:ENNReal.ofReal ‖groupMaximalL2 E v f‖^2=∫⁻x,(groupMaximal E v f x)^2∂volume:=by
    rw [ambientL2_square]
    apply lintegral_congr_ae
    filter_upwards [groupMaximalL2_norm_ae E v f] with x hx
    rw [ENNReal.ofReal_pow (norm_nonneg _),hx]
  have H:=hI.trans_le (groupMaximalL2_integral_square E v f)
  have H':‖groupMaximalL2 E v f‖^2≤(E.card:ℝ)*24^s*‖f‖^2:=by
    apply ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
    simpa only [ENNReal.ofReal_mul (by positivity:0≤(E.card:ℝ)*24^s),ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow (by norm_num:0≤(24:ℝ)),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] using H
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [mul_pow,Real.sq_sqrt (by positivity)]

end
end R604
