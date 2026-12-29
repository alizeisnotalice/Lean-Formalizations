module
public import R532.Gliding.NormalizedAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem glideLocal_scale_powers:
    ∀ᶠ N:ℝ in atTop,∀M:ℝ,N^(3/4:ℝ)≤M→M≤N^(3/2:ℝ)→
      ∀x∈Icc (-1/4:ℝ) (1/4),N^(1/2:ℝ)≤M*(1+x) ∧ M*(1+x)≤N^2:=by
  filter_upwards [(tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).eventually_ge_atTop (4/3),
    (tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).eventually_ge_atTop (5/4),eventually_gt_atTop (0:ℝ)] with N hN₁ hN₂ hN
  intro M hL hU x hx
  have hM:0<M:=(Real.rpow_pos_of_pos hN _).trans_le hL
  have hxL:3/4≤1+x:=by linarith [hx.1]
  have hxU:1+x≤5/4:=by linarith [hx.2]
  constructor
  · calc
      _≤N^(1/2:ℝ)*(N^(1/4:ℝ)*(3/4)):=
        le_mul_of_one_le_right (Real.rpow_nonneg hN.le _) (by linarith)
      _=N^(3/4:ℝ)*(3/4):=by rw [← mul_assoc,← Real.rpow_add hN];norm_num
      _≤M*(1+x):=mul_le_mul hL hxL (by norm_num) hM.le
  · calc
      _≤N^(3/2:ℝ)*(5/4):=mul_le_mul hU hxU (by linarith) (Real.rpow_nonneg hN.le _)
      _≤N^(3/2:ℝ)*N^(1/2:ℝ):=mul_le_mul_of_nonneg_left hN₂ (Real.rpow_nonneg hN.le _)
      _=N^2:=by rw [← Real.rpow_add hN];norm_num

theorem glideNormalizedAmplitude_uniform {s γ κ:ℝ}(hs:0≤s):
    ∀ᶠ N:ℝ in atTop,∀M:ℝ,N^(3/4:ℝ)≤M→M≤N^(3/2:ℝ)→
      ∀x∈Icc (-1/4:ℝ) (1/4),
        ‖glideNormalizedAmplitude s γ κ N M x‖≤
          2*(3/4:ℝ)^(-s) ∧
        ‖deriv (glideNormalizedAmplitude s γ κ N M) x‖≤
          (4/3)*(|s|+|γ|+|κ|)*(2*(3/4:ℝ)^(-s)):=by
  filter_upwards [glideLocal_scale_powers,glideLogWeight_uniform_inverse_bound γ κ,eventually_gt_atTop (0:ℝ)] with N hP hW hN
  intro M hL hU x hx
  have hM:0<M:=(Real.rpow_pos_of_pos hN _).trans_le hL
  have hW':∀x∈Icc (-1/4:ℝ) (1/4),actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ (M*(1+x))≤2:=
    fun x hx=>hW _ (hP M hL hU x hx).1 (hP M hL hU x hx).2
  exact ⟨glideNormalizedAmplitude_bound hs hM hW' hx,glideNormalizedAmplitude_deriv_bound hs hM hW' hx⟩

theorem glideNormalizedAmplitude_limit {s γ κ:ℝ}{N M L:ℕ→ℝ}
    (hN:Tendsto N atTop atTop)(hM:Tendsto M atTop atTop)(hL:Tendsto L atTop atTop)
    (hP:∀ᶠ i:ℕ in atTop,(N i)^(3/4:ℝ)≤M i ∧ M i≤(N i)^(3/2:ℝ))(z:ℝ):
    Tendsto (fun i=>glideNormalizedAmplitude s γ κ (N i) (M i) (z/L i)) atTop (𝓝 1):=by
  have hx:Tendsto (fun i=>z/L i) atTop (𝓝 0):=hL.const_div_atTop _
  have hX:∀ᶠ i:ℕ in atTop,z/L i∈Icc (-1/4:ℝ) (1/4):=by
    filter_upwards [hx.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
      hx.eventually (eventually_gt_nhds (by norm_num : (-1/4:ℝ)<0))] with i hi hj
    exact ⟨hj.le,hi.le⟩
  let Y:=fun i=>M i*(1+z/L i)
  have hPower:∀ᶠ i:ℕ in atTop,(N i)^(1/2:ℝ)≤Y i ∧ Y i≤(N i)^2:=by
    filter_upwards [hP,hN.eventually glideLocal_scale_powers,hX] with i hi hp hx
    exact hp (M i) hi.1 hi.2 _ hx
  have hW:=glideLogWeight_ratio hN hPower γ κ
  have hWi:Tendsto (fun i=>actualLogWeight 0 γ κ (N i)/actualLogWeight 0 γ κ (Y i)) atTop (𝓝 1):=by
    have H:=hW.inv₀ one_ne_zero
    simpa only [inv_div,inv_one,Pi.inv_apply] using H
  have hJ:Tendsto (fun i=>actualJapanese (Y i)/M i) atTop (𝓝 1):=by
    have hZ:Tendsto (fun i=>(M i)⁻¹^2+(1+z/L i)^2) atTop (𝓝 (0^2+(1+0)^2)):=
      (hM.inv_tendsto_atTop.pow 2).add ((hx.const_add 1).pow 2)
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hZ
    change Tendsto (fun i=>Real.sqrt ((M i)⁻¹^2+(1+z/L i)^2)) atTop (𝓝 (Real.sqrt (0^2+(1+0)^2))) at H
    have H':Tendsto (fun i=>Real.sqrt ((M i)⁻¹^2+(1+z/L i)^2)) atTop (𝓝 1):=by simpa only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,one_pow,zero_add,Real.sqrt_one,Function.comp_apply] using H
    refine H'.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with i hi
    unfold actualJapanese Y
    calc
      _=Real.sqrt ((1+(M i*(1+z/L i))^2)/(M i)^2):=by congr 1;field_simp
      _= _:=by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hi.le]
  have hJi:Tendsto (fun i=>M i/actualJapanese (Y i)) atTop (𝓝 1):=by
    simpa only [inv_div,inv_one,Pi.inv_apply] using hJ.inv₀ one_ne_zero
  have hPow:= (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hJi
  have hT:Tendsto (fun i=>(M i/actualJapanese (Y i))^s*(actualLogWeight 0 γ κ (N i)/actualLogWeight 0 γ κ (Y i))) atTop (𝓝 1):=by
    simpa only [Function.comp_apply,Real.one_rpow,mul_one] using hPow.mul hWi
  have hComplex:=Complex.continuous_ofReal.continuousAt.tendsto.comp hT
  simp only [Complex.ofReal_one] at hComplex
  refine hComplex.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 0] with i hi
  unfold glideNormalizedAmplitude
  rw [glidePowerAmplitude_eq]
  change (((M i/actualJapanese (Y i))^s*(actualLogWeight 0 γ κ (N i)/actualLogWeight 0 γ κ (Y i)):ℝ):ℂ)=((M i^s*actualLogWeight 0 γ κ (N i)*(actualJapanese (Y i)^(-s)/actualLogWeight 0 γ κ (Y i)):ℝ):ℂ)
  apply congrArg Complex.ofReal
  rw [Real.div_rpow hi.le (zero_le_one.trans (actualJapanese_ge_one _)),Real.rpow_neg (zero_le_one.trans (actualJapanese_ge_one _))]
  ring

theorem glideNormalized_stationary {α γ κ:ℝ}(hα:0<α)(hα₁:α<1){N M L:ℕ→ℝ}
    (hN:Tendsto N atTop atTop)(hM:Tendsto M atTop atTop)(hL:Tendsto L atTop atTop)
    (hP:∀ᶠ i:ℕ in atTop,(N i)^(3/4:ℝ)≤M i ∧ M i≤(N i)^(3/2:ℝ)):
    Tendsto (fun i:ℕ=>(L i:ℂ)*(∫x in -1/4..1/4,glideNormalizedAmplitude (α/2) γ κ (N i) (M i) x*
      actualPhaseExp (fun y=>(L i)^2*(actualFractionalStationaryRaw α y-(1-α))) x)) atTop
      (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  let s:ℝ:=α/2
  let C:ℝ:=max (2*(3/4:ℝ)^(-s)) ((4/3)*(|s|+|γ|+|κ|)*(2*(3/4:ℝ)^(-s)))
  have hC:0≤C:=(by positivity : 0≤2*(3/4:ℝ)^(-s)).trans (le_max_left _ _)
  have hA:=glideNormalizedAmplitude_uniform (s:=s) (γ:=γ) (κ:=κ) (show 0≤s by unfold s;positivity)
  have hB:∀ᶠ i:ℕ in atTop,∀x∈Icc (-1/4:ℝ) (1/4),‖glideNormalizedAmplitude s γ κ (N i) (M i) x‖≤C ∧ ‖deriv (glideNormalizedAmplitude s γ κ (N i) (M i)) x‖≤C:=by
    filter_upwards [hN.eventually hA,hP] with i hAi hi
    intro x hx
    have H:=hAi (M i) hi.1 hi.2 x hx
    exact ⟨H.1.trans (le_max_left _ _),H.2.trans (le_max_right _ _)⟩
  have H:=glideFractional_stationary_sequence hα hα₁ hC (fun i=>glideNormalizedAmplitude s γ κ (N i) (M i)) L hL 1
    (fun i=>glideNormalizedAmplitude_smooth s γ κ (N i) (M i)) hB (glideNormalizedAmplitude_limit hN hM hL hP)
  simpa only [s,one_mul] using H

end
end R532
