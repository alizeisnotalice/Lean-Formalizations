module

public import Gap.Recovery.PerturbationWeakPadded
public import Gap.Recovery.PerturbationPrimitivePadding

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- The positive perturbation bound on the actual volume H¹ graph,
expressed using an integrable positive Fisher majorant. The heat and
curl are those of the same physical density. -/
theorem actual_positive_angular_perturbation_weak_open {n : ℕ} (hn : 2 ≤ n)
    {ρ v F : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dv : Amb n → Amb n} (hv : VolumeHOne v dv) (hvm : Measurable v)
    {M s l q E H : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 < q) (hq₁ : q < 1) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVb : ∀ x, ‖x‖ = Real.sqrt n → v x ∈ Icc 0 M)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*v) x ≤ s*q)
    (hF : Integrable F (weighted ρ)) (hF₀ : 0 ≤ᵐ[weighted ρ] F)
    (hFi : ∀ᵐ x ∂weighted ρ, ⟪A x (dv x),dv x⟫_ℝ ≤ v x*F x)
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hv.1.toLp v) (hv.2.1.toLp dv)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    s⁻¹*RoundNormal.angularI n (by omega : 0 < n) ρ A l (v ∘ radial n) (v ∘ radial n) ≤
      perturbationDefectBudget s (normalDefect ρ A v) (2*E) (2*H)+perturbationFisherConstant*Real.sqrt q*
        ((∫ x,v x ∂weighted ρ)+(∫ x,F x ∂weighted ρ)) := by
  let hn₀ : 0 < n := by omega
  let μ := round n
  let K := weakAnnulusNormalCurl hn₀ h (hv.1.toLp v) (hv.2.1.toLp dv)
  have hCurl₀ : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := hCurl
  obtain ⟨D⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  obtain ⟨x₀,hx₀⟩ := (round_support n).exists
  have hUp : 0 < D.upper := (D.lower_pos.trans_le (D.lower_le _ hx₀)).trans_le (D.le_upper _ hx₀)
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  let W₀ := fun j => regularizedCharge D (t j) v
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hV₀ : 0 ≤ᵐ[μ] v := (round_support n).mono fun x hx => (hVb x hx).1
  obtain ⟨hWs,hWm,hWd⟩ := round_density_heat_volumeHOne hn₀ D h.1 hv
  have hWL (j : ℕ) : MemLp (W₀ j) 2 μ := memLp_roundSupport (round_support n) (hWs j).2.continuous
  have hLim := tendsto_toLp_of_norm_sq_difference hWL hv.1
    (by simpa only [W₀,t,regularizedCharge,Real.norm_eq_abs,sq_abs] using hWm)
  obtain ⟨k,hk,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hLim).exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂μ, ∀ j, ((hWL (k j)).toLp (W₀ (k j))) x = W₀ (k j) x :=
    ae_all_iff.mpr fun j => (hWL (k j)).coeFn_toLp
  let W := W₀ ∘ k
  have hpW : ∀ᵐ x ∂μ, Tendsto (fun j => W j x) atTop (𝓝 (v x)) := by
    filter_upwards [hRep,hPoint,hv.1.coeFn_toLp] with x hx hy hz
    have hh : Tendsto (fun j => (hWL (k j)).toLp (W₀ (k j)) x) atTop (𝓝 (hv.1.toLp v x)) := hy
    rw [hz] at hh
    exact hh.congr hx
  have hρV : MemLp (ρ*v) 2 μ := by
    simpa only [mul_comm ρ v] using (volumeHOne_mul_smooth hv h.1).1
  have hρB : ∀ᵐ x ∂μ, |ρ x*v x| ≤ D.upper*M := by
    filter_upwards [round_support n] with x hx
    rw [abs_mul,abs_of_nonneg ((h.2.2.2 x hx).1.le),abs_of_nonneg (hVb x hx).1]
    exact mul_le_mul (D.le_upper _ hx) (hVb x hx).2 (hVb x hx).1 hUp.le
  let B := max M (D.upper*M/D.lower)
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  have hWb (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : W j x ∈ Icc 0 B :=
    ⟨regularizedCharge_nonneg hn₀ D (ht _) hV₀ hx,
      (le_abs_self _).trans ((regularizedCharge_abs_le hn₀ D (ht _) (mul_nonneg hUp.le hM)
        (hρV.integrable (by norm_num)) hρB hx).trans (le_max_right _ _))⟩
  have hvB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : v x ∈ Icc 0 B :=
    ⟨(hVb x hx).1,(hVb x hx).2.trans (le_max_left _ _)⟩
  let u := l*D.upper/s
  have hu : 0 < u := by dsimp [u]; positivity
  let ε₀ := (1-q)/(2*u)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let ε := fun j : ℕ => ε₀*(1/((j:ℝ)+1))
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεB (j : ℕ) : ε j ≤ ε₀ := by
    apply mul_le_of_le_one_right hε₀.le
    exact (div_le_one (show 0 < (j:ℝ)+1 by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hεq (j : ℕ) : q+ε j*u ≤ 1 := by
    have he : ε₀*u = (1-q)/2 := by dsimp [ε₀]; field_simp
    linarith only [hq₁,he,mul_le_mul_of_nonneg_right (hεB j) hu.le]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε₀
  let Z := fun j x => v x+ε j
  let zL := fun j => hv.1.toLp v + ε j • lpOne μ
  have hZ₂ (j : ℕ) : MemLp (Z j) 2 μ := hv.1.add (memLp_const _)
  have hz (j : ℕ) : (hZ₂ j).toLp (Z j) = zL j := by
    apply Lp.ext
    filter_upwards [(hZ₂ j).coeFn_toLp,hv.1.coeFn_toLp,
      lpOne_ae μ,Lp.coeFn_smul (ε j) (lpOne μ),Lp.coeFn_add (hv.1.toLp v) (ε j • lpOne μ)]
      with x hx hvx hOne hSm hAdd
    rw [hx]
    change v x+ε j = zL j x
    rw [show zL j x = _ from hAdd,Pi.add_apply,hvx,hSm,Pi.smul_apply,hOne,smul_eq_mul,mul_one]
  let KZ := fun j => weakAnnulusNormalCurl hn₀ h (zL j) (hv.2.1.toLp dv)
  have hZ : Tendsto zL atTop (𝓝 (hv.1.toLp v)) := by
    simpa only [zero_smul,add_zero] using (hεlim.smul (tendsto_const_nhds (x := lpOne μ))).const_add (hv.1.toLp v)
  have hKZ : Tendsto KZ atTop (𝓝 K) := by
    let b := (hv.1.toLp v,hv.2.1.toLp dv)
    let a := fun j => (zL j,hv.2.1.toLp dv)
    have hPair : Tendsto a atTop (𝓝 b) := hZ.prodMk_nhds tendsto_const_nhds
    have hCt : ContinuousAt (Function.uncurry (weakAnnulusNormalCurl hn₀ h)) b :=
      (weakAnnulusNormalCurl_continuous hn₀ h).continuousAt
    change Tendsto (Function.uncurry (weakAnnulusNormalCurl hn₀ h) ∘ a) atTop
      (𝓝 (Function.uncurry (weakAnnulusNormalCurl hn₀ h) b))
    exact hCt.tendsto.comp hPair
  let N := fun (w : Amb n → ℝ) => RoundNormal.angularI n hn₀ ρ A l (w ∘ radial n) (w ∘ radial n)
  let J := fun (w : Amb n → ℝ) => ∫ x,w x ∂weighted ρ
  have hStep (j : ℕ) : s⁻¹*N (Z j) ≤
      perturbationDefectBudget s (normalDefect ρ A (Z j)) (2*E) (2*H+2*l*‖KZ j-K‖^2) +
        perturbationFisherConstant*Real.sqrt (q+ε j*u)*(J (Z j)+∫ x,F x ∂weighted ρ) := by
    have hJ (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        Endpoint.roundHeatPrimitive n l (ρ*(fun y => W i y+ε j)) x ≤ s*(q+ε j*u) := by
      have hh := round_primitive_heat_padded hn₀ D h.1 hl.le (ht (k i)) (mul_nonneg hUp.le hM)
        (hε j).le hρV hρB hVJ hx
      refine hh.trans_eq ?_
      dsimp [u]
      field_simp
    have hS := actual_padded_positive_perturbation hn h D hv.1 hv.2.1 hvm hB (hε j) hs hl hl₁
      (add_pos_of_pos_of_nonneg hq (mul_nonneg (hε j).le hu.le)) (hεq j) hE hH hvB hDiv K hCurl₀
      (fun i => (hWs (k i)).2) hWb hJ hpW (hWm.comp hk.tendsto_atTop) (hWd.comp hk.tendsto_atTop)
    dsimp only at hS
    rw [hz j] at hS
    have hA : ∀ᵐ x ∂weighted ρ, 0 ≤ v x := h.2.2.1.2.1.mono fun x hx => (hVb x hx).1
    have hFb := padded_fisher_le_majorant h D hv.2.1 hvm hA hF hF₀ hFi (hε j)
    exact hS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hFb)
      (mul_nonneg perturbationFisherConstant_nonneg (Real.sqrt_nonneg _))))
  have hZb (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |Z j x| ≤ B+ε₀ := by
    change |v x+ε j| ≤ B+ε₀
    rw [abs_of_nonneg (add_nonneg (hvB x hx).1 (hε j).le)]
    exact add_le_add (hvB x hx).2 (hεB j)
  have hVb' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |v x| ≤ B+ε₀ := by
    rw [abs_of_nonneg ((hvB x hx).1)]
    exact (hvB x hx).2.trans (le_add_of_nonneg_right hε₀.le)
  have hZM : Tendsto (fun j => ∫ x,(Z j x-v x)^2 ∂μ) atTop (𝓝 0) := by
    have he (j : ℕ) : (∫ x,(Z j x-v x)^2 ∂μ) = (ε j)^2 := by simp [Z]
    simp only [he]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hεlim.pow 2
  have hMass := weak_weighted_integral_convergence D hZ₂ hv.1 hZM
  obtain ⟨C₀,hC₀,hLip⟩ := round_angular_boundedLone_lipschitz hn₀ h (add_nonneg hB hε₀.le)
  have hNL : Tendsto (fun j => N (Z j)) atTop (𝓝 (N v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hUp := (round_bounded_lone_of_ltwo hZ₂ hv.1 hZM).const_mul C₀
    rw [mul_zero] at hUp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact hLip l (hvm.add measurable_const) hvm (hZb j) hVb')
  have hZm (j : ℕ) : AEStronglyMeasurable (Z j) μ := (hvm.add measurable_const).aestronglyMeasurable
  have hNormal := normalDefect_bounded_convergence (W := Z) (V := v) h hZm (fun j => (round_support n).mono (hZb j))
    (ae_of_all _ fun x => by simpa only [Z,add_zero] using hεlim.const_add (v x))
  let c := 16+8/(1-Real.exp (-1))
  have hCurlLimit : Tendsto (fun j => 2*H+2*l*‖KZ j-K‖^2) atTop (𝓝 (2*H)) := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (((hKZ.sub_const K).norm.pow 2).const_mul (2*l)).const_add (2*H)
  have hDef := (((hNormal.const_mul 4).add_const (24*(8+c/2)*(2*E))).add
    (hCurlLimit.const_mul (12*(8+5*c)))).const_mul s⁻¹
  have hqL : Tendsto (fun j => Real.sqrt (q+ε j*u)) atTop (𝓝 (Real.sqrt q)) := by
    have he := (hεlim.mul_const u).const_add q
    rw [zero_mul,add_zero] at he
    exact (Real.continuous_sqrt.tendsto _).comp he
  have hRight := hDef.add ((hqL.const_mul perturbationFisherConstant).mul (hMass.add_const (∫ x,F x ∂weighted ρ)))
  exact le_of_tendsto_of_tendsto' (hNL.const_mul s⁻¹) hRight hStep

end YauGap.Recovery
