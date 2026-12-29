module
public import R532.ActualKernelFarEnvelope
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- A genuine single bounded integrable envelope on the full real line,
dominating every physical kernel for |t|≤1 outside any neighborhood
of the origin. -/
theorem actual_kernel_away_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    {ε:ℝ}(hε:0<ε):
    ∃H:ℝ→ℝ,Integrable H∧(∃C>0,∀x,0≤H x∧H x≤C)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,ε≤ |x| →‖actualFractionalKernel α s γ κ τ t x‖≤H x:=by
  obtain ⟨A,hA,hNear⟩:=actualKernel_near_nonneg_time hα hα1 hs hs1 γ κ τ
  obtain ⟨B,hB,hFar⟩:=actual_kernel_far_envelope hα hα1 hs γ κ τ
  let a:=min ε 1
  have ha:0<a:=lt_min hε zero_lt_one
  have ha1:a≤1:=min_le_right _ _
  have haε:a≤ε:=min_le_left _ _
  have hN:1≤1/a:=(le_div_iff₀ ha).2 (by simpa using ha1)
  obtain ⟨z,hz,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hN)
    (actualLogWeight_smooth γ κ τ).continuous.continuousOn
  let w:=actualLogWeight γ κ τ z
  have hw:0<w:=actualLogWeight_pos γ κ τ z
  let k:=actualKernelKappa α s
  have hk:0≤k:=by dsimp[k,actualKernelKappa];exact (sub_nonneg.mpr hs1.le).trans (le_max_left _ _)
  let D:=A*a^(-k)/w+B
  have hD:0<D:=by dsimp[D];positivity
  let C:=D*(2:ℝ)^(1+α)
  have hC:0<C:=by dsimp[C];positivity
  let H:ℝ→ℝ:=fun x=>C*(1+|x|)^(-1-α)
  have hI:Integrable H:=by
    have hDim:(Module.finrank ℝ ℝ:ℝ)<1+α:=by simp;linarith
    have I:=integrable_one_add_norm (E:=ℝ) (μ:=volume) hDim
    simpa only [H,Real.norm_eq_abs,neg_add,←sub_eq_add_neg] using I.const_mul C
  refine ⟨H,hI,⟨C,hC,fun x=>⟨by dsimp[H];positivity,?_⟩⟩,?_⟩
  · have hP:(1+|x|)^(-1-α)≤1:=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith)
    exact (mul_le_mul_of_nonneg_left hP hC.le).trans_eq (mul_one _)
  · intro t ht x hx
    let r:=|x|
    have hr0:0<r:=hε.trans_le hx
    by_cases hr:r≤1
    · have hX:actualFractionalKernel α s γ κ τ t x=actualFractionalKernel α s γ κ τ t r:=by
        rcases le_total 0 x with h|h
        · simp [r,abs_of_nonneg h]
        · simp [r,abs_of_nonpos h,actualFractionalKernel_even]
      have hTime:‖actualFractionalKernel α s γ κ τ t r‖≤A*r^(-k)/actualLogWeight γ κ τ (1/r):=by
        rcases le_total 0 t with h|h
        · exact hNear t ⟨h,by simpa [abs_of_nonneg h] using ht⟩ r hr0 hr
        · have H:=actualKernel_time_conj hα hα1 hs (neg_nonneg.mpr h) hr0 hr γ κ τ
          rw [neg_neg] at H
          rw [H,Complex.norm_conj]
          exact hNear (-t) ⟨neg_nonneg.mpr h,by simpa [abs_of_nonpos h] using ht⟩ r hr0 hr
      have hV:1≤1/r∧1/r≤1/a:=
        ⟨(le_div_iff₀ hr0).2 (by simpa using hr),one_div_le_one_div_of_le ha (haε.trans hx)⟩
      have hW:w≤actualLogWeight γ κ τ (1/r):=hMin hV
      have hRp:r^(-k)≤a^(-k):=Real.rpow_le_rpow_of_nonpos ha (haε.trans hx) (neg_nonpos.mpr hk)
      have hR:‖actualFractionalKernel α s γ κ τ t x‖≤D:=by
        rw [hX]
        refine hTime.trans ?_
        calc
          _≤(A*a^(-k))/actualLogWeight γ κ τ (1/r):=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRp hA.le) (actualLogWeight_pos γ κ τ _).le
          _≤A*a^(-k)/w:=div_le_div_of_nonneg_left (by positivity) hw hW
          _≤D:=by dsimp[D];linarith
      refine hR.trans ?_
      change D≤C*(1+r)^(-1-α)
      have hp:(1+r)^(-1-α)≥(2:ℝ)^(-1-α):=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc
        D=C*(2:ℝ)^(-1-α):=by
          dsimp[C]
          rw [mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2),show 1+α+(-1-α)=0 by ring,Real.rpow_zero,mul_one]
        _≤_:=mul_le_mul_of_nonneg_left hp hC.le
    · have hr1:1≤r:=le_of_not_ge hr
      have hR:=hFar t ht x hr1
      refine hR.trans ?_
      change B*r^(-1-α)≤C*(1+r)^(-1-α)
      have hp:(2*r)^(-1-α)≤(1+r)^(-1-α):=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr0.le] at hp
      have hD':B≤D:=by dsimp[D];exact le_add_of_nonneg_left (by positivity)
      calc
        _≤D*r^(-1-α):=mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hr0.le _)
        _=C*((2:ℝ)^(-1-α)*r^(-1-α)):=by
          dsimp[C]
          rw [mul_assoc D ((2:ℝ)^(1+α)),←mul_assoc ((2:ℝ)^(1+α)),←Real.rpow_add (by norm_num : (0:ℝ)<2),
            show 1+α+(-1-α)=0 by ring,Real.rpow_zero,one_mul]
        _≤_:=mul_le_mul_of_nonneg_left hp hC.le

/-- Zero-time kernel from exactly the same symmetric physical inverse
integrals, not a separate choice of the limit. -/
theorem actual_kernel_zero_crosswalk {α s r:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hr:0<r)(hr1:r≤1)(γ κ τ:ℝ):
    actualFractionalKernel α s γ κ τ 0 r=(actualBesselKernel0 s γ κ τ r:ℂ):=by
  have H:=actualEnvelopePhysical_symmetric_limit hα hα1 hs (t:=0) le_rfl hr hr1 γ κ τ
  have H0:=actualBesselPhysical_symmetric_limit hs hs1 γ κ τ hr hr1
  apply tendsto_nhds_unique H
  apply H0.congr'
  exact Eventually.of_forall (fun R=>by
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    unfold actualFractionalPhysicalRayIntegrand actualBesselPhysicalIntegrand actualPhaseExp
    simp)

end
end R532
