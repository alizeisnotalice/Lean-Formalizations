module
public import R532.ActualCFJLZIndicatorFourier

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem weightedSix_cutoff_le (χ:Plane→ℂ)(Z:Plane→ℂ)(N W:Plane→ℝ)
    {D:ℝ}(hD:0 ≤ D)(hN:∀x,0 < N x)(hW:∀x,0 < W x)
    (hχ:∀x,‖χ x‖^3*N x ≤ D*W x)(hZ:Measurable Z)(hNm:Measurable N):
    weightedSix (fun x=>χ x*Z x) W ≤ ENNReal.ofReal (D^2)*weightedSix Z N:=by
  unfold weightedSix
  have hm:∀x,sixthDensity (fun x=>χ x*Z x) x*weightInv W x ≤ 
      ENNReal.ofReal (D^2)*(sixthDensity Z x*weightInv N x):=by
    intro x
    unfold sixthDensity weightInv
    rw [norm_mul,mul_pow,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh:=pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hN x).le) (hχ x) 2
    have hh':‖χ x‖^6*(N x)^2 ≤ D^2*(W x)^2:=by
      convert hh using 1 <;> ring
    simp only [mul_one_div,←mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hW x)) (sq_pos_of_pos (hN x))).2
    nlinarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ ‖Z x‖^6 by positivity)]
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal (D^2)*(sixthDensity Z x*weightInv N x):=lintegral_mono hm
    _ = _:=lintegral_const_mul _ ((sixthDensity_measurable hZ).mul (weightInv_measurable hNm))

/-- The exact interior-level weighted step (2.26), once the actual
localized support hypotheses have been established from the phase/path.
The comparison constant consists solely of the two Schwartz moments and
the genuine cutoff bound; the common physical Jacobian cancels. -/
theorem actual_CFJLZ_weighted_stage {R Q sep ρ C D:ℝ}(hR:0 ≤ R)(hQ:0 ≤ Q)(hsep:0 < sep)
    (hρ:0 < ρ)(hC:0 ≤ C)(hD:0 ≤ D)(Nexp:ℕ)(Ψ:Packet)(hΨ:Ψ 0 ≠ 0):
    ∃K:ℝ≥0∞,K<∞ ∧ ∀n (v A H L:ℝ)(hA:0 < A)(hH:0 < H)(hL:0 < L),
      L=(2:ℝ)^n → A*L^2 ≤ H → ∀(E:Plane≃L[ℝ]Plane)(b:Plane){ι:Type*}
      (S:Finset ι)(c:ι→ℝ)(Y:ι→Packet)(W:ι→Plane→ℝ)(Wparent:Plane→ℝ)(χ:Plane→ℂ),
      S.Nonempty → (∀i∈S,∀z,0 < W i z) → (∀i∈S,Measurable (W i)) →
      (∀i∈S,weightComparable (W i) C v A H Nexp) →
      weightComparable (fun z=>∑i∈S,W i z) C v A H Nexp →
      (∀x,0 < Wparent x) →
      (∀x,‖χ x‖^3*(∑i∈S,W i x) ≤ D*Wparent x) →
      (∀i∈S,∀j∈S,i ≠ j → sep/L ≤ |c i-c j|) →
      (∀u,∀i∈S,ForwardSupport (affinePacket E b
        (physicalLocalPacket (localizationKernel Ψ v A L hA hL) (Y i) u))
        (localizedCap R Q (gridWidth 1 n) (c i))) →
      weightedSix (fun x=>χ x*(∑i∈S,Y i:Packet) x) Wparent ≤
        K*ENNReal.ofReal (L^ρ)*∑i∈S,weightedSix (Y i) (W i):=by
  obtain ⟨K,hK,h⟩:=localized_weighted_L6 hR hQ hsep hρ
  let l:=kernelLowerMoment Ψ C Nexp
  let U:=kernelUpperMoment Ψ C Nexp
  have hl0:l ≠ 0:=(kernelLowerMoment_pos Ψ hC Nexp hΨ).ne'
  have hlt:l ≠ ∞:=(kernelLowerMoment_lt_top Ψ hC Nexp).ne
  have hU:U < ∞:=kernelUpperMoment_lt_top Ψ hC Nexp
  refine ⟨ENNReal.ofReal (D^2)*ENNReal.ofReal K*U*l⁻¹,?_ ,?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hU)
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hl0))
  intro n v A H L hA hH hL hscale hAH E b ι S c Y W WP χ hS hw hWm hWcomp hNcomp hWP hχ hs hf
  let ψ:=localizationKernel Ψ v A L hA hL
  let N:=fun z=>∑i∈S,W i z
  let J:ℝ≥0∞:=planeFactor (localizationMap v A L hA hL)
  have hJ0:J ≠ 0:=by
    unfold J
    exact_mod_cast (planeFactor_pos (localizationMap v A L hA hL)).ne'
  have hJt:J ≠ ∞:=ENNReal.coe_ne_top
  have hN:∀x,0 < N x:=fun x=>Finset.sum_pos' (fun i hi=>(hw i hi x).le)
    ⟨hS.choose,hS.choose_spec,hw _ hS.choose_spec x⟩
  have hNm:Measurable N:=Finset.measurable_fun_sum _ hWm
  have hs':∀i∈S,∀j∈S,i ≠ j → sep*gridWidth 1 n ≤ |c i-c j|:=by
    intro i hi j hj hij
    simpa [gridWidth,←hscale,div_eq_mul_inv] using hs i hi j hj hij
  have hh:=h n E b S c ψ Y W hS hw hs' hf
  have hk (x:Plane):J*l*weightInv N x ≤ kernelWeight ψ N x:=
    (localization_kernel_compare Ψ hC hA hH hL hAH hN hNcomp x).1
  have hk' (i:ι)(hi:i∈S)(x:Plane):kernelWeight ψ (W i) x ≤ J*U*weightInv (W i) x:=
    (localization_kernel_compare Ψ hC hA hH hL hAH (hw i hi) (hWcomp i hi) x).2
  have H:=weighted_local_recursion S (fun i=>Y i) (∑i∈S,Y i:Packet) ψ N W
    (fun i hi=>(Y i).continuous.measurable) (∑i∈S,Y i:Packet).continuous.measurable
    ψ.continuous.measurable hNm hWm hk hk' hh
  have hcoeff:ENNReal.ofReal (K*(2:ℝ)^(ρ*(n:ℝ)))=ENNReal.ofReal K*ENNReal.ofReal (L^ρ):=by
    rw [hscale,←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ) ρ,ENNReal.ofReal_mul hK.le]
  rw [hcoeff] at H
  have hhcancel:=mul_le_mul_right H (J⁻¹*l⁻¹)
  have hcancel:J⁻¹*J=1:=ENNReal.inv_mul_cancel hJ0 hJt
  have hlcancel:l⁻¹*l=1:=ENNReal.inv_mul_cancel hl0 hlt
  have hhleft:J⁻¹*l⁻¹*(J*l*weightedSix (∑i∈S,Y i:Packet) N)=weightedSix (∑i∈S,Y i:Packet) N:=by
    rw [show J⁻¹*l⁻¹*(J*l*weightedSix (∑i∈S,Y i:Packet) N)=(J⁻¹*J)*(l⁻¹*l)*weightedSix (∑i∈S,Y i:Packet) N by ac_rfl,hcancel,hlcancel,one_mul,one_mul]
  rw [hhleft] at hhcancel
  calc
    _ ≤ ENNReal.ofReal (D^2)*weightedSix (∑i∈S,Y i:Packet) N:=
      weightedSix_cutoff_le χ (∑i∈S,Y i:Packet) N WP hD hN hWP hχ (∑i∈S,Y i:Packet).continuous.measurable hNm
    _ ≤ ENNReal.ofReal (D^2)*(J⁻¹*l⁻¹*(ENNReal.ofReal K*ENNReal.ofReal (L^ρ)*(J*U)*
        ∑i∈S,weightedSix (Y i) (W i))):=mul_le_mul_right hhcancel _
    _ = _:=by
      rw [show ENNReal.ofReal (D^2)*(J⁻¹*l⁻¹*(ENNReal.ofReal K*ENNReal.ofReal (L^ρ)*(J*U)*
        ∑i∈S,weightedSix (Y i) (W i)))=(J⁻¹*J)*(ENNReal.ofReal (D^2)*ENNReal.ofReal K*U*l⁻¹*
        ENNReal.ofReal (L^ρ)*∑i∈S,weightedSix (Y i) (W i)) by ac_rfl,hcancel,one_mul]

end
end R532.Decoupling
