module
public import R532.Gliding.CubicRawAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem cubicRawAmplitude_smooth (s γ κ N lam δ:ℝ):ContDiff ℝ 1 (cubicRawAmplitude s γ κ N lam δ):=
  (cubicRawFactor_smooth s γ κ N lam).mul ((cubicBumpComplex_smooth δ).of_le (by norm_num))

theorem cubicRawAmplitude_uniform {α a s γ κ δ:ℝ}(hα:0<α)(ha:0<a)(hs:0≤s)(hδ:0<δ)(hδ₁:δ≤1/4):
    ∃M>0,∀ᶠ N:ℝ in atTop,∀x∈Icc (-δ) δ,
      ‖cubicRawAmplitude s γ κ N (cubicPacketLambda α a N) δ x‖≤M∧
      ‖deriv (cubicRawAmplitude s γ κ N (cubicPacketLambda α a N) δ) x‖≤M:=by
  obtain ⟨C,hC,hFactor⟩:=cubicRawFactor_uniform (s:=s) (γ:=γ) (κ:=κ) hα ha hs
  obtain ⟨D,hD,hBump⟩:=cubicBumpComplex_bounds δ
  refine ⟨2*C*D+1,by positivity,?_⟩
  filter_upwards [hFactor] with N hF
  intro x hx
  let lam:=cubicPacketLambda α a N
  have hx':x∈Icc (-(1/4:ℝ)) (1/4):=⟨by linarith [hx.1],hx.2.trans hδ₁⟩
  have H:=hF.2 x hx'
  have J:=hBump x hx
  unfold cubicRawAmplitude
  change ‖cubicRawFactor s γ κ N lam x*cubicBumpComplex δ x‖≤_ ∧ ‖deriv (cubicRawFactor s γ κ N lam*cubicBumpComplex δ) x‖≤_
  rw [norm_mul,deriv_mul ((cubicRawFactor_smooth s γ κ N lam).differentiable (by norm_num) x) ((cubicBumpComplex_smooth δ).differentiable (by norm_num) x)]
  constructor
  · exact (mul_le_mul H.1 J.1 (norm_nonneg _) hC.le).trans (by nlinarith [mul_nonneg hC.le hD])
  · calc
      _≤‖deriv (cubicRawFactor s γ κ N lam) x*cubicBumpComplex δ x‖+‖cubicRawFactor s γ κ N lam x*deriv (cubicBumpComplex δ) x‖:=norm_add_le _ _
      _≤C*D+C*D:=by rw [norm_mul,norm_mul];exact add_le_add (mul_le_mul H.2 J.1 (norm_nonneg _) hC.le) (mul_le_mul H.1 J.2.1 (norm_nonneg _) hC.le)
      _≤_:=by linarith

def cubicWeightedDerivAmp (lam δ x:ℝ):ℂ:=(Complex.I*((1+x/lam:ℝ):ℂ))*cubicBumpComplex δ x

theorem cubicWeightedDerivAmp_smooth (lam δ:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicWeightedDerivAmp lam δ):=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.div_const lam)))).mul (cubicBumpComplex_smooth δ)

theorem cubicWeightedDerivAmp_deriv (lam δ x:ℝ):
    deriv (cubicWeightedDerivAmp lam δ) x=
      Complex.I*((1/lam:ℝ):ℂ)*cubicBumpComplex δ x+
      Complex.I*((1+x/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x:=by
  have hL:HasDerivAt (fun y:ℝ=>1+y/lam) (1/lam) x:=((hasDerivAt_id x).div_const lam).const_add 1
  have H:=((hL.ofReal_comp).const_mul Complex.I).mul ((cubicBumpComplex_smooth δ).differentiable (by norm_num) x).hasDerivAt
  exact H.deriv

theorem cubicWeightedDerivAmp_deriv2 (lam δ x:ℝ):
    deriv (deriv (cubicWeightedDerivAmp lam δ)) x=
      2*Complex.I*((1/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x+
      Complex.I*((1+x/lam:ℝ):ℂ)*deriv (deriv (cubicBumpComplex δ)) x:=by
  rw [show deriv (cubicWeightedDerivAmp lam δ)=fun x=>Complex.I*((1/lam:ℝ):ℂ)*cubicBumpComplex δ x+
      Complex.I*((1+x/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x by funext x;exact cubicWeightedDerivAmp_deriv lam δ x]
  have hL:HasDerivAt (fun y:ℝ=>1+y/lam) (1/lam) x:=((hasDerivAt_id x).div_const lam).const_add 1
  have hA:=((cubicBumpComplex_smooth δ).differentiable (by norm_num) x).hasDerivAt
  have hd:ContDiff ℝ (⊤:ℕ∞) (deriv (cubicBumpComplex δ)):=(cubicBumpComplex_smooth δ).deriv'
  have hD:HasDerivAt (deriv (cubicBumpComplex δ)) (deriv (deriv (cubicBumpComplex δ)) x) x:=
    (hd.differentiable (by norm_num) x).hasDerivAt
  have H:=(hA.const_mul (Complex.I*((1/lam:ℝ):ℂ))).add (((hL.ofReal_comp).const_mul Complex.I).mul hD)
  change HasDerivAt ((fun x=>Complex.I*((1/lam:ℝ):ℂ)*cubicBumpComplex δ x)+
    (fun x=>Complex.I*((1+x/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x)) _ x at H
  change deriv ((fun x:ℝ=>Complex.I*((1/lam:ℝ):ℂ)*cubicBumpComplex δ x)+(fun x=>Complex.I*((1+x/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x)) x=_
  rw [H.deriv];ring

theorem cubicWeightedDerivAmp_bounds {δ:ℝ}(hδ:0<δ)(hδ₁:δ≤1/4):
    ∃M≥0,∀lam:ℝ,1≤lam→∀x∈Icc (-δ) δ,
      ‖cubicWeightedDerivAmp lam δ x‖≤M∧‖deriv (cubicWeightedDerivAmp lam δ) x‖≤M∧
      ‖deriv (deriv (cubicWeightedDerivAmp lam δ)) x‖≤M:=by
  obtain ⟨C,hC,hB⟩:=cubicBumpComplex_bounds δ
  refine ⟨4*C,by positivity,?_⟩
  intro lam hlam x hx
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have H:=cubicPacketSmall_base hlam ((abs_le.mpr hx).trans (hδ₁.trans (by norm_num)))
  have hX:0<1+x/lam:=(by norm_num : 0<(1/2:ℝ)).trans_le H.1
  have hB':‖((1+x/lam:ℝ):ℂ)‖≤2:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX];linarith [H.2]
  have hInv:‖((1/lam:ℝ):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)];exact (div_le_one hlam₀).mpr hlam
  have h₁:=hB x hx
  have hMain:∀z:ℂ,‖z‖≤C→‖Complex.I*((1+x/lam:ℝ):ℂ)*z‖≤2*C:=by intro z hz;rw [norm_mul,norm_mul,Complex.norm_I,one_mul];exact mul_le_mul hB' hz (norm_nonneg _) (by norm_num)
  have hLin:∀z:ℂ,‖z‖≤C→‖Complex.I*((1/lam:ℝ):ℂ)*z‖≤C:=by intro z hz;rw [norm_mul,norm_mul,Complex.norm_I,one_mul];exact (mul_le_mul hInv hz (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨(hMain _ h₁.1).trans (by linarith),?_,?_⟩
  · rw [cubicWeightedDerivAmp_deriv]
    exact (norm_add_le _ _).trans ((add_le_add (hLin _ h₁.1) (hMain _ h₁.2.1)).trans (by linarith))
  · rw [cubicWeightedDerivAmp_deriv2,show (2:ℂ)*Complex.I*((1/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x=
        2*(Complex.I*((1/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x) by ring]
    have h:=norm_add_le (2*(Complex.I*((1/lam:ℝ):ℂ)*deriv (cubicBumpComplex δ) x)) (Complex.I*((1+x/lam:ℝ):ℂ)*deriv (deriv (cubicBumpComplex δ)) x)
    rw [norm_mul,Complex.norm_two] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hLin _ h₁.2.1) (by norm_num)) (hMain _ h₁.2.2)).trans (by ring_nf;exact le_rfl))

theorem cubicWeightedDerivAmp_boundary {δ:ℝ}(hδ:0<δ)(lam:ℝ):
    cubicWeightedDerivAmp lam δ (-δ)=0 ∧ cubicWeightedDerivAmp lam δ δ=0 ∧
    deriv (cubicWeightedDerivAmp lam δ) (-δ)=0 ∧ deriv (cubicWeightedDerivAmp lam δ) δ=0:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=cubicBumpComplex_boundary hδ
  simp [cubicWeightedDerivAmp,h₁,h₂,cubicWeightedDerivAmp_deriv,h₃,h₄]

end
end R532
