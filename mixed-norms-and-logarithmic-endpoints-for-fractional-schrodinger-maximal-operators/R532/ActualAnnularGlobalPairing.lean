module
public import R532.ActualAnnularGeneralFarKernel

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal BigOperators Classical FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace Interval
noncomputable section

def generalDualAmplitude (φ:ℝ→ℝ)(χ:ℝ→ℂ)(z:Plane)(ξ:ℝ):ℂ:=
  conj (χ ξ)*Complex.exp (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)))

theorem generalDualAmplitude_smooth {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){χ:ℝ→ℂ}(hχ:ContDiff ℝ ∞ χ)(z:Plane):
    ContDiff ℝ ∞ (generalDualAmplitude φ χ z):=by
  unfold generalDualAmplitude
  have hConj:ContDiff ℝ ∞ (fun x=>conj (χ x)):=Complex.conjCLE.contDiff.comp hχ
  have hPhase:ContDiff ℝ ∞ (fun ξ:ℝ=>z.1*ξ+z.2*φ ξ):=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)
  have hExp:ContDiff ℝ ∞ (fun ξ:ℝ=>Complex.exp (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)))):=
    Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hPhase)).neg)
  exact hConj.mul hExp

theorem generalDualAmplitude_compact (φ:ℝ→ℝ)(χ:ℝ→ℂ)(hχ:HasCompactSupport χ)(z:Plane):
    HasCompactSupport (generalDualAmplitude φ χ z):=by
  have H:HasCompactSupport (fun x=>conj (χ x)):=by
    apply HasCompactSupport.of_support_subset_isCompact hχ
    intro x hx
    by_contra! H
    apply H
    exact subset_tsupport χ (by intro hz;exact hx (by simp[hz]))
  exact H.mul_right

def generalDualPacket (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(z:Plane):LinePacket:=
  (generalDualAmplitude_compact φ χ hK z).toSchwartzMap (generalDualAmplitude_smooth hφ hχ z)

@[simp] theorem generalDualPacket_apply (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(z:Plane)(ξ:ℝ):
    generalDualPacket φ hφ χ hχ hK z ξ=generalDualAmplitude φ χ z ξ:=rfl

theorem generalDualPacket_conjugate (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(z:Plane)(ξ:ℝ):
    conj (generalDualPacket φ hφ χ hχ hK z ξ)=χ ξ*Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)):=by
  rw[generalDualPacket_apply]
  unfold generalDualAmplitude
  simp only[map_mul,Complex.conj_conj,←Complex.exp_conj,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_neg]

/-- True Plancherel physical pairing for arbitrary fixed smooth compact cutoff. -/
theorem generalPhaseEvolution_pair (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(z:Plane)(f:LineL2):
    actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) z=
      (∫y,conj (𝓕⁻ (generalDualPacket φ hφ χ hχ hK z) y)*f y)/(2*(Real.pi:ℂ)):=by
  let Q:=generalDualPacket φ hφ χ hχ hK z
  have hFreq:actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) z=
      inner ℂ (Q.toLp 2) (𝓕 f:LineL2)/(2*(Real.pi:ℂ)):=by
    unfold actualPhaseEvolution
    rw[MeasureTheory.L2.inner_def,←integral_div]
    apply integral_congr_ae
    filter_upwards [Q.coeFn_toLp (p:=2) (by norm_num) volume] with ξ hξ
    rw[hξ,RCLike.inner_apply']
    change _=conj (generalDualPacket φ hφ χ hχ hK z ξ)*(𝓕 f:LineL2) ξ/(2*(Real.pi:ℂ))
    rw[generalDualPacket_conjugate]
    unfold physicalPhaseDensity physicalFrequencyCutoff
    ring
  rw[hFreq]
  have HQ:𝓕 ((𝓕⁻ Q).toLp 2)=(Q.toLp 2:LineL2):=by
    rw[SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]
  have HH:=Lp.inner_fourier_eq ((𝓕⁻ Q).toLp 2) f
  rw[HQ] at HH
  rw[HH,MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(𝓕⁻ Q).coeFn_toLp (p:=2) (by norm_num) volume] with y hy
  rw[hy,RCLike.inner_apply']

theorem generalDualPacket_far_identity (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(z:Plane)(y:ℝ):
    ‖𝓕⁻ (generalDualPacket φ hφ χ hχ hK z) y‖=
      ‖∫ξ in (-2:ℝ)..2,χ ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*φ ξ) ξ‖:=by
  rw[lineFourierInv_integral]
  let F:=fun ξ=>χ ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*φ ξ) ξ
  have he:(fun ξ=>linePhase ξ y*generalDualPacket φ hφ χ hχ hK z ξ)=fun ξ=>conj (F ξ):=by
    funext ξ
    unfold F linePhase actualPhaseExp
    rw[generalDualPacket_apply,generalDualAmplitude]
    simp only[map_mul,←Complex.exp_conj,map_mul,Complex.conj_I,map_neg,Complex.conj_ofReal]
    rw[←mul_assoc,mul_comm (Complex.exp _),mul_assoc,←Complex.exp_add]
    congr 2
    push_cast;ring
  rw[he,integral_conj,Complex.norm_conj,intervalIntegral.integral_of_le (by norm_num: (-2:ℝ)≤2)]
  congr 1
  rw[←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    by_cases hξ:ξ∈Ioc (-2:ℝ) 2
    · rw[indicator_of_mem hξ]
    · have H:χ ξ=0:=by
        apply hBand
        intro h
        exact hξ ⟨by linarith[h.1],by linarith[h.2]⟩
      rw[indicator_of_notMem hξ]
      simp[F,H]

end
end R532.CFJLZSelection
