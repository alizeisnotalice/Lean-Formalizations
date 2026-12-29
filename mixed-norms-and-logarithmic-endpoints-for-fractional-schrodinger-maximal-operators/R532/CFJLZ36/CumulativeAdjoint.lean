module
public import R532.CFJLZ36.AnnulusSum
public import R532.CFJLZ36.LowpassNorm
public import R532.CFJLZ36AdjointFinal

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem actualSquare_receiver {α s σ:ℝ}(hα:0<α)(hα1:α<1)(hσ:0<σ)(hss:σ ≤ s)
    (hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):WeakAdjointSquare α s σ:=by
  obtain ⟨C,hC,H⟩:=actual_weakAdjointSquare hα hα1 hσ hss hWeak
  exact ⟨C,hC,fun T hT hTb g hg hI B hB hb I=>H hT hTb hg hI I⟩

def cumulativeSpectrum (α s:ℝ)(J:ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ):ℝ→ℂ:=
  truncatedAdjointSpectrum actualEndpointCutoff α s s (freqN J) T g

def cumulativeAdjoint (α s:ℝ)(J:ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ):ℝ→ℂ:=
  truncatedAdjoint actualEndpointCutoff α s s (freqN J) T g

theorem cumulativeSpectrum_factor (α s:ℝ)(J:ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):
    cumulativeSpectrum α s J T g η=(actualEndpointCutoff (2*Real.pi*η/freqN J):ℂ)*adjointFrequency α s T g η:=by
  unfold cumulativeSpectrum
  rw [truncatedAdjointSpectrum_factor]
  simp [adjointSpectralFactor]

theorem cumulativeAdjoint_inverse (α s:ℝ)(J:ℕ){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    cumulativeAdjoint α s J T g=𝓕⁻ (cumulativeSpectrum α s J T g):=
  truncatedAdjoint_inverse actualEndpointCutoff_smooth.continuous actualEndpointCutoff_zero α s s
    (zero_lt_one.trans_le (freqN_ge_one J)) hT hg hI

theorem inverse_add_integrable {u v:ℝ→ℂ}(hu:Integrable u)(hv:Integrable v):
    𝓕⁻ (u+v)=𝓕⁻ u+𝓕⁻ v:=by
  funext x
  rw [Pi.add_apply,Real.fourierInv_eq',Real.fourierInv_eq',Real.fourierInv_eq']
  simp only [Pi.add_apply,smul_add]
  have hI(W:ℝ→ℂ)(hW:Integrable W):
      Integrable (fun y:ℝ=>Complex.exp ((↑(2*Real.pi*inner ℝ y x))*Complex.I) • W y):=by
    have hm:Measurable (fun y:ℝ=>Complex.exp ((↑(2*Real.pi*inner ℝ y x))*Complex.I)):=by fun_prop
    refine hW.norm.mono' (hm.aestronglyMeasurable.smul hW.aestronglyMeasurable) (ae_of_all _ (fun y=>?_))
    rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact integral_add (hI u hu) (hI v hv)

theorem cumulativeSpectrum_step (α s:ℝ)(J:ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ):
    cumulativeSpectrum α s (J+1) T g=cumulativeSpectrum α s J T g+
      adjointAnnulusSpectrum α s s (freqN (J+1)) T g:=by
  funext η
  rw [Pi.add_apply,cumulativeSpectrum_factor,cumulativeSpectrum_factor]
  unfold adjointAnnulusSpectrum
  rw [truncatedAdjointSpectrum_factor]
  have hN:0<freqN J:=zero_lt_one.trans_le (freqN_ge_one J)
  have hN':freqN (J+1)=2*freqN J:=by unfold freqN;rw [pow_succ,mul_comm]
  have he:2*(2*Real.pi*η/freqN (J+1))=2*Real.pi*η/freqN J:=by rw [hN'];field_simp
  simp only [adjointSpectralFactor,sub_self,Real.rpow_zero,one_mul,mul_one,dyadicCutoff,he,Complex.ofReal_sub]
  ring

theorem cumulativeAdjoint_sum {α:ℝ}(hα:0<α)(s:ℝ)(J:ℕ){T:ℝ→ℝ}(hT:Measurable T)
    {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    cumulativeAdjoint α s J T g=lowpassAdj α s T g+
      ∑j∈Finset.range J,annulusAdj α s s (freqN (j+1)) T g:=by
  induction J with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    unfold cumulativeAdjoint lowpassAdj truncatedAdjoint freqN lowpassKernel
    simp only [pow_zero,sub_self,Real.rpow_zero,Complex.ofReal_one,one_mul]
  | succ J ih =>
    have hOld:Integrable (cumulativeSpectrum α s J T g):=
      (truncatedAdjointSpectrum_mem actualEndpointCutoff_smooth.continuous actualEndpointCutoff_zero hα s s
        (zero_lt_one.trans_le (freqN_ge_one J)) hT hg hI).1
    have hNew:Integrable (adjointAnnulusSpectrum α s s (freqN (J+1)) T g):=
      (truncatedAdjointSpectrum_mem dyadicCutoff_smooth.continuous (fun x hx=>dyadicCutoff_zero_large hx) hα s s
        (zero_lt_one.trans_le (freqN_ge_one (J+1))) hT hg hI).1
    rw [cumulativeAdjoint_inverse α s (J+1) hT hg hI,cumulativeSpectrum_step,inverse_add_integrable hOld hNew,
      ←cumulativeAdjoint_inverse α s J hT hg hI,←annulusAdj_inverse α s s (zero_lt_one.trans_le (freqN_ge_one (J+1))) hT hg hI,
      ih,Finset.sum_range_succ,add_assoc]

theorem cumulativeAdjoint_bound {α s σ q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0<σ)(hσ':σ<α/2)
    (hq:2<q)(hInterp:s-σ=(1-2/q)*(α/2-σ))(hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀J:ℕ,∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→
      eLpNorm (cumulativeAdjoint α s J T g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal q) volume:=by
  have hss:σ ≤ s:=by
    have hq':0≤1-2/q:=sub_nonneg.mpr ((div_le_one (by linarith:0<q)).2 hq.le)
    have h:=mul_nonneg hq' (sub_nonneg.mpr hσ'.le)
    linarith
  obtain ⟨A,hA,hL⟩:=lowpassAdj_bound hα hα1 hs (show 1≤q by linarith)
  obtain ⟨D,hD,hD'⟩:=annular_adjoint_sum_bound hα hα1 hs hσ.le hσ' hq hInterp
    (actualSquare_receiver hα hα1 hσ hss hWeak)
  refine ⟨A+D,add_pos hA hD,?_⟩
  intro J T hT hTb g hg hI B hB hb
  let I:Finset ℕ:=(Finset.range J).image (fun j=>j+1)
  have hSum:(fun x=>∑j∈Finset.range J,‖annulusAdj α s s (freqN (j+1)) T g x‖)=highSum α s I T g:=by
    funext x;unfold highSum I
    rw [Finset.sum_image];intro i hi j hj e;change i+1=j+1 at e;omega
  have hm:Measurable (cumulativeAdjoint α s J T g):=by
    rw [cumulativeAdjoint_sum hα s J hT hg hI]
    have hh:Measurable (fun x=>∑j∈Finset.range J,annulusAdj α s s (freqN (j+1)) T g x):=Finset.measurable_sum _ (fun j _=>annulusAdj_measurable hα s s (freqN_ge_one (j+1)) hT hg)
    exact (lowpassAdj_measurable hα s hT hg).add (by convert hh using 1;funext x;rw [Finset.sum_apply])
  have hp:1≤ENNReal.ofReal q:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith)
  have hPt(x:ℝ):‖cumulativeAdjoint α s J T g x‖≤‖lowpassAdj α s T g x‖+highSum α s I T g x:=by
    rw [congrFun (cumulativeAdjoint_sum hα s J hT hg hI) x,Pi.add_apply,Finset.sum_apply]
    have H:‖∑j∈Finset.range J,annulusAdj α s s (freqN (j+1)) T g x‖≤highSum α s I T g x:=
      (norm_sum_le _ _).trans_eq (congrFun hSum x)
    exact (norm_add_le _ _).trans (add_le_add_right H _)
  have hNorm:eLpNorm (cumulativeAdjoint α s J T g) (ENNReal.ofReal q) volume≤
      eLpNorm ((fun x=>‖lowpassAdj α s T g x‖)+highSum α s I T g) (ENNReal.ofReal q) volume:=
    eLpNorm_mono_real hm.aestronglyMeasurable hPt
  refine (hNorm.trans (eLpNorm_add_le hp)).trans ?_
  have hNL:eLpNorm (fun x=>‖lowpassAdj α s T g x‖) (ENNReal.ofReal q) volume≤eLpNorm (lowpassAdj α s T g) (ENNReal.ofReal q) volume:=
    eLpNorm_mono (lowpassAdj_measurable hα s hT hg).norm.aestronglyMeasurable (fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)])
  exact (add_le_add (hNL.trans (hL T hT hTb g hg)) (hD' I T hT hTb g hg hI B hB hb)).trans_eq
    (by rw [←add_mul,←ENNReal.ofReal_add hA.le hD.le])

end
end R532.CFJLZ36
