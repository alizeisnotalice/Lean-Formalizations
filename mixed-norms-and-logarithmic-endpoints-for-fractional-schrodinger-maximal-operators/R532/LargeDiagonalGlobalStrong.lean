module
public import R532.ActualDiagonalGlobalStrong
public import R532.LargeDiagonalPartitionHigh
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem largeDiagonal_global_strong_aux {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalGlobalOutput α (α/(2*largeDiagonalEffectiveP p)) T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  let s:=α/(2*largeDiagonalEffectiveP p)
  have hs:0<s:=div_pos hα (mul_pos (by norm_num) (largeDiagonalEffectiveP_pos hp))
  have hp0:0<p:=by linarith
  obtain ⟨H,hH,hHigh⟩:=largeDiagonal_partition_high_strong hα hα1 hp hpr hBroad
  obtain ⟨L,hL,hLow⟩:=diagonalLow_strong hα hα1 hs (show 1<p by linarith)
  refine ⟨2^p*(H+L),by positivity,?_⟩
  intro T hT hTb g
  have hHi:Measurable (diagonalHighOutput α s T g):=by
    apply measurable_of_tendsto_metrizable (f:=fun n=>diagonalFiniteOutput α (largeDiagonalEffectiveP p) T diagonalWider n
      (fun j=>diagonalProjectedPacket s j g))
    · intro n;exact diagonalFiniteOutput_measurable α (largeDiagonalEffectiveP p) T hT diagonalWider diagonalWider_smooth.continuous.measurable n _
    · exact tendsto_pi_nhds.mpr fun x=>diagonalPartition_high_limit α (largeDiagonalEffectiveP p) hα.le (largeDiagonalEffectiveP_pos hp) T g x
  have hLo:Measurable (diagonalLowOutput α s T g):=by
    have he:diagonalLowOutput α s T g=fun x=>diagonalGlobalOutput α s T g x-diagonalHighOutput α s T g x:=by
      funext x;rw[diagonalGlobal_split α s hα.le hs.le T g];ring
    rw[he];exact (diagonalGlobal_measurable α s hα.le T hT g).sub hHi
  let A:=fun x=>‖diagonalHighOutput α s T g x‖ₑ^p
  let B:=fun x=>‖diagonalLowOutput α s T g x‖ₑ^p
  have hPoint(x:ℝ):‖diagonalGlobalOutput α s T g x‖ₑ^p≤(2:ℝ≥0∞)^p*(A x+B x):=by
    rw[diagonalGlobal_split α s hα.le hs.le T g]
    let a:=‖diagonalHighOutput α s T g x‖ₑ
    let b:=‖diagonalLowOutput α s T g x‖ₑ
    refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans ?_
    change (a+b)^p≤(2:ℝ≥0∞)^p*(a^p+b^p)
    rcases le_total a b with hab|hba
    · have H':a+b≤2*b:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hp0.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le];gcongr;exact le_add_self)
    · have H':a+b≤2*a:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hp0.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le];gcongr;exact le_self_add)
  calc
    _≤∫⁻x,(2:ℝ≥0∞)^p*(A x+B x):=lintegral_mono hPoint
    _=(2:ℝ≥0∞)^p*((∫⁻x,A x)+(∫⁻x,B x)):=by
      have hA:Measurable A:=hHi.eNorm.pow_const p
      have hB:Measurable B:=hLo.eNorm.pow_const p
      have hAB:Measurable (fun x=>A x+B x):=hA.add hB
      rw[lintegral_const_mul _ hAB,lintegral_add_left hA]
    _≤(2:ℝ≥0∞)^p*(ENNReal.ofReal (H*(∫x,‖g x‖^p))+ENNReal.ofReal (L*(∫x,‖g x‖^p))):=
      mul_le_mul_right (add_le_add (hHigh T hT hTb g) (hLow T hTb g)) _
    _=_:=by
      rw[←ENNReal.ofReal_add (mul_nonneg hH (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hL (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)),
        ←add_mul,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      rw[←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
theorem largeDiagonal_global_strong {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalGlobalOutput α (α*(1/2-1/p)) T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  simpa only[largeDiagonalEffectiveP_scale hp α] using largeDiagonal_global_strong_aux hα hα1 hp hpr hBroad

end
end R532
