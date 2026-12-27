module

public import R466.ActualProductPoissonReceiver
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! ## R466.ActualPackingTransfer -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000
universe u v

/-- Layer-cake transfer for the already genuine finite-union packing.
No convexity of weak norms, and no disjoint receiver selection assumption. -/
theorem packing_layercake_transfer {ι:Type u} {X:Type v} [MeasurableSpace X]
    (μ:Measure X) (a:ι→ℝ≥0∞) (R:ι→Set X) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,∑ i∈J,a i≤P*μ (⋃ i∈J,R i))
    (b:ι→ℝ) (hb:∀ i,0≤b i) (G:X→ℝ≥0∞) (hG:Measurable G)
    (hGfinite:∀ x,G x≠∞)
    (hDom:∀ i x,x∈R i→ENNReal.ofReal (b i)≤G x):
    (∑' i,a i*ENNReal.ofReal (b i))≤P*(∫⁻ x,G x ∂μ):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  let g:X→ℝ:=fun x=>(G x).toReal
  have hg:Measurable g:=hG.ennreal_toReal
  have hgn:∀ x,0≤g x:=fun _=>ENNReal.toReal_nonneg
  let F:ι→ℝ→ℝ≥0∞:=fun i=>(Iio (b i)).indicator (fun _=>a i)
  have hF:∀ i,Measurable (F i):=fun i=>measurable_const.indicator measurableSet_Iio
  have Hlayer:∀ t:ℝ,∑ i∈J,F i t≤P*μ {x|t<g x}:=by
    intro t
    let J':=J.filter (fun i=>t<b i)
    have hEq:(∑ i∈J,F i t)=∑ i∈J',a i:=by
      unfold J'
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hEq]
    apply (hPack J').trans
    apply mul_le_mul_right
    apply measure_mono
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hir⟩:=hx
    have H1:t<b i:=(Finset.mem_filter.mp hi).2
    exact H1.trans_le (by rw [←ENNReal.toReal_ofReal (hb i)];exact ENNReal.toReal_mono (hGfinite x) (hDom i x hir))
  have Hinner:∀ i,(∫⁻ t in Ioi (0:ℝ),F i t)=a i*ENNReal.ofReal (b i):=by
    intro i
    unfold F
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio (b i)∩Ioi (0:ℝ)=Ioo 0 (b i) by ext t;simp [and_comm],
      lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  have hTail:Measurable (fun t:ℝ=>μ {x|t<g x}):=
    (show Antitone (fun t:ℝ=>μ {x|t<g x}) from fun s t h=>measure_mono (fun x hx=>lt_of_le_of_lt h hx)).measurable
  calc
    _=∑ i∈J,∫⁻ t in Ioi (0:ℝ),F i t:=by simp only [Hinner]
    _=∫⁻ t in Ioi (0:ℝ),∑ i∈J,F i t:=(lintegral_finsetSum _ (fun i _=>hF i)).symm
    _≤∫⁻ t in Ioi (0:ℝ),P*μ {x|t<g x}:=lintegral_mono Hlayer
    _=P*(∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}):=lintegral_const_mul P hTail
    _=P*(∫⁻ x,G x ∂μ):=by
      have H:=lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hgn) hg.aemeasurable (p:=1) (by norm_num)
      simp only [Real.rpow_one,ENNReal.ofReal_one,one_mul,sub_self,Real.rpow_zero,mul_one] at H
      rw [←H]
      congr 1
      apply lintegral_congr
      intro x
      exact ENNReal.ofReal_toReal (hGfinite x)

/-- Finite packing masses given in real coordinates, converted exactly to
the nonnegative measure-theoretic formulation. -/
theorem packing_real_to_ennreal {ι:Type u} {X:Type v} [MeasurableSpace X] (μ:Measure X)
    (a:ι→ℝ) (ha:∀ i,0≤a i) (R:ι→Set X) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,a i)≤P*μ (⋃ i∈J,R i)):
    ∀ J:Finset ι,∑ i∈J,ENNReal.ofReal (a i)≤P*μ (⋃ i∈J,R i):=by
  intro J
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>ha i)]
  exact hPack J
end
end R466

end

/-! ## R466.ActualHardyEmbedding -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- The original radial integral norm/quasi-norm to its s-th power. -/
def hardyPowerIntegral (d:ℕ) (s:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ⨆ R:HardyRadius,∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^s) ∂torusMeasure d

theorem height_scaled_lower (r R:ℝ) (hr:0≤r) (hr1:r<1) (hR:0<R) (hR1:R≤1)
    (hRt:(1+r)/2≤R): (1-r)/2≤1-r/R:=by
  have h1:0≤R-r:=by linarith
  have H:((1-r)/2)*R≤(1-r)/2:=by
    have H:=mul_le_mul_of_nonneg_left hR1 (show 0≤(1-r)/2 by linarith)
    simpa using H
  have H':((1-r)/2)*R≤(1-r/R)*R:=by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
    linarith
  exact le_of_mul_le_mul_right H' hR

theorem product_poisson_real_to_ennreal {d:ℕ} (R:ℝ) (hR:0<R)
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R) (F:(Fin d→Torus1)→ℝ)
    (hF:Continuous F) (hF0:∀ ξ,0≤F ξ):
    ENNReal.ofReal (∫ ξ,(∏ j,poissonKernel R (w j) (ξ j))*F ξ ∂torusMeasure d)=
      ∫⁻ ξ,(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*ENNReal.ofReal (F ξ) ∂torusMeasure d:=by
  have hC:Continuous (fun ξ:Fin d→Torus1=>(∏ j,poissonKernel R (w j) (ξ j))*F ξ):=
    (continuous_finsetProd _ (fun j _=>(poissonKernel_continuous R hR _ (hw j)).comp (continuous_apply j))).mul hF
  rw [ofReal_integral_eq_lintegral_ofReal (continuous_torusProduct_integrable _ hC)
    (ae_of_all _ (fun ξ=>mul_nonneg (Finset.prod_nonneg (fun j _=>poissonKernel_nonneg _ hR _ (hw j) _)) (hF0 ξ)))]
  apply lintegral_congr
  intro ξ
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _=>poissonKernel_nonneg _ hR _ (hw j) _)),
    ennreal_ofReal_prod_nonneg _ (fun j=>poissonKernel_nonneg _ hR _ (hw j) _)]

theorem continuous_radial_ennreal_bound {d:ℕ} (F:(Fin d→Torus1)→ℝ) (hF:Continuous F):
    ∃ K:ℝ≥0∞,K≠∞ ∧ ∀ ξ,ENNReal.ofReal (F ξ)≤K:=by
  obtain ⟨k,hk⟩:=isCompact_univ.bddAbove_image hF.continuousOn
  refine ⟨ENNReal.ofReal k,ENNReal.ofReal_ne_top,?_⟩
  intro ξ
  exact ENNReal.ofReal_le_ofReal (hk ⟨ξ,mem_univ ξ,rfl⟩)

/-- Generic actual Poisson receiver-to-Hardy integral theorem. The only
function-specific premise is its proved positive-exponent Poisson majorant.
Works with every p>1 strong maximal power. -/
theorem hardy_embedding_from_poisson_majorant {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (a r:ℝ) (ha:0<a) (hr:1<r) (f:(Fin d→ℂ)→ℂ)
    (hRad:∀ R:HardyRadius,Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)))
    (hMajor:∀ (R:HardyRadius) (w:Fin d→ℂ), (∀ j,‖w j‖<R.val)→
      ‖f w‖^a≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^a ∂torusMeasure d):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^(a*r)))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^r*
      (ENNReal.ofReal (2^r)*(ENNReal.ofReal r*4)/ENNReal.ofReal (r-1))^d*hardyPowerIntegral d (a*r) f:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  have hR:∀ i∈J,∀ j,‖z i j‖<R.val:=fun i hi j=>lt_of_le_of_lt (hzt ⟨i,hi⟩ j) (by change t<(1+t)/2;linarith)
  let F:(Fin d→Torus1)→ℝ:=fun ξ=>‖f (radialPoint R.val ξ)‖^a
  have hF:Continuous F:=(hRad R).norm.rpow_const (fun _=>Or.inr ha.le)
  have hF0:∀ ξ,0≤F ξ:=fun _=>Real.rpow_nonneg (norm_nonneg _) _
  let Fplus: (Fin d→Torus1)→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (F ξ)
  have hFplus:Measurable Fplus:=hF.measurable.ennreal_ofReal
  obtain ⟨B,hB,hFB⟩:=continuous_radial_ennreal_bound F hF
  let G₀:=circleStrongMax Fplus
  have hG₀:Measurable G₀:=circleStrongMax_measurable _ hFplus
  have hG₀B:∀ ξ,G₀ ξ≤B:=productBallMax_bound volume denseBallCenter denseBallRadius
    (fun i=>circle_ball_pos _ _ (denseBallRadius_pos i)) (fun i=>circle_ball_finite _ _ (denseBallRadius_pos i)) d Fplus B hFB
  let M:ℝ:=2*(2:ℝ)^N
  let A:ℝ≥0∞:=ENNReal.ofReal (2048*M)
  have hM:1≤M:=by unfold M;have H:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num);linarith
  let G:(Fin d→Torus1)→ℝ≥0∞:=fun ξ=>(A^d)^r*(G₀ ξ)^r
  have hG:Measurable G:=measurable_const.mul (hG₀.pow_const r)
  have hGfinite:∀ ξ,G ξ≠∞:=fun ξ=>ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ne_top_of_le_ne_top hB (hG₀B ξ))))
  let b:ι→ℝ:=fun i=>if i∈J then ‖f (z i)‖^(a*r) else 0
  have hb:∀ i,0≤b i:=by intro i;by_cases hi:i∈J <;> simp [b,hi,Real.rpow_nonneg]
  have hDom:∀ i ξ,ξ∈receiverRectangle N (z i) (θ i)→ENNReal.ofReal (b i)≤G ξ:=by
    intro i ξ hξ
    by_cases hi:i∈J
    · have Hy:∀ j,dist (ξ j) (θ i j)≤M*(1-‖z i j‖/R.val):=by
        intro j
        have H:dist (ξ j) (θ i j)≤(2:ℝ)^N*(1-‖z i j‖):=hξ j (mem_univ j)
        have Hh:=height_scaled_lower ‖z i j‖ R.val (norm_nonneg _) (hz i j) R.2.1 R.2.2.le
          (by change (1+‖z i j‖)/2≤(1+t)/2;linarith [hzt ⟨i,hi⟩ j])
        unfold M
        nlinarith [mul_le_mul_of_nonneg_left Hh (show 0≤2*(2:ℝ)^N by positivity)]
      have Hbase:ENNReal.ofReal (‖f (z i)‖^a)≤A^d*G₀ ξ:=by
        calc
          _≤ENNReal.ofReal (∫ ζ:Fin d→Torus1,(∏ j,poissonKernel R.val (z i j) (ζ j))*F ζ ∂torusMeasure d):=ENNReal.ofReal_le_ofReal (hMajor R (z i) (hR i hi))
          _=∫⁻ ζ:Fin d→Torus1,(∏ j,ENNReal.ofReal (poissonKernel R.val (z i j) (ζ j)))*Fplus ζ ∂torusMeasure d :=
            product_poisson_real_to_ennreal R.val R.2.1 (z i) (hR i hi) F hF hF0
          _≤_:=product_poisson_receiver d Fplus hFplus R.val R.2.1 (z i) (hR i hi) (θ i) ξ (hθ i) M hM Hy
      unfold b G
      rw [if_pos hi,Real.rpow_mul (norm_nonneg _),←ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith : 0≤r),
        ←ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0≤r)]
      exact ENNReal.rpow_le_rpow Hbase (by linarith)
    · simp [b,hi]
  have Htrans:=packing_layercake_transfer (torusMeasure d) (fun i=>ENNReal.ofReal (hardyWeight (z i)))
    (fun i=>receiverRectangle N (z i) (θ i)) P
    (packing_real_to_ennreal _ _ (fun i=>(hardyWeight_pos _ (hz i)).le) _ _ hPack) b hb G hG hGfinite hDom
  have Hsum:(∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (b i))=
      ∑ i∈J,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^(a*r)):=by
    rw [tsum_eq_sum (s:=J) (fun i hi=>by simp [b,hi])]
    exact Finset.sum_congr rfl (fun i hi=>by simp [b,hi])
  rw [Hsum] at Htrans
  have Hnorm:∫⁻ ξ,G ξ ∂torusMeasure d≤(A^d)^r*
      (ENNReal.ofReal (2^r)*(ENNReal.ofReal r*4)/ENNReal.ofReal (r-1))^d*hardyPowerIntegral d (a*r) f:=by
    unfold G
    rw [lintegral_const_mul _ (hG₀.pow_const r),mul_assoc]
    apply mul_le_mul_right
    calc
      _≤_:=circleStrongMax_strong_bounded Fplus hFplus B hB hFB hr
      _≤_:=by
        apply mul_le_mul_right
        unfold hardyPowerIntegral
        apply (le_iSup (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^(a*r)) ∂torusMeasure d) R).trans_eq' _
        apply lintegral_congr
        intro ξ
        unfold Fplus F
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith : 0≤r),
          ←Real.rpow_mul (norm_nonneg _)]
  exact Htrans.trans ((mul_le_mul_right Hnorm P).trans_eq (by unfold A M;ac_rfl))

/-- Version 3's all-positive-exponent analytic embedding, from genuine receiver
packing. In particular the quasi-Banach range 0<s<1 is covered. -/
theorem hardy_analytic_embedding_from_packing {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (s:ℝ) (hs:0<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d*hardyPowerIntegral d s f:=by
  have H:=hardy_embedding_from_poisson_majorant z hz θ hθ N P hPack (s/2) 2 (by linarith) (by norm_num)
    f (fun R=>radialFunction_continuous f hf R.val R.2.1.le R.2.2)
    (fun R w hw=>actual_product_poisson_power f hf R w hw (s/2) (by linarith))
  rw [show s/2*2=s by ring] at H
  norm_num [ENNReal.rpow_natCast (n:=2)] at H ⊢
  exact H
end
end R466

end

/-! ## R466.ActualUniversalInterpolation -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
universe u

theorem radial_norm_power_eq {d:ℕ} (f:(Fin d→ℂ)→ℂ) (p:ℝ) (hp:0<p) (R:HardyRadius):
    (∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^p) ∂torusMeasure d)=
      (paperELpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d))^p:=by
  rw [paperELpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro ξ
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem hardyPowerIntegral_le_norm_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) {p:ℝ} (hp:0<p):
    hardyPowerIntegral d p f≤(hardyENorm d p f)^p:=by
  apply iSup_le
  intro R
  rw [radial_norm_power_eq f p hp R]
  exact ENNReal.rpow_le_rpow (radial_eLpNorm_le p f R) hp.le

theorem traceCoordinate_power {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:HardySpace d p):
    ‖traceCoordinate z f‖^p=hardyWeight z*‖f.val z‖^p:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  have ha:0<hardyWeight z:=hardyWeight_pos _ hz
  unfold traceCoordinate
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (norm_nonneg _),←Real.rpow_mul ha.le,one_div_mul_cancel hp.ne',Real.rpow_one]

/-- Actual bounded trace into l^p, including construction of the trace as
an l^p member rather than assuming this in the domain. -/
theorem hardy_embedding_bounded_trace {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ≥0∞) (hC:C≠∞)
    (hEmbed:∀ f:HardySpace d p,
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p))≤C*hardyPowerIntegral d p f.val):
    ∀ f:HardySpace d p,∃ b:TraceLp ι p,(∀ i,b i=traceCoordinate (z i) f)∧‖b‖≤C.toReal^(1/p)*‖f‖:=by
  intro f
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  let E:ℝ≥0∞:=C*(hardyENorm d p f.val)^p
  have hE:E≠∞:=ENNReal.mul_ne_top hC (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1))
  have H:∀ J:Finset ι,∑ i∈J,‖traceCoordinate (z i) f‖^p≤E.toReal:=by
    intro J
    have H':ENNReal.ofReal (∑ i∈J,‖traceCoordinate (z i) f‖^p)≤E:=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _=∑ i∈J,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p):=by
          apply Finset.sum_congr rfl
          intro i _
          rw [traceCoordinate_power (z i) (hz i),ENNReal.ofReal_mul (hardyWeight_pos _ (hz i)).le]
        _≤_:=ENNReal.sum_le_tsum _
        _≤_:=hEmbed f
        _≤_:=mul_le_mul_right (hardyPowerIntegral_le_norm_power f.val hp) _
    have Hreal:=ENNReal.toReal_mono hE H'
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _))] at Hreal
  have hmem:Memℓp (fun i=>traceCoordinate (z i) f) (ENNReal.ofReal p):=
    memℓp_gen' (fun J=>by rw [ENNReal.toReal_ofReal hp.le];exact H J)
  let b:TraceLp ι p:=⟨fun i=>traceCoordinate (z i) f,hmem⟩
  refine ⟨b,fun i=>rfl,?_⟩
  have hp':0<(ENNReal.ofReal p).toReal:=by rw [ENNReal.toReal_ofReal hp.le];exact hp
  rw [lp.norm_eq_tsum_rpow hp',ENNReal.toReal_ofReal hp.le]
  calc
    _≤E.toReal^(1/p):=Real.rpow_le_rpow (tsum_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))
      ((by
        have Hsum:=hmem.summable hp'
        rw [ENNReal.toReal_ofReal hp.le] at Hsum
        exact Hsum.tsum_le_of_sum_le H)) (by positivity)
    _=_:=by
      unfold E
      rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←hardyNorm_def,
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ←Real.rpow_mul (norm_nonneg _),mul_one_div_cancel hp.ne',Real.rpow_one]

def UniversallyInterpolating {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  SimplyInterpolating (p:=p) z ∧
  ∃ C:ℝ,0≤C∧∀ f:HardySpace d p,∃ b:TraceLp ι p,(∀ i,b i=traceCoordinate (z i) f)∧‖b‖≤C*‖f‖

/-- Actual all-positive-s analytic embedding and universal interpolation,
both from the original simple interpolation assumption p>2. -/
theorem hardySI_analytic_and_universal {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*hardyPowerIntegral d s f) ∧ UniversallyInterpolating (p:=p) z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let C:ℝ≥0∞:=ENNReal.ofReal P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (ENNReal.pow_ne_top (by norm_num))
  have H:∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*hardyPowerIntegral d s f:=fun s hs f hf=>hardy_analytic_embedding_from_packing z hz θ hθ N (ENNReal.ofReal P) hPack s hs f hf
  refine ⟨⟨C,hC,H⟩,hSI,C.toReal^(1/p),Real.rpow_nonneg ENNReal.toReal_nonneg _,?_⟩
  exact hardy_embedding_bounded_trace z hz C hC (fun f=>H p (by linarith) f.val f.property.1)
end
end R466

end

/-! ## R466.ActualHarmonicDisk -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Real harmonicity in its usual local mean-value formulation, on actual
Euclidean circles strictly contained in the disk. No Poisson identity is
included as a premise. -/
def DiskMeanValue (R:ℝ) (u:ℂ→ℝ):Prop:=
  ∀ z:ℂ,∀ r:ℝ,0<r→‖z‖+r<R→u z=∫ ξ:Torus1,u (z+(↑r:ℂ)*circlePoint ξ)

theorem radial_translated_norm_le (z:ℂ) (r:ℝ) (hr:0≤r) (ξ:Torus1):
    ‖z+(↑r:ℂ)*circlePoint ξ‖≤‖z‖+r:=by
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem mean_realpart_entire (P:ℂ→ℂ) (hP:Differentiable ℂ P) (z:ℂ) (r:ℝ) (hr:0<r):
    (∫ ξ:Torus1,(P (z+(↑r:ℂ)*circlePoint ξ)).re)=(P z).re:=by
  let g:ℂ→ℂ:=fun w=>P (z+w)
  have hg:Differentiable ℂ g:=hP.comp ((differentiable_const z).add differentiable_id)
  have H:=actual_cauchy_szego g r hr 0 (by simpa using hr) hg.differentiableOn
  simp only [zero_div,zero_mul,sub_zero,inv_one,one_mul,g,add_zero] at H
  have HI:=Complex.reCLM.integral_comp_comm
    (continuous_torus_integrable (fun ξ:Torus1=>P (z+(↑r:ℂ)*circlePoint ξ))
      (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous))))
  change (∫ ξ:Torus1,(P (z+(↑r:ℂ)*circlePoint ξ)).re)=
    (∫ ξ:Torus1,P (z+(↑r:ℂ)*circlePoint ξ)).re at HI
  rw [H] at HI
  exact HI

theorem mean_square_norm (z:ℂ) (r:ℝ) (hr:0<r):
    (∫ ξ:Torus1,‖z+(↑r:ℂ)*circlePoint ξ‖^2)=‖z‖^2+r^2:=by
  let P:ℂ→ℂ:=fun w=>(starRingEnd ℂ) z*w
  have hP:Differentiable ℂ P:=(differentiable_const ((starRingEnd ℂ) z)).mul differentiable_id
  have H:=mean_realpart_entire P hP z r hr
  have he:∀ ξ:Torus1,‖z+(↑r:ℂ)*circlePoint ξ‖^2=2*(P (z+(↑r:ℂ)*circlePoint ξ)).re-‖z‖^2+r^2:=by
    intro ξ
    let v:ℂ:=(↑r:ℂ)*circlePoint ξ
    have hv:‖v‖=r:=by unfold v;rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change ‖z+v‖^2=2*(P (z+v)).re-‖z‖^2+r^2
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hv]
    unfold P
    rw [mul_add,Complex.add_re,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]
    have He:(z*(starRingEnd ℂ) v).re=((starRingEnd ℂ) z*v).re:=by
      rw [←Complex.conj_re (z*(starRingEnd ℂ) v),map_mul,Complex.conj_conj]
    rw [He]
    ring
  simp only [he]
  have hC:Continuous (fun ξ:Torus1=>(P (z+(↑r:ℂ)*circlePoint ξ)).re):=
    Complex.continuous_re.comp (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous)))
  have hI:=continuous_torus_integrable _ hC
  have hI1:Integrable (fun ξ:Torus1=>2*(P (z+(↑r:ℂ)*circlePoint ξ)).re) volume:=hI.const_mul 2
  have hI2:Integrable (fun ξ:Torus1=>2*(P (z+(↑r:ℂ)*circlePoint ξ)).re-‖z‖^2) volume:=hI1.sub (integrable_const _)
  rw [integral_add hI2 (integrable_const (r^2)),integral_sub hI1 (integrable_const (‖z‖^2)),integral_const_mul,H]
  simp [P,Complex.conj_mul',Measure.real,AddCircle.measure_univ,←Complex.ofReal_pow]
  ring

theorem DiskMeanValue.sub_entire_realpart {u:ℂ→ℝ} {R:ℝ} (hu:DiskMeanValue R u)
    (hc:ContinuousOn u (closedBall 0 R)) (P:ℂ→ℂ) (hP:Differentiable ℂ P):
    DiskMeanValue R (fun z=>u z-(P z).re):=by
  intro z r hr hzr
  dsimp only
  rw [hu z r hr hzr,←mean_realpart_entire P hP z r hr]
  exact (integral_sub
    (continuous_torus_integrable _ (hc.comp_continuous (continuous_const.add (continuous_const.mul circlePoint_continuous))
      (fun ξ=>by rw [mem_closedBall,dist_zero_right];exact (radial_translated_norm_le z r hr.le ξ).trans hzr.le)))
    (continuous_torus_integrable _ (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous)))))).symm

theorem DiskMeanValue.neg {u:ℂ→ℝ} {R:ℝ} (hu:DiskMeanValue R u):DiskMeanValue R (fun z=>-u z):=by
  intro z r hr hzr
  dsimp only
  rw [hu z r hr hzr,integral_neg]

/-- Actual harmonic maximum principle derived directly from the local mean
identity, by adding epsilon times the true squared Euclidean norm. -/
theorem diskMeanValue_maximum (R:ℝ) (hR:0<R) (u:ℂ→ℝ)
    (hc:ContinuousOn u (closedBall 0 R)) (hu:DiskMeanValue R u) (C:ℝ)
    (hB:∀ z∈sphere (0:ℂ) R,u z≤C) (w:ℂ) (hw:‖w‖≤R):u w≤C:=by
  have Hε:∀ ε:ℝ,0<ε→u w≤C+ε*R^2:=by
    intro ε hε
    let v:ℂ→ℝ:=fun z=>u z+ε*‖z‖^2
    have hv:ContinuousOn v (closedBall 0 R):=hc.add (continuousOn_const.mul (continuous_norm.pow _).continuousOn)
    obtain ⟨x,hx,hMax⟩:=(isCompact_closedBall (0:ℂ) R).exists_isMaxOn
      ⟨0,by simpa [mem_closedBall] using hR.le⟩ hv
    have hxR:‖x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hx
    have hxEq:‖x‖=R:=by
      by_contra hne
      have hxLt:‖x‖<R:=lt_of_le_of_ne hxR hne
      let r:ℝ:=(R-‖x‖)/2
      have hr:0<r:=by unfold r;linarith
      have hxr:‖x‖+r<R:=by unfold r;linarith
      have hxc:∀ ξ:Torus1,x+(↑r:ℂ)*circlePoint ξ∈closedBall (0:ℂ) R:=fun ξ=>by
        rw [mem_closedBall,dist_zero_right]
        exact (radial_translated_norm_le x r hr.le ξ).trans hxr.le
      have hcont:Continuous (fun ξ:Torus1=>u (x+(↑r:ℂ)*circlePoint ξ)):=
        hc.comp_continuous (continuous_const.add (continuous_const.mul circlePoint_continuous)) hxc
      have hcontSq:Continuous (fun ξ:Torus1=>‖x+(↑r:ℂ)*circlePoint ξ‖^2):=
        ((continuous_const.add (continuous_const.mul circlePoint_continuous)).norm).pow _
      have hInt:∫ ξ:Torus1,v (x+(↑r:ℂ)*circlePoint ξ)≤v x:=by
        have H:=integral_mono (continuous_torus_integrable _ (hcont.add (continuous_const.mul hcontSq)))
          (integrable_const (v x)) (fun ξ=>hMax (hxc ξ))
        simpa [Measure.real,AddCircle.measure_univ] using H
      have H:∫ ξ:Torus1,v (x+(↑r:ℂ)*circlePoint ξ)=v x+ε*r^2:=by
        unfold v
        rw [integral_add (f:=fun ξ=>u (x+(↑r:ℂ)*circlePoint ξ))
          (g:=fun ξ=>ε*‖x+(↑r:ℂ)*circlePoint ξ‖^2)
          (continuous_torus_integrable _ hcont) (continuous_torus_integrable _ (continuous_const.mul hcontSq)),
          integral_const_mul,mean_square_norm x r hr,←hu x r hr hxr]
        ring
      rw [H] at hInt
      nlinarith [mul_pos hε (sq_pos_of_pos hr)]
    have hCx:u x≤C:=hB x (by simpa [mem_sphere,dist_zero_right] using hxEq)
    have H:v w≤v x:=hMax (by simpa [mem_closedBall,dist_zero_right] using hw)
    unfold v at H
    rw [hxEq] at H
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖w‖)]
  have Hlim:Tendsto (fun n:ℕ=>C+(1/((n:ℝ)+1))*R^2) atTop (nhds C):=by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (R^2)).const_add C
  exact ge_of_tendsto Hlim (Eventually.of_forall (fun n=>Hε _ (one_div_pos.mpr (by positivity))))

/-- Poisson representation from actual mean-value harmonicity, by the
proved maximum principle and Fourier real-part approximation. -/
theorem actual_poisson_real_harmonic (R:ℝ) (hR:0<R) (u:ℂ→ℝ)
    (hc:ContinuousOn u (closedBall 0 R)) (hu:DiskMeanValue R u) (w:ℂ) (hw:‖w‖<R):
    u w=∫ ξ:Torus1,poissonKernel R w ξ*u ((↑R:ℂ)*circlePoint ξ):=by
  let U:=fun ξ:Torus1=>u ((↑R:ℂ)*circlePoint ξ)
  have hU:Continuous U:=hc.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*U ξ
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable _ hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have Hε:∀ ε:ℝ,0<ε→|u w-A|≤2*ε:=by
    intro ε hε
    obtain ⟨P,hP,hPe⟩:=circle_realpart_approx R hR U hU ε hε
    let v:ℂ→ℝ:=fun z=>u z-(P z).re
    have hv:DiskMeanValue R v:=hu.sub_entire_realpart hc P hP
    have hvc:ContinuousOn v (closedBall 0 R):=hc.sub (Complex.continuous_re.comp hP.continuous).continuousOn
    have hBoundary:∀ y∈sphere (0:ℂ) R,|v y|≤ε:=by
      intro y hy
      obtain ⟨ξ,hξ⟩:=circle_angle_exists y
      have hy':‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      rw [hy'] at hξ
      unfold v
      rw [hξ,abs_sub_comm]
      exact (hPe ξ).le
    have Hpos:v w≤ε:=diskMeanValue_maximum R hR v hvc hv ε
      (fun z hz=>(le_abs_self _).trans (hBoundary z hz)) w hw.le
    have Hneg:-v w≤ε:=diskMeanValue_maximum R hR (fun z=>-v z) hvc.neg hv.neg ε
      (fun z hz=>(neg_le_abs _).trans (hBoundary z hz)) w hw.le
    have Hv:|v w|≤ε:=abs_le.mpr ⟨by linarith,Hpos⟩
    let V:=fun ξ:Torus1=>v ((↑R:ℂ)*circlePoint ξ)
    have hV:Continuous V:=hU.sub (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous)))
    have hVB:∀ ξ,|V ξ|≤ε:=fun ξ=>hBoundary _ (by
      rw [mem_sphere,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
    have Hint:|(∫ ξ:Torus1,K ξ*V ξ)|≤ε:=by
      calc
        _≤∫ ξ:Torus1,‖K ξ*V ξ‖:=norm_integral_le_integral_norm _
        _≤∫ ξ:Torus1,K ξ*ε:=by
          apply integral_mono (continuous_torus_integrable _ (hK.mul hV).norm) (hKI.mul_const ε)
          intro ξ
          change ‖K ξ*V ξ‖≤K ξ*ε
          rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hK0 ξ)]
          exact mul_le_mul_of_nonneg_left (hVB ξ) (hK0 ξ)
        _=ε:=by rw [integral_mul_const,hKm,one_mul]
    have He: ∫ ξ:Torus1,K ξ*V ξ=A-(P w).re:=by
      change (∫ ξ:Torus1,K ξ*(U ξ-(P ((↑R:ℂ)*circlePoint ξ)).re))=_
      simp only [mul_sub]
      have hIntP:Integrable (fun ξ:Torus1=>K ξ*(P ((↑R:ℂ)*circlePoint ξ)).re) volume:=
        continuous_torus_integrable _ (hK.mul (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous))))
      rw [integral_sub (f:=fun ξ=>K ξ*U ξ)
        (g:=fun ξ=>K ξ*(P ((↑R:ℂ)*circlePoint ξ)).re)
        (continuous_torus_integrable _ (hK.mul hU)) hIntP]
      unfold K
      rw [actual_poisson_realpart P R hR w hw hP.differentiableOn]
    rw [He] at Hint
    calc
      _=|v w-(A-(P w).re)|:=by unfold v;congr 1;ring
      _≤|v w|+|A-(P w).re|:=by simpa [Real.norm_eq_abs] using norm_sub_le (v w) (A-(P w).re)
      _≤_:=by linarith
  have Hlim:Tendsto (fun n:ℕ=>2*(1/((n:ℝ)+1))) atTop (nhds 0):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  have Habs:|u w-A|≤0:=ge_of_tendsto Hlim (Eventually.of_forall (fun n=>Hε _ (one_div_pos.mpr (by positivity))))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm Habs (abs_nonneg _)))
end
end R466

end

/-! ## R466.ActualHarmonicPolydisc -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem DiskMeanValue.mono {R S:ℝ} {u:ℂ→ℝ} (h:DiskMeanValue R u) (hS:S≤R):
    DiskMeanValue S u:=fun z r hr hz=>h z r hr (hz.trans_le hS)

theorem actual_poisson_complex_harmonic (R:ℝ) (hR:0<R) (f:ℂ→ℂ) (hf:ContinuousOn f (closedBall 0 R))
    (hu:DiskMeanValue R (fun z=>(f z).re)) (hv:DiskMeanValue R (fun z=>(f z).im))
    (w:ℂ) (hw:‖w‖<R):
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  have hF:Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=hf.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hG:=continuous_torus_integrable (fun ξ:Torus1=>(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))
    ((Complex.continuous_ofReal.comp (poissonKernel_continuous R hR w hw)).mul hF)
  apply Complex.ext
  · have H:=Complex.reCLM.integral_comp_comm hG
    change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re)=(∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re at H
    rw [←H]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (actual_poisson_real_harmonic R hR _ (Complex.continuous_re.comp_continuousOn hf) hu w hw).symm
  · have H:=Complex.imCLM.integral_comp_comm hG
    change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).im)=(∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).im at H
    rw [←H]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact (actual_poisson_real_harmonic R hR _ (Complex.continuous_im.comp_continuousOn hf) hv w hw).symm

/-- Separately harmonic means harmonic in each complex coordinate, using the
standard real/imaginary local mean-value definition of harmonicity. -/
def PolydiscHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop:=
  ContinuousOn f (polydisc d 1) ∧ ∀ z∈polydisc d 1,∀ j,
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).re) ∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).im)

theorem harmonic_radial_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius):Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)):=
  hf.1.comp_continuous (radialPoint_continuous R.val) (radialPoint_mem R.val R.2.1.le R.2.2)

theorem harmonic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (a:ℂ) (ha:‖a‖<1):PolydiscHarmonic (fun x:Fin n→ℂ=>f (Fin.cons a x)):=by
  refine ⟨hf.1.comp (continuous_cons_const a).continuousOn (fun x hx=>cons_mem_polydisc a ha x hx),?_⟩
  intro x hx j
  have H:=hf.2 (Fin.cons a x) (cons_mem_polydisc a ha x hx) j.succ
  simpa only [Fin.cons_update] using H

theorem harmonic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).re) ∧ DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).im):=by
  have H:=hf.2 (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0
  have he:∀ a:ℂ,Function.update (Fin.cons (α:=fun _:Fin (n+1)=>ℂ) (0:ℂ) x) 0 a=Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x:=by
    intro a
    funext j
    cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero]
  simpa only [he] using H

theorem harmonic_slice_head_continuous {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1) (R:HardyRadius):
    ContinuousOn (fun a:ℂ=>f (Fin.cons a x)) (closedBall 0 R.val):=by
  apply hf.1.comp
  · have H:Continuous (fun a:ℂ=>Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x):=by
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero=>exact continuous_id
      | succ i=>exact continuous_const
    exact H.continuousOn
  · intro a ha
    apply cons_mem_polydisc _ _ _ hx
    have H:‖a‖≤R.val:=by simpa [mem_closedBall,dist_zero_right] using ha
    exact H.trans_lt R.2.2

/-- Actual product Poisson representation for separately harmonic complex functions. -/
theorem actual_product_poisson_harmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    (∫ ξ:Fin d→Torus1,(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
    have hG:Continuous G:=(continuous_finsetProd _ (fun j _=>
      Complex.continuous_ofReal.comp ((poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j)))).mul
      (harmonic_radial_continuous f hf R)
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    rw [integral_torusProduct_split G hG]
    have hEqual:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      (↑(poissonKernel R.val (w 0) a):ℂ)*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (Fin.tail w)):=by
      intro a
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1];exact R.2.2
      have H:=ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (harmonic_slice_tail f hf _ ha)
        (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,(↑(poissonKernel R.val (w 0) a):ℂ)*
          ((∏ j:Fin n,(↑(poissonKernel R.val (w j.succ) (y j)):ℂ))*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul];exact congrArg (fun t=>(↑(poissonKernel R.val (w 0) a):ℂ)*t) H
    simp only [hEqual]
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have H:=harmonic_slice_head f hf (Fin.tail w) htail
    have Hmean:=actual_poisson_complex_harmonic R.val R.2.1
      (fun a=>f (Fin.cons a (Fin.tail w))) (harmonic_slice_head_continuous f hf _ htail R)
      (H.1.mono R.2.2.le) (H.2.mono R.2.2.le) (w 0) (hw 0)
    rw [Fin.cons_self_tail] at Hmean
    exact Hmean

theorem actual_product_poisson_harmonic_norm {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    ‖f w‖≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖ ∂torusMeasure d:=by
  rw [←actual_product_poisson_harmonic f hf R w hw]
  calc
    _≤∫ ξ:Fin d→Torus1,‖(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)‖ ∂torusMeasure d:=
      norm_integral_le_integral_norm _
    _=_:=by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [norm_mul,norm_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (poissonKernel_nonneg R.val R.2.1 _ (hw j) _)]

/-- Actual harmonic h^s embeddings for all s>1, as asserted separately in
Theorem 1.1, with the standard local mean-value definition. -/
theorem hardy_harmonic_embedding_from_packing {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (s:ℝ) (hs:1<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
      (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d*hardyPowerIntegral d s f:=by
  have H:=hardy_embedding_from_poisson_majorant z hz θ hθ N P hPack 1 s (by norm_num) hs
    f (harmonic_radial_continuous f hf)
    (fun R w hw=>by simpa only [Real.rpow_one] using actual_product_poisson_harmonic_norm f hf R w hw)
  simpa only [one_mul] using H

theorem hardySI_harmonic_embedding {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)] (hp:2<p)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (s:ℝ) (hs:1<s):
    ∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,PolydiscHarmonic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let C:ℝ≥0∞:=ENNReal.ofReal P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
    (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d
  have hC:C≠∞:=by
    unfold C
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))) ?_
    apply ENNReal.pow_ne_top
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
  exact ⟨C,hC,fun f hf=>hardy_harmonic_embedding_from_packing z hz θ hθ N (ENNReal.ofReal P) hPack s hs f hf⟩
end
end R466

end

/-! ## R466.ActualFiniteInterpolation -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem bounded_analytic_hardy_extension {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hc:Continuous g) (ha:PolydiscAnalytic g):
    ∃ f:HardySpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨ha.1.congr he,?_⟩
    intro z hz j
    apply (ha.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  obtain ⟨B,hB⟩:∃ B:ℝ,∀ z∈closedBall (0:(Fin d→ℂ)) 1,‖g z‖≤B:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hc.continuousOn
  have hbound:hardyENorm d p F≤ENNReal.ofReal B:=by
    unfold hardyENorm
    apply iSup_le
    intro R
    have H:∀ ξ:Fin d→Torus1,‖F (radialPoint R.val ξ)‖≤B:=by
      intro ξ
      rw [he _ (radialPoint_mem _ R.2.1.le R.2.2 _)]
      apply hB
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)]
      intro j
      rw [radialPoint_norm _ R.2.1.le]
      exact R.2.2.le
    simpa using (paperELpNorm_le_of_ae_bound (p:=ENNReal.ofReal p) (μ:=torusMeasure d)
      (radialFunction_continuous F hF R.val R.2.1.le R.2.2).aestronglyMeasurable (ae_of_all _ H))
  let f:HardySpace d p:=⟨F,⟨hF,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound,fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

/-- Actual finite polynomial interpolation, choosing for each unequal node pair
a differing coordinate. This establishes the nonempty norm-infimum domain. -/
theorem finite_hardy_interpolation {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (b:κ→ℂ):∃ f:HardySpace d p,∀ i,f.val (z i)=b i:=by
  classical
  have H:∀ i k:κ,∃ j:Fin d,i≠k→z i j≠z k j:=by
    intro i k
    by_cases hik:i=k
    · exact ⟨⟨0,hd⟩,fun h=>(h hik).elim⟩
    · have hn:z i≠z k:=fun e=>hik (hinj e)
      by_contra h
      push_neg at h
      exact hn (funext (fun j=>(h j).2))
  choose c hc using H
  let L:κ→(Fin d→ℂ)→ℂ:=fun i w=>∏ k∈Finset.univ.erase i,(w (c i k)-z k (c i k))/(z i (c i k)-z k (c i k))
  have hL:∀ i:κ,Continuous (L i):=by
    intro i
    apply continuous_finsetProd
    intro k hk
    exact ((continuous_apply (c i k)).sub continuous_const).div_const _
  have hLa:∀ i:κ,PolydiscAnalytic (L i):=by
    intro i
    refine ⟨(hL i).continuousOn,?_⟩
    intro w hw j
    apply DifferentiableOn.fun_finsetProd
    intro k hk
    have Hdiff:DifferentiableOn ℂ (fun a:ℂ=>Function.update w j a (c i k)) (ball 0 1):=by
      by_cases he:c i k=j
      · rw [he]; simp only [Function.update_self]; fun_prop
      · simpa [Function.update_of_ne he] using (differentiableOn_const (c:=w (c i k)) (𝕜:=ℂ) (s:=ball 0 1))
    exact (Hdiff.sub (differentiableOn_const _)).div_const _
  have hLval:∀ i k:κ,L i (z k)=if i=k then 1 else 0:=by
    intro i k
    by_cases hik:i=k
    · subst k
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro l hl
      exact div_self (sub_ne_zero.mpr (hc i l (Ne.symm (Finset.ne_of_mem_erase hl))))
    · rw [if_neg hik]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik,Finset.mem_univ k⟩)
      simp
  let g:(Fin d→ℂ)→ℂ:=fun w=>∑ i,b i*L i w
  have hg:Continuous g:=continuous_finsetSum _ (fun i _=>continuous_const.mul (hL i))
  have hga:PolydiscAnalytic g:=by
    refine ⟨hg.continuousOn,?_⟩
    intro w hw j
    apply DifferentiableOn.fun_sum
    intro i hi
    exact (differentiableOn_const _).mul ((hLa i).2 w hw j)
  obtain ⟨f,hf⟩:=bounded_analytic_hardy_extension (p:=p) g hg hga
  refine ⟨f,fun i=>?_⟩
  rw [hf _ (hz i)]
  unfold g
  simp [hLval]

def signedCostSet {κ:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (ε:SignFamily κ):Set ℝ:=
  {r|∃ f:HardySpace d p, (∀ i,f.val (z i)=(↑(signValue ε i):ℂ))∧‖f‖=r}

def signedCost {κ:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (ε:SignFamily κ):ℝ:=
  sInf (signedCostSet (p:=p) z ε)

theorem signedCostSet_nonempty {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (ε:SignFamily κ):(signedCostSet (p:=p) z ε).Nonempty:=by
  obtain ⟨f,hf⟩:=finite_hardy_interpolation hd (p:=p) z hz hinj (fun i=>(↑(signValue ε i):ℂ))
  exact ⟨‖f‖,f,hf,rfl⟩

theorem signedCost_nonneg {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (ε:SignFamily κ):0≤signedCost (p:=p) z ε:=by
  apply le_csInf (signedCostSet_nonempty hd z hz hinj ε)
  rintro r ⟨f,hf,rfl⟩
  exact norm_nonneg _

end
end R466

end

/-! ## R466.ActualFiniteSignedPairing -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def signedKernelIntegral {κ:Type u} [Fintype κ] {d:ℕ} (q:ℝ) (z:κ→Fin d→ℂ) (ε:SignFamily κ):ℝ:=
  ∫ ξ,‖signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε‖^q ∂torusMeasure d

theorem signedKernelIntegral_nonneg {κ:Type u} [Fintype κ] {d:ℕ} (q:ℝ) (z:κ→Fin d→ℂ)
    (ε:SignFamily κ):0≤signedKernelIntegral q z ε:=
  integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)

theorem signed_pairing_bound {κ:Type u} [Fintype κ] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (ε:SignFamily κ) (f:HardySpace d p) (hf:∀ i,f.val (z i)=(↑(signValue ε i):ℂ)):
    (∑ i,hardyWeight (z i))≤‖f‖*(signedKernelIntegral q z ε)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let A:ℝ:=∑ i,hardyWeight (z i)
  have hA:0≤A:=Finset.sum_nonneg (fun i _=>(hardyWeight_pos _ (hz i)).le)
  let a:κ→ℂ:=fun i=>(↑(signValue ε i):ℂ)*(↑(hardyWeight (z i)):ℂ)
  have hpair:∑ i,a i*f.val (z i)=(↑A:ℂ):=by
    unfold a A
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf i,mul_right_comm,←Complex.ofReal_mul,←pow_two,signValue_sq,Complex.ofReal_one,one_mul]
  obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius z (fun i j=>hz i j)
  have H:∀ n:ℕ,A≤‖f‖*(∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖^q ∂torusMeasure d)^(1/q):=by
    intro n
    obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
    let R:HardyRadius:=⟨approachingRadius t n,hR,hR1⟩
    have hBound:=actual_finite_cauchy_holder hpq f R z
      (fun i j=>lt_of_le_of_lt (hzt i j) (by change t<approachingRadius t n;linarith)) a
    rwa [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hBound
  have Hlim:=((finiteCauchy_integral_tendsto q (by linarith) z a t ht ht1 hzt).rpow_const
    (p:=1/q) (Or.inr (by positivity))).const_mul ‖f‖
  have Hbound:A≤‖f‖*(∫ ξ,‖finiteCauchySynthesis 1 z a ξ‖^q ∂torusMeasure d)^(1/q):=
    ge_of_tendsto Hlim (Eventually.of_forall H)
  have he:∀ ξ,finiteCauchySynthesis 1 z a ξ=(starRingEnd ℂ) (signedSynthesis (fun i=>hardyNormalizedKernel (z i) ξ) ε):=by
    intro ξ
    rw [finiteCauchySynthesis,signedSynthesis,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,Complex.conj_ofReal,hardyNormalized_eq_weight_szego,map_mul,Complex.conj_ofReal,conj_szegoKernel]
    unfold a
    rw [mul_assoc]
  simpa only [he,Complex.norm_conj,signedKernelIntegral,A] using Hbound

theorem sum_hardyWeight_pos {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ}
    (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):0<∑ i,hardyWeight (z i):=by
  exact Finset.sum_pos (fun i _=>hardyWeight_pos _ (hz i)) Finset.univ_nonempty

/-- Infimum over actual finite interpolants: no assumed cost attainment. -/
theorem signed_cost_pairing {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ} (hd:0<d)
    {p q:ℝ} [Fact (1≤p)] (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z) (ε:SignFamily κ):
    0<signedCost (p:=p) z ε ∧
      (∑ i,hardyWeight (z i))≤signedCost (p:=p) z ε*(signedKernelIntegral q z ε)^(1/q):=by
  let A:ℝ:=∑ i,hardyWeight (z i)
  let G:ℝ:=(signedKernelIntegral q z ε)^(1/q)
  have hA:0<A:=sum_hardyWeight_pos z hz
  have hG0:0≤G:=Real.rpow_nonneg (signedKernelIntegral_nonneg q z ε) _
  have hG:0<G:=by
    by_contra! h
    have he:G=0:=le_antisymm h hG0
    obtain ⟨f,hf⟩:=finite_hardy_interpolation hd (p:=p) z hz hinj (fun i=>(↑(signValue ε i):ℂ))
    have H:A≤‖f‖*G:=signed_pairing_bound hpq z hz ε f hf
    rw [he,mul_zero] at H
    linarith
  have H:A/G≤signedCost (p:=p) z ε:=by
    apply le_csInf (signedCostSet_nonempty hd z hz hinj ε)
    rintro r ⟨f,hf,rfl⟩
    exact (div_le_iff₀ hG).mpr (signed_pairing_bound hpq z hz ε f hf)
  exact ⟨(div_pos hA hG).trans_le H,(div_le_iff₀ hG).mp H⟩

theorem signed_cost_lower_of_bound {κ:Type u} [Fintype κ] [Nonempty κ] {d:ℕ} (hd:0<d)
    {p q:ℝ} [Fact (1≤p)] (hpq:p.HolderConjugate q) (z:κ→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z) (ε:SignFamily κ)
    (C:ℝ) (hC:0<C)
    (hCost:signedCost (p:=p) z ε≤C*(∑ i,hardyWeight (z i))^(1/p)):
    C^(-q)*(∑ i,hardyWeight (z i))≤signedKernelIntegral q z ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let A:ℝ:=∑ i,hardyWeight (z i)
  let G:ℝ:=(signedKernelIntegral q z ε)^(1/q)
  have hA:0<A:=sum_hardyWeight_pos z hz
  have hG:0≤G:=Real.rpow_nonneg (signedKernelIntegral_nonneg q z ε) _
  have H:A≤C*A^(1/p)*G:=(signed_cost_pairing hd hpq z hz hinj ε).2.trans
    (mul_le_mul_of_nonneg_right hCost hG)
  have he:A^(1/p)*A^(1/q)=A:=by rw [←Real.rpow_add hA,hInv,Real.rpow_one]
  have K:A^(1/q)≤C*G:=le_of_mul_le_mul_left (by rw [he,←mul_assoc,mul_comm _ C];exact H)
    (Real.rpow_pos_of_pos hA _)
  have K':C⁻¹*A^(1/q)≤G:=by
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hC).mpr (by rw [mul_comm];exact K)
  have hq0:0<q:=by linarith
  have K'' := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA.le _)) K' hq0.le
  unfold G at K''
  rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA.le _),Real.inv_rpow hC.le,
    ←Real.rpow_neg hC.le,←Real.rpow_mul hA.le,one_div_mul_cancel hq0.ne',Real.rpow_one,
    ←Real.rpow_mul (signedKernelIntegral_nonneg q z ε),one_div_mul_cancel hq0.ne',Real.rpow_one] at K''
  exact K''

end
end R466

end

/-! ## R466.ActualFiniteSignedTests -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem signAverage_mono {κ:Type u} [Fintype κ] (f g:SignFamily κ→ℝ) (h:∀ ε,f ε≤g ε):
    signAverage f≤signAverage g:=by
  unfold signAverage
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ε _=>h ε)) (by positivity)

theorem signAverage_const {κ:Type u} [Fintype κ] (a:ℝ):
    signAverage (fun _:SignFamily κ=>a)=a:=by
  have hN:(Fintype.card (SignFamily κ):ℝ)≠0:=by exact_mod_cast (sign_card_pos (ι:=κ)).ne'
  simp [signAverage,nsmul_eq_mul,hN,mul_div_cancel_left₀]

def goodSignFraction {κ:Type u} [Fintype κ] (f:SignFamily κ→ℝ) (B:ℝ):ℝ:=
  signAverage (fun ε=>if f ε≤B then 1 else 0)

/-- Exact finite Markov bound, used instead of a negative-exponent Jensen proof.
This preserves the paper's full arbitrary-positive-moment hypothesis. -/
theorem good_fraction_of_moment {κ:Type u} [Fintype κ] (f:SignFamily κ→ℝ) (hf:∀ ε,0≤f ε)
    {B t:ℝ} (hB:0<B) (ht:0<t)
    (hMoment:signAverage (fun ε=>f ε^t)≤B^t/2):
    1/2≤goodSignFraction f B:=by
  let bad:SignFamily κ→ℝ:=fun ε=>if f ε≤B then 0 else 1
  have htest:=signAverage_mono (fun ε=>bad ε*B^t) (fun ε=>f ε^t) (fun ε=>by
    dsimp [bad]
    split
    · simp [Real.rpow_nonneg (hf ε)]
    · rw [one_mul]
      exact Real.rpow_le_rpow hB.le (le_of_lt (lt_of_not_ge ‹¬f ε≤B›)) ht.le)
  rw [signAverage_mul_const] at htest
  have hb:signAverage bad≤1/2:=le_of_mul_le_mul_right (htest.trans (hMoment.trans_eq (by ring)))
    (Real.rpow_pos_of_pos hB _)
  have he:goodSignFraction f B+signAverage bad=1:=by
    unfold goodSignFraction
    rw [←signAverage_add]
    have H:(fun ε:SignFamily κ=>(if f ε≤B then (1:ℝ) else 0)+bad ε)=(fun _=>1):=by
      funext ε
      unfold bad
      split <;> simp_all
    rw [H,signAverage_const]
  linarith

def FiniteSignFractionCondition {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  ∃ C τ:ℝ,0<C∧0<τ∧∀ J:Finset ι,J.Nonempty→
    τ≤goodSignFraction (signedCost (p:=p) (fun i:↥J=>z i.val))
      (C*(∑ i:↥J,hardyWeight (z i.val))^(1/p))

def FiniteSignMomentCondition {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  ∃ C t:ℝ,0<C∧0<t∧∀ J:Finset ι,J.Nonempty→
    signAverage (fun ε=>signedCost (p:=p) (fun i:↥J=>z i.val) ε^t)≤
      C^t*(∑ i:↥J,hardyWeight (z i.val))^(t/p)

theorem sign_moment_implies_fraction {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hMoment:FiniteSignMomentCondition (p:=p) z):FiniteSignFractionCondition (p:=p) z:=by
  obtain ⟨C,t,hC,ht,H⟩:=hMoment
  let D:ℝ:=2^(1/t)*C
  refine ⟨D,1/2,mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC,by norm_num,?_⟩
  intro J hJ
  haveI:Nonempty ↥J:=hJ.coe_sort
  let A:ℝ:=∑ i:↥J,hardyWeight (z i.val)
  have hA:0<A:=sum_hardyWeight_pos (fun i:↥J=>z i.val) (fun i=>hz i.val)
  let B:ℝ:=D*A^(1/p)
  have hD:0<D:=mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC
  have hB:0<B:=mul_pos hD (Real.rpow_pos_of_pos hA _)
  have Hpow:B^t/2=C^t*A^(t/p):=by
    unfold B D
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hA.le _),
      Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) hC.le,
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div_mul_cancel ht.ne',Real.rpow_one,
      ←Real.rpow_mul hA.le,show 1/p*t=t/p by ring]
    ring
  have hsubinj:Function.Injective (fun i:↥J=>z i.val):=fun _ _ he=>Subtype.ext (hinj he)
  exact good_fraction_of_moment _ (signedCost_nonneg hd _ (fun i:↥J=>hz i.val) hsubinj) hB ht
    ((H J hJ).trans_eq Hpow.symm)

theorem finite_sign_fraction_signed_lower {ι:Type u} {d:ℕ} (hd:0<d) {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hFraction:FiniteSignFractionCondition (p:=p) z):
    ∃ c:ℝ,0<c∧∀ J:Finset ι,J.Nonempty→
      c*(∑ i:↥J,hardyWeight (z i.val))≤signAverage (signedKernelIntegral q (fun i:↥J=>z i.val)):=by
  obtain ⟨C,τ,hC,hτ,H⟩:=hFraction
  refine ⟨τ*C^(-q),mul_pos hτ (Real.rpow_pos_of_pos hC _),?_⟩
  intro J hJ
  haveI:Nonempty ↥J:=hJ.coe_sort
  let A:ℝ:=∑ i:↥J,hardyWeight (z i.val)
  have hA:0<A:=sum_hardyWeight_pos (fun i:↥J=>z i.val) (fun i=>hz i.val)
  let g:SignFamily ↥J→ℝ:=fun ε=>if signedCost (p:=p) (fun i:↥J=>z i.val) ε≤C*A^(1/p) then 1 else 0
  have hsubinj:Function.Injective (fun i:↥J=>z i.val):=fun _ _ he=>Subtype.ext (hinj he)
  have Hpoint:∀ ε:SignFamily ↥J,g ε*(C^(-q)*A)≤signedKernelIntegral q (fun i:↥J=>z i.val) ε:=by
    intro ε
    unfold g
    split
    · rw [one_mul]
      exact signed_cost_lower_of_bound hd hpq _ (fun i:↥J=>hz i.val) hsubinj ε C hC ‹_›
    · rw [zero_mul]
      exact signedKernelIntegral_nonneg _ _ _
  have Havg:=signAverage_mono _ _ Hpoint
  rw [signAverage_mul_const] at Havg
  have hsign:τ≤signAverage g:=H J hJ
  calc
    _=τ*(C^(-q)*A):=by ring
    _≤signAverage g*(C^(-q)*A):=mul_le_mul_of_nonneg_right hsign (mul_nonneg (Real.rpow_nonneg hC.le _) hA.le)
    _≤_:=Havg

theorem hardy_receiver_packing_from_signed {ι:Type u} {d:ℕ} (hd:0<d)
    {q:ℝ} (hq:1<q) (hq2:q<2) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (c:ℝ) (hc:0<c) (hSigned:∀ J:Finset ι,J.Nonempty→
      c*(∑ i:↥J,hardyWeight (z i.val))≤signAverage (signedKernelIntegral q (fun i:↥J=>z i.val))):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  obtain ⟨N,P,hP,hPack⟩:=hardy_uniform_kernel_packing.{u} d hd hq hq2 hc
  refine ⟨N,P,hP,?_⟩
  intro J
  by_cases hJ:J.Nonempty
  · haveI :Nonempty ↥J:=hJ.coe_sort
    have H:=hPack ↥J (fun i=>z i.val) (fun i j=>hz i.val j) (fun i=>θ i.val) (fun i j=>hθ i.val j)
      (hSigned J hJ)
    change ENNReal.ofReal (∑ i:↥J,hardyWeight (z i.val))≤ENNReal.ofReal P*
      torusMeasure d (⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val)) at H
    have Hsum:(∑ i:↥J,hardyWeight (z i.val))=(∑ i∈J,hardyWeight (z i)):=by
      change (∑ i∈J.attach,hardyWeight (z i.val))=_
      exact Finset.sum_attach J (fun i=>hardyWeight (z i))
    rw [Hsum] at H
    have He:(⋃ i:↥J,receiverRectangle N (z i.val) (θ i.val))=
        ⋃ i∈J,receiverRectangle N (z i) (θ i):=by ext x;simp
    rwa [He] at H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

theorem hardy_receiver_packing_from_finite_tests {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    ∃ N:ℕ,∃ P:ℝ,0<P∧∀ J:Finset ι,
      ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤ENNReal.ofReal P*
        torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)):=by
  let q:=p/(p-1)
  obtain ⟨hpq,hq,hq2⟩:=holder_dual_gt2 p hp
  have hFraction:FiniteSignFractionCondition (p:=p) z:=hTests.elim id (sign_moment_implies_fraction hd z hz hinj)
  obtain ⟨c,hc,hSigned⟩:=finite_sign_fraction_signed_lower hd hpq z hz hinj hFraction
  exact hardy_receiver_packing_from_signed hd hq hq2 z hz θ hθ c hc hSigned

end
end R466

end

/-! ## R466.ActualHardyConclusion -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def hardyAtomicMeasure {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Measure (Fin d→ℂ):=
  Measure.sum (fun i=>ENNReal.ofReal (hardyWeight (z i)) • Measure.dirac (z i))

theorem hardy_atomic_measure_apply_measurable {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ)
    (A:Set (Fin d→ℂ)) (hA:MeasurableSet A):
    hardyAtomicMeasure z A=∑' i,if z i∈A then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  rw [hardyAtomicMeasure,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [Measure.smul_apply,Measure.dirac_apply' _ hA,smul_eq_mul]
  by_cases hi:z i∈A <;> simp [hi]

/-- Genuine atomic measure identity on every set, even if its ambient tent
definition has not been separately proved Borel. The common support is countable. -/
theorem hardy_atomic_measure_apply {ι:Type u} [Countable ι] {d:ℕ} (z:ι→Fin d→ℂ)
    (A:Set (Fin d→ℂ)):
    hardyAtomicMeasure z A=∑' i,if z i∈A then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  let R:Set (Fin d→ℂ):=range z
  have hR:R.Countable:=countable_range z
  have hnull:hardyAtomicMeasure z Rᶜ=0:=by
    rw [hardy_atomic_measure_apply_measurable z _ hR.measurableSet.compl]
    simp [R]
  have hAR:MeasurableSet (A∩R):=(hR.mono inter_subset_right).measurableSet
  have H:hardyAtomicMeasure z A=hardyAtomicMeasure z (A∩R):=by
    apply le_antisymm
    · have hs:A⊆(A∩R)∪Rᶜ:=by intro x hx;by_cases h:x∈R <;> simp [hx,h]
      exact (measure_mono hs).trans ((measure_union_le _ _).trans_eq (by rw [hnull,add_zero]))
    · exact measure_mono inter_subset_left
  rw [H,hardy_atomic_measure_apply_measurable z _ hAR]
  simp [R]

/-- Actual Version 5 S(U). The full-circle arc permits every disk point
including zero; a proper positive-length arc permits only nonzero points
with its true angular and height conditions. -/
def actualTentSet {d:ℕ} (U:Set (Fin d→Torus1)):Set (Fin d→ℂ):=
  {w|w∈polydisc d 1∧∃ I:Fin d→CircleArc,arcRectangle I⊆U∧∀ j,
    (I j).carrier=univ ∨
      (w j≠0 ∧ volume.real (I j).carrier<1 ∧ ∃ a:Torus1,
        w j=(↑‖w j‖:ℂ)*circlePoint a∧a∈(I j).carrier∧1-‖w j‖≤volume.real (I j).carrier)}

theorem actualCircleAngle_unique (w:ℂ) (hw:w≠0) (a b:Torus1)
    (ha:w=(↑‖w‖:ℂ)*circlePoint a) (hb:w=(↑‖w‖:ℂ)*circlePoint b):a=b:=by
  have he:circlePoint a=circlePoint b:=mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)) (ha.symm.trans hb)
  have H:=circle_chord a b
  rw [he,sub_self,norm_zero] at H
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

theorem actualTentSet_implies_nodeInTent {d:ℕ} (U:Set (Fin d→Torus1)) (w:Fin d→ℂ)
    (θ:Fin d→Torus1) (hθ:∀ j,w j=(↑‖w j‖:ℂ)*circlePoint (θ j))
    (hw:w∈actualTentSet U):nodeInTent U w θ:=by
  rcases hw with ⟨hdisc,I,hI,hT⟩
  refine ⟨I,hI,?_⟩
  intro j
  rcases hT j with hfull|⟨hNZ,hproper,a,ha,haI,hheight⟩
  · rw [hfull]
    refine ⟨mem_univ _,?_⟩
    rw [Measure.real,AddCircle.measure_univ,ENNReal.toReal_ofReal (by norm_num)]
    linarith [norm_nonneg (w j)]
  · have he:a=θ j:=actualCircleAngle_unique _ hNZ _ _ ha (hθ j)
    exact ⟨by rwa [←he],hheight⟩

theorem hardy_atomic_measure_tent_le {ι:Type u} [Countable ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (U:Set (Fin d→Torus1)):
    hardyAtomicMeasure z (actualTentSet U)≤
      ∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  rw [hardy_atomic_measure_apply]
  apply ENNReal.tsum_le_tsum
  intro i
  split
  · rw [if_pos (actualTentSet_implies_nodeInTent U (z i) (θ i) (hθ i) ‹_›)]
  · exact zero_le

/-- The exact three main conclusions: actual open-set atomic measure estimate,
all positive analytic exponents (including quasi-Banach H^s), and all harmonic
s>1. Uniform C across analytic s is stronger than the paper's quantifier. -/
def HardyCarlesonConclusions {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Prop:=
  (∃ C:ℝ≥0∞,C≠∞∧∀ U:Set (Fin d→Torus1),IsOpen U→
    hardyAtomicMeasure z (actualTentSet U)≤C*torusMeasure d U) ∧
  (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f) ∧
  (∀ s:ℝ,1<s→∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,PolydiscHarmonic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f)

theorem hardy_carleson_conclusions_from_packing {ι:Type u} [Countable ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞) (hP:P≠∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i))):
    HardyCarlesonConclusions z:=by
  let K:ℝ≥0∞:=P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d
  have hK:K≠∞:=by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))))))
      (ENNReal.pow_ne_top (by norm_num))
  let C:ℝ≥0∞:=P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (ENNReal.pow_ne_top (by norm_num))
  refine ⟨⟨K,hK,?_⟩,⟨C,hC,?_⟩,?_⟩
  · intro U hU
    exact (hardy_atomic_measure_tent_le z θ hθ U).trans (all_open_tent_mass N z (fun i j=>hz i j) θ P hPack U hU.measurableSet)
  · exact fun s hs f hf=>hardy_analytic_embedding_from_packing z hz θ hθ N P hPack s hs f hf
  · intro s hs
    let D:ℝ≥0∞:=P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
      (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d
    have hD:D≠∞:=by
      unfold D
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
        (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))) ?_
      apply ENNReal.pow_ne_top
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
    exact ⟨D,hD,fun f hf=>hardy_harmonic_embedding_from_packing z hz θ hθ N P hPack s hs f hf⟩

/-- Version 5 Theorem 1.1, with all original conclusions in one theorem,
on every finite/countable actual node sequence; ordinary analyticity and the
standard local mean-value definition of separate harmonicity are used. -/
theorem R466_theorem_1_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hSI:SimplyInterpolating (p:=p) z):
    HardyCarlesonConclusions z∧UniversallyInterpolating (p:=p) z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  exact ⟨hardy_carleson_conclusions_from_packing z hz θ hθ N (ENNReal.ofReal P) ENNReal.ofReal_ne_top hPack,
    (hardySI_analytic_and_universal hd hp z hz hSI).2⟩

/-- Version 5 Proposition 5.1: either finite signed infimum-cost premise,
with constants independent of J, implies all embeddings and the open-set
condition, but not surjectivity of the infinite trace. -/
theorem R466_proposition_5_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    HardyCarlesonConclusions z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardy_receiver_packing_from_finite_tests hd hp z hz hinj θ hθ hTests
  exact hardy_carleson_conclusions_from_packing z hz θ hθ N (ENNReal.ofReal P) ENNReal.ofReal_ne_top hPack

end
end R466

end

/-! ## R466.ActualPowerReduction -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- Actual quasi-Banach Hardy membership, valid for every real positive p. -/
def HardyClass {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):Prop:=
  PolydiscAnalytic f∧hardyPowerIntegral d p f≠∞

def RawSimplyInterpolating {ι:Type u} {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ):Prop:=
  ∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,HardyClass p f∧
    ∀ i,b i=(↑(hardyWeight (z i)^(1/p)):ℂ)*f (z i)

def AnalyticHardyCarleson {ι:Type u} {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ):Prop:=
  ∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,HardyClass p f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^p))≤C*hardyPowerIntegral d p f

theorem actual_SI_implies_raw_SI {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hSI:SimplyInterpolating (p:=p) z):RawSimplyInterpolating p z:=by
  intro b hb
  obtain ⟨f,hf⟩:=hSI ⟨b,hb⟩
  have hp:0<p:=by linarith [(Fact.out : 1≤p)]
  exact ⟨f.val,⟨f.property.1,ne_top_of_le_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1)) (hardyPowerIntegral_le_norm_power f.val hp)⟩,hf⟩

theorem polynomial_power_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (k:ℕ):
    PolydiscAnalytic (fun z=>f z^k):=
  ⟨hf.1.pow k,fun z hz j=>(hf.2 z hz j).pow k⟩

theorem norm_pow_rpow (v:ℂ) (k:ℕ) (p:ℝ):‖v^k‖^p=‖v‖^((k:ℝ)*p):=by
  rw [norm_pow,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]

/-- Exact norm-power identity, including p<1 and no boundary trace premise. -/
theorem hardy_power_integral_identity {d:ℕ} (f:(Fin d→ℂ)→ℂ) (k:ℕ) (p:ℝ):
    hardyPowerIntegral d p (fun z=>f z^k)=hardyPowerIntegral d ((k:ℝ)*p) f:=by
  unfold hardyPowerIntegral
  simp only [norm_pow_rpow]

theorem hardy_class_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (k:ℕ) (p:ℝ)
    (hf:HardyClass ((k:ℝ)*p) f):HardyClass p (fun z=>f z^k):=
  ⟨polynomial_power_analytic f hf.1 k,by rw [hardy_power_integral_identity];exact hf.2⟩

theorem normalized_trace_power {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:(Fin d→ℂ)→ℂ) (k:ℕ) (hk:0<k) {p:ℝ} (hp:0<p):
    ((↑(hardyWeight z^(1/((k:ℝ)*p))):ℂ)*f z)^k=(↑(hardyWeight z^(1/p)):ℂ)*f z^k:=by
  have hK:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  rw [mul_pow,←Complex.ofReal_pow,←Real.rpow_natCast,←Real.rpow_mul (hardyWeight_pos _ hz).le,
    show 1/((k:ℝ)*p)*(k:ℝ)=1/p by field_simp [hK,hp.ne']]

/-- The paper's subunit power reduction for SI: coordinatewise complex roots
of genuine l^p data, then actual H^{kp} interpolation. -/
theorem raw_SI_power_lower {ι:Type u} {d:ℕ} {p:ℝ} (hp:0<p) (k:ℕ) (hk:0<k)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:RawSimplyInterpolating ((k:ℝ)*p) z):RawSimplyInterpolating p z:=by
  intro b hb
  choose c hc using (fun i=>IsAlgClosed.exists_pow_nat_eq (b i) hk)
  have hK:0<(k:ℝ):=by exact_mod_cast hk
  have ha:0<(k:ℝ)*p:=mul_pos hK hp
  have hhp:0<(ENNReal.ofReal p).toReal:=by rw [ENNReal.toReal_ofReal hp.le];exact hp
  have hha:0<(ENNReal.ofReal ((k:ℝ)*p)).toReal:=by rw [ENNReal.toReal_ofReal ha.le];exact ha
  have hsum:=hb.summable hhp
  rw [ENNReal.toReal_ofReal hp.le] at hsum
  have he:∀ i,‖c i‖^((k:ℝ)*p)=‖b i‖^p:=fun i=>by rw [←norm_pow_rpow, hc i]
  have hmem:Memℓp c (ENNReal.ofReal ((k:ℝ)*p)):=by
    apply (memℓp_gen_iff hha).mpr
    rw [ENNReal.toReal_ofReal ha.le]
    simpa only [he] using hsum
  obtain ⟨g,hg,hinterp⟩:=hSI c hmem
  refine ⟨fun w=>g w^k,hardy_class_power g k p hg,?_⟩
  intro i
  rw [←hc i,hinterp i,normalized_trace_power _ (hz i) g k hk hp]

/-- Any H^p Carleson embedding forces H^{kp} Carleson by testing powers. -/
theorem analytic_carleson_power_raise {ι:Type u} {d:ℕ} {p:ℝ} (k:ℕ)
    (z:ι→Fin d→ℂ) (h:AnalyticHardyCarleson p z):AnalyticHardyCarleson ((k:ℝ)*p) z:=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨C,hC,?_⟩
  intro f hf
  have Htest:=H (fun w=>f w^k) (hardy_class_power f k p hf)
  simpa only [norm_pow_rpow,hardy_power_integral_identity] using Htest

/-- Exact conditional implication using the paper's cited external negative
construction. This theorem DOES NOT assert a Lean proof of CD's example. -/
theorem subunit_negative_power_transfer {ι:Type u} {d:ℕ} {p:ℝ} (hp:0<p) (k:ℕ) (hk:0<k)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:RawSimplyInterpolating ((k:ℝ)*p) z)
    (hNonCarleson:¬AnalyticHardyCarleson ((k:ℝ)*p) z):
    RawSimplyInterpolating p z ∧ ¬AnalyticHardyCarleson p z:=
  ⟨raw_SI_power_lower hp k hk z hz hSI,
    fun h=>hNonCarleson (analytic_carleson_power_raise k z h)⟩

end
end R466

end

/-! ## R466.ActualNegativeTransfer -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem subunit_integer_choice {p:ℝ} (hp:0<p) (hp1:p<1):
    ∃ k:ℕ,0<k∧1≤(k:ℝ)*p∧(k:ℝ)*p≤2:=by
  let k:=⌈1/p⌉₊
  have hK:0<k:=Nat.ceil_pos.mpr (one_div_pos.mpr hp)
  have hL:=Nat.le_ceil (1/p)
  have hU:=Nat.ceil_lt_add_one (one_div_nonneg.mpr hp.le)
  refine ⟨k,hK,?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_right hL hp.le
    rwa [one_div_mul_cancel hp.ne'] at H
  · have H:=mul_lt_mul_of_pos_right hU hp
    rw [add_mul,one_div_mul_cancel hp.ne',one_mul] at H
    exact (H.trans (by linarith)).le

theorem tail_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    PolydiscAnalytic (fun w:Fin (d+1)→ℂ=>f (Fin.tail w)):=by
  have hTail:Continuous (fun w:Fin (d+1)→ℂ=>Fin.tail w):=continuous_pi (fun j=>continuous_apply j.succ)
  have hmem:∀ w∈polydisc (d+1) 1,Fin.tail w∈polydisc d 1:=fun w hw j=>hw j.succ
  refine ⟨hf.1.comp hTail.continuousOn hmem,?_⟩
  intro w hw j
  cases j using Fin.cases with
  | zero=>
    have he:∀ a:ℂ,Fin.tail (Function.update w 0 a)=Fin.tail w:=by
      intro a
      funext k
      exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
    simp only [he]
    exact differentiableOn_const _
  | succ j=>
    have he:∀ a:ℂ,Fin.tail (Function.update w j.succ a)=Function.update (Fin.tail w) j a:=by
      intro a
      funext k
      by_cases h:k=j
      · subst k; simp [Fin.tail]
      · unfold Fin.tail
        rw [Function.update_of_ne (Fin.succ_inj.not.mpr h),Function.update_of_ne h]
    simp only [he]
    exact hf.2 (Fin.tail w) (hmem w hw) j

theorem hardy_power_integral_tail {d:ℕ} (p:ℝ) (hp:0<p) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    hardyPowerIntegral (d+1) p (fun w:Fin (d+1)→ℂ=>f (Fin.tail w))=hardyPowerIntegral d p f:=by
  unfold hardyPowerIntegral
  congr 1
  funext R
  let F:(Fin (d+1)→Torus1)→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖f (Fin.tail (radialPoint R.val ξ))‖^p)
  have hF:Measurable F:=((radialFunction_continuous _ (tail_analytic f hf) R.val R.2.1.le R.2.2).norm.rpow_const
    (fun _=>Or.inr hp.le)).measurable.ennreal_ofReal
  change (∫⁻ ξ,F ξ ∂torusMeasure (d+1))=_
  unfold torusMeasure
  rw [lintegral_product_split (fun _=>volume) F hF]
  have he:∀ a:Torus1,∀ y:Fin d→Torus1,F (Fin.cons a y)=ENNReal.ofReal (‖f (radialPoint R.val y)‖^p):=by
    intro a y
    unfold F
    congr 3
  simp only [he]
  rw [lintegral_const]
  simp [AddCircle.measure_univ]

def extendZeroNode {d:ℕ} (w:Fin d→ℂ):Fin (d+1)→ℂ:=Fin.cons 0 w

theorem extendZeroNode_mem {d:ℕ} (w:Fin d→ℂ) (hw:w∈polydisc d 1):
    extendZeroNode w∈polydisc (d+1) 1:=cons_mem_polydisc _ (by norm_num) w hw

theorem tail_extendZeroNode {d:ℕ} (w:Fin d→ℂ):Fin.tail (extendZeroNode w)=w:=Fin.tail_cons _ _

theorem extendZeroNode_injective (d:ℕ):Function.Injective (extendZeroNode (d:=d)):=by
  intro a b h
  have he:=congrArg Fin.tail h
  simpa [extendZeroNode] using he

theorem extendZeroNode_weight {d:ℕ} (w:Fin d→ℂ):hardyWeight (extendZeroNode w)=hardyWeight w:=by
  simp [hardyWeight,Fin.prod_univ_succ,extendZeroNode,oneWeight]

/-- Embedding the original nodes by appending one zero coordinate preserves
raw SI, and if it had a Carleson embedding, the original would inherit it. -/
theorem negative_zero_coordinate_transfer {ι:Type u} {d:ℕ} (p:ℝ) (hp:0<p)
    (z:ι→Fin d→ℂ) (hSI:RawSimplyInterpolating p z)
    (hNC:¬AnalyticHardyCarleson p z):
    RawSimplyInterpolating p (fun i=>extendZeroNode (z i))∧¬AnalyticHardyCarleson p (fun i=>extendZeroNode (z i)):=by
  constructor
  · intro b hb
    obtain ⟨f,hf,hinterp⟩:=hSI b hb
    refine ⟨fun w=>f (Fin.tail w),⟨tail_analytic f hf.1,?_⟩,?_⟩
    · rw [hardy_power_integral_tail p hp f hf.1];exact hf.2
    · intro i
      rw [extendZeroNode_weight]; simpa [extendZeroNode] using hinterp i
  · rintro ⟨C,hC,H⟩
    apply hNC
    refine ⟨C,hC,?_⟩
    intro f hf
    have hF:HardyClass p (fun w:Fin (d+1)→ℂ=>f (Fin.tail w)):=⟨tail_analytic f hf.1,by
      rw [hardy_power_integral_tail p hp f hf.1];exact hf.2⟩
    have K:=H _ hF
    rw [hardy_power_integral_tail p hp f hf.1] at K
    simpa only [extendZeroNode_weight,tail_extendZeroNode] using K

/-- The actual negative example property, for a fixed index family. The
external paper is used only as the premise of the transfer theorem below. -/
def ExistsNegativeExample (ι:Type u) (d:ℕ) (p:ℝ):Prop:=
  ∃ z:ι→Fin d→ℂ,(∀ i,z i∈polydisc d 1)∧Function.Injective z∧
    RawSimplyInterpolating p z∧¬AnalyticHardyCarleson p z

theorem negative_example_propagates_dimension {ι:Type u} (p:ℝ) (hp:0<p) {d:ℕ}
    (H:ExistsNegativeExample ι d p):ExistsNegativeExample ι (d+1) p:=by
  obtain ⟨z,hz,hinj,hSI,hNC⟩:=H
  exact ⟨fun i=>extendZeroNode (z i),fun i=>extendZeroNode_mem _ (hz i),
    (extendZeroNode_injective d).comp hinj,negative_zero_coordinate_transfer p hp z hSI hNC⟩

theorem negative_example_all_d_ge_two {ι:Type u} (p:ℝ) (hp:0<p) (d:ℕ) (hd:2≤d)
    (H:ExistsNegativeExample ι 2 p):ExistsNegativeExample ι d p:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero=>exact H
  | succ k ih=>exact negative_example_propagates_dimension p hp ih

/-- Version 3 Remark following Proposition 5.1: the implication from the
external CD bidisc negative construction for 1≤r≤2 to every 0<p≤2, d≥2.
The premise is stated openly and is NOT an axiom or a proved construction. -/
theorem R466_subunit_remark_from_CD {ι:Type u} (p:ℝ) (hp:0<p) (hp2:p≤2) (d:ℕ) (hd:2≤d)
    (hCD:∀ r : ℝ, (1 : ℝ) ≤ r → r ≤ 2 → ExistsNegativeExample ι 2 r):
    ExistsNegativeExample ι d p:=by
  apply negative_example_all_d_ge_two p hp d hd
  by_cases h:p<1
  · obtain ⟨k,hk,hkp1,hkp2⟩:=subunit_integer_choice hp h
    obtain ⟨z,hz,hinj,hSI,hNC⟩:=hCD ((k:ℝ)*p) hkp1 hkp2
    exact ⟨z,hz,hinj,subunit_negative_power_transfer hp k hk z hz hSI hNC⟩
  · exact hCD p (le_of_not_gt h) hp2

end
end R466

end

/-! ## R466.ActualSeparateMeasurability -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Separate continuity on a finite product of a separable metric space. -/
def SeparateContinuous {X E:Type*} [TopologicalSpace X] [TopologicalSpace E] {d:ℕ}
    (f:(Fin d→X)→E):Prop:=∀ z j,Continuous (fun t:X=>f (Function.update z j t))

def nearDenseIndex (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (n:ℕ) (x:X):ℕ:=
  Nat.find ((denseRange_denseSeq X).exists_dist_lt x (show 0<(1:ℝ)/(n+1) by positivity))

theorem nearDenseIndex_dist (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (n:ℕ) (x:X):
    dist x (denseSeq X (nearDenseIndex X n x))<1/((n:ℝ)+1):=
  Nat.find_spec ((denseRange_denseSeq X).exists_dist_lt x (show 0<(1:ℝ)/(n+1) by positivity))

theorem nearDenseIndex_measurable (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (n:ℕ):Measurable (nearDenseIndex X n):=by
  apply measurable_to_countable
  intro x
  let m:=nearDenseIndex X n x
  have he:(nearDenseIndex X n) ⁻¹' {nearDenseIndex X n x}=
      {y:X|dist y (denseSeq X m)<1/((n:ℝ)+1)}∩
        ⋂ k:Fin m,{y:X|¬dist y (denseSeq X k.val)<1/((n:ℝ)+1)}:=by
    ext y
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_setOf_eq,mem_iInter]
    change nearDenseIndex X n y=m ↔ _
    unfold nearDenseIndex
    rw [Nat.find_eq_iff]
    exact and_congr_right (fun _=>⟨fun h k=>h k.val k.isLt,fun h k hk=>h ⟨k,hk⟩⟩)
  rw [he]
  exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.inter
    (MeasurableSet.iInter (fun k=>(isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.compl))

theorem nearDenseIndex_tendsto (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (x:X):
    Tendsto (fun n:ℕ=>denseSeq X (nearDenseIndex X n x)) atTop (nhds x):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg) (fun n=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact (nearDenseIndex_dist X n x).le

/-- True measurable limit of countably-valued first-coordinate approximations,
inductively. This avoids relying on an imported separate-continuity theorem. -/
theorem separateContinuous_measurable {X E:Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {d:ℕ} (f:(Fin d→X)→E) (hf:SeparateContinuous f):Measurable f:=by
  induction d with
  | zero=>
    obtain ⟨a⟩:=‹Nonempty X›
    convert (measurable_const (a:=f (fun _=>a))) using 1
    funext z
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih=>
    have hTail:Measurable (fun w:Fin (n+1)→X=>Fin.tail w):=measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.succ)
    have hSlice:∀ a:X,Measurable (fun y:Fin n→X=>f (Fin.cons a y)):=by
      intro a
      apply ih
      intro z j
      have H:=hf (Fin.cons a z) j.succ
      simpa only [Fin.cons_update] using H
    let g:ℕ→(Fin (n+1)→X)→E:=fun m w=>f (Fin.cons (denseSeq X (nearDenseIndex X m (w 0))) (Fin.tail w))
    have hg:∀ m,Measurable (g m):=by
      intro m A hA
      have hq:Measurable (fun w:Fin (n+1)→X=>nearDenseIndex X m (w 0)):=
        (nearDenseIndex_measurable X m).comp (measurable_pi_apply 0)
      have he:(g m) ⁻¹' A=⋃ k:ℕ,({w|nearDenseIndex X m (w 0)=k}∩
          {w|f (Fin.cons (denseSeq X k) (Fin.tail w))∈A}):=by
        ext w
        simp only [g,mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
        exact ⟨fun H=>⟨_,rfl,H⟩,fun ⟨k,hk,H⟩=>by rwa [hk]⟩
      rw [he]
      exact MeasurableSet.iUnion (fun k=>(hq (measurableSet_singleton k)).inter (((hSlice _).comp hTail) hA))
    apply measurable_of_tendsto_metrizable hg
    apply tendsto_pi_nhds.mpr
    intro w
    have Hhead:Continuous (fun a:X=>f (Fin.cons a (Fin.tail w))) :=by
      have HH:=hf w 0
      have he:∀ a:X,Function.update w 0 a=Fin.cons a (Fin.tail w):=by
        intro a
        funext j
        cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero,Fin.tail]
      simpa only [he] using HH
    have H:=Hhead.continuousAt.tendsto.comp (nearDenseIndex_tendsto X (w 0))
    simpa only [Function.comp_def,Fin.cons_self_tail,g] using H

/-- Separate harmonicity with the coordinatewise usual local mean-value
definition, requiring continuity only on each coordinate disk. -/
def SeparateDiskHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop:=
  ∀ z∈polydisc d 1,∀ j,
    ContinuousOn (fun w=>f (Function.update z j w)) (ball 0 1)∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).re)∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).im)

theorem separate_harmonic_radial_measurable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (R:HardyRadius):Measurable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)):=by
  apply separateContinuous_measurable
  intro ξ j
  have H:∀ a:Torus1,radialPoint R.val (Function.update ξ j a)=
      Function.update (radialPoint R.val ξ) j ((↑R.val:ℂ)*circlePoint a):=by
    intro a
    funext k
    by_cases hk:k=j
    · subst k
      simp [radialPoint]
    · simp [radialPoint,Function.update_of_ne hk]
  simp only [H]
  exact (hf (radialPoint R.val ξ) (radialPoint_mem _ R.2.1.le R.2.2 _) j).1.comp_continuous
    (continuous_const.mul circlePoint_continuous) (fun a=>by
      rw [mem_ball,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
      exact R.2.2)
end
end R466

end

/-! ## R466.ActualSeparatePoisson -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem separate_harmonic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (a:ℂ) (ha:‖a‖<1):SeparateDiskHarmonic (fun y:Fin n→ℂ=>f (Fin.cons a y)):=by
  intro z hz j
  have H:=hf (Fin.cons a z) (cons_mem_polydisc a ha z hz) j.succ
  simpa only [Fin.cons_update] using H

theorem separate_harmonic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    ContinuousOn (fun a:ℂ=>f (Fin.cons a x)) (ball 0 1) ∧
      DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).re) ∧
      DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).im):=by
  have H:=hf (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0
  have he:∀ a:ℂ,Function.update (Fin.cons (α:=fun _:Fin (n+1)=>ℂ) (0:ℂ) x) 0 a=
      Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x:=by
    intro a
    funext j
    cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero]
  simpa only [he] using H

theorem product_poisson_complex_integrable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (R:HardyRadius)
    (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    Integrable (fun ξ:Fin d→Torus1=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ))
      (torusMeasure d):=by
  let K:(Fin d→Torus1)→ℂ:=fun ξ=>∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ)
  have hK:Continuous K:=continuous_finsetProd _ (fun j _=>
    Complex.continuous_ofReal.comp ((poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j)))
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact hF.bdd_mul hK.aestronglyMeasurable (ae_of_all _ (fun x=>hC x trivial))

/-- Product Poisson formula with no joint-continuity premise. At radius R,
only genuine integrability of the complete product boundary is required.
Fubini supplies a.e. integrable slices for the induction. -/
theorem actual_separate_product_poisson {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (R:HardyRadius) (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    (∫ ξ:Fin d→Torus1,(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
    have hG:Integrable G (torusMeasure (n+1)):=product_poisson_complex_integrable f R hF w hw
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    unfold torusMeasure
    let e:=((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>Torus1) 0).symm)
    have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
    rw [←Hpres.integral_comp']
    have hFprod:Integrable (fun p:Torus1×(Fin n→Torus1)=>f (radialPoint R.val (Fin.cons p.1 p.2)))
        (volume.prod (torusMeasure n)):=by
      simpa only [Function.comp_apply,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,torusMeasure] using (Hpres.integrable_comp_emb e.measurableEmbedding).mpr hF
    have hGprod:Integrable (fun p:Torus1×(Fin n→Torus1)=>G (Fin.cons p.1 p.2))
        (volume.prod (torusMeasure n)):=by
      simpa only [Function.comp_apply,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,torusMeasure] using (Hpres.integrable_comp_emb e.measurableEmbedding).mpr hG
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    change (∫ x:Torus1×(Fin n→Torus1),G (Fin.cons x.1 x.2) ∂volume.prod (torusMeasure n))=f w
    rw [integral_prod _ hGprod]
    have hEqual:∀ᵐ a:Torus1 ∂volume,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      (↑(poissonKernel R.val (w 0) a):ℂ)*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (Fin.tail w)):=by
      filter_upwards [hFprod.prod_right_ae] with a haF
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1];exact R.2.2
      have haF':Integrable (fun y:Fin n→Torus1=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y)))
          (torusMeasure n):=by
        convert haF using 1
        funext y
        congr 1
        funext j
        cases j using Fin.cases <;> rfl
      have H:=ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (separate_harmonic_slice_tail f hf _ ha)
        haF' (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,(↑(poissonKernel R.val (w 0) a):ℂ)*
          ((∏ j:Fin n,(↑(poissonKernel R.val (w j.succ) (y j)):ℂ))*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul];exact congrArg (fun t=>(↑(poissonKernel R.val (w 0) a):ℂ)*t) H
    rw [integral_congr_ae hEqual]
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have H:=separate_harmonic_slice_head f hf (Fin.tail w) htail
    have Hcont:ContinuousOn (fun a=>f (Fin.cons a (Fin.tail w))) (closedBall 0 R.val):=
      H.1.mono (closedBall_subset_ball R.2.2)
    have Hmean:=actual_poisson_complex_harmonic R.val R.2.1
      (fun a=>f (Fin.cons a (Fin.tail w))) Hcont
      (H.2.1.mono R.2.2.le) (H.2.2.mono R.2.2.le) (w 0) (hw 0)
    rw [Fin.cons_self_tail] at Hmean
    exact Hmean

theorem separate_harmonic_radial_integrable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞) (R:HardyRadius):
    Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d):=by
  have hs0:0<s:=by linarith
  have H:(paperELpNorm (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d))^s≠∞:=by
    rw [←radial_norm_power_eq f s hs0 R]
    exact ne_top_of_le_ne_top hfinite (le_iSup
      (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^s) ∂torusMeasure d) R)
  have eNormFinite:paperELpNorm (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d)≠∞:=by
    intro he
    rw [he,ENNReal.top_rpow_of_pos hs0] at H
    exact H rfl
  have hm:MemLp (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d):=
    paperELpNorm_finite_memLp (ENNReal.ofReal_ne_zero_iff.mpr hs0)
      (separate_harmonic_radial_measurable f hf R).aestronglyMeasurable (lt_top_iff_ne_top.mpr eNormFinite)
  exact hm.integrable (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hs.le)
end
end R466

end

/-! ## R466.ActualHarmonicRegularity -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem poissonKernel_center_continuousAt (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    ContinuousAt (fun z:ℂ=>poissonKernel R z ξ) w:=by
  unfold poissonKernel cauchyKernel
  have H:ContinuousAt (fun z:ℂ=>(1-(z/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹) w:=
    (continuousAt_const.sub (continuousAt_id.div_const _ |>.mul continuousAt_const)).inv₀
      (cauchyKernel_den_ne_zero R hR w hw ξ)
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp H)).sub continuousAt_const

theorem poissonKernel_norm_bound_on_smaller (R:ℝ) (hR:0<R) (t:ℝ) (htR:t<R)
    (w:ℂ) (hw:‖w‖≤t) (ξ:Torus1):
    ‖(↑(poissonKernel R w ξ):ℂ)‖≤2*(1/(1-t/R))+1:=by
  have hP:=poissonKernel_nonneg R hR w (hw.trans_lt htR) ξ
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
  unfold poissonKernel
  have hK:=cauchyKernel_norm_bound R hR w t hw htR ξ
  linarith [Complex.re_le_norm (cauchyKernel R w ξ)]

theorem poisson_extension_continuous_on_smaller {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (R:HardyRadius) (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (t:ℝ) (htR:t<R.val):
    ContinuousOn (fun w:Fin d→ℂ=>∫ ξ:Fin d→Torus1,
      (∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)
      (closedPolydisc d t):=by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro seq w hseq
  let K:ℝ:=2*(1/(1-t/R.val))+1
  have hK:0≤K:=by
    unfold K
    have hp:0<1-t/R.val:=sub_pos.mpr ((div_lt_one R.2.1).mpr htR)
    positivity
  let F:(closedPolydisc d t)→(Fin d→Torus1)→ℂ:=fun v ξ=>
    (∏ j,(↑(poissonKernel R.val (v.val j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
  change Tendsto (fun n=>∫ ξ,F (seq n) ξ ∂torusMeasure d) atTop (nhds (∫ ξ,F w ξ ∂torusMeasure d))
  apply tendsto_integral_of_dominated_convergence (fun ξ=>K^d*‖f (radialPoint R.val ξ)‖)
  · intro n
    exact (product_poisson_complex_integrable f R hF (seq n).val (fun j=>((seq n).property j).trans_lt htR)).aestronglyMeasurable
  · exact hF.norm.const_mul _
  · intro n
    exact ae_of_all _ (fun ξ=>by
      unfold F
      rw [norm_mul,norm_prod]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _≤∏ j:Fin d,K:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>
          poissonKernel_norm_bound_on_smaller R.val R.2.1 t htR _ ((seq n).property j) _)
        _=_:=by simp)
  · exact ae_of_all _ (fun ξ=>by
      unfold F
      apply Tendsto.mul_const
      apply tendsto_finsetProd
      intro j hj
      have H:=((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp hseq
      have P:=((poissonKernel_center_continuousAt R.val R.2.1 (w.val j) ((w.property j).trans_lt htR) (ξ j)).tendsto.comp H)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp P)

theorem separate_harmonic_joint_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞):ContinuousOn f (polydisc d 1):=by
  intro w hw
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius w hw
  let r:ℝ:=(1+t)/2
  have hr:t<r:=by unfold r;linarith
  have hr1:r<1:=by unfold r;linarith
  let R:HardyRadius:=⟨(1+r)/2,by constructor<;>linarith⟩
  have hrR:r<R.val:=by change r<(1+r)/2;linarith
  have hF:=separate_harmonic_radial_integrable f hf s hs hfinite R
  have hcont:=poisson_extension_continuous_on_smaller f R hF r hrR
  have hfCont:ContinuousOn f (closedPolydisc d r):=hcont.congr
    (fun v hv=>(actual_separate_product_poisson f hf R hF v (fun j=>(hv j).trans_lt hrR)).symm)
  have hnhds:closedPolydisc d r∈nhds w:=mem_of_superset
    ((polydisc_isOpen d r).mem_nhds (fun j=>(ht j).trans_lt hr))
    (fun v hv j=>(hv j).le)
  exact (hfCont.continuousAt hnhds).continuousWithinAt

/-- A genuine finite-norm separately harmonic function is automatically
jointly continuous, so the paper's original class requires no extra
regularity hypothesis. -/
theorem separate_harmonic_finite_norm_is_polydiscHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:SeparateDiskHarmonic f) (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞):
    PolydiscHarmonic f:=
  ⟨separate_harmonic_joint_continuous f hf s hs hfinite,fun z hz j=>(hf z hz j).2⟩
end
end R466

end

/-! ## R466.ActualV5 -/

@[expose] public section
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- The Version 5 main geometric, analytic and harmonic conclusions. For the
harmonic Hardy class only actual separate disk mean-value harmonicity and the
finite radial norm are required; joint continuity is a proved consequence. -/
def HardyCarlesonConclusionsV5 {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Prop:=
  (∃ C:ℝ≥0∞,C≠∞∧∀ U:Set (Fin d→Torus1),IsOpen U→
    hardyAtomicMeasure z (actualTentSet U)≤C*torusMeasure d U) ∧
  (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f) ∧
  (∀ s:ℝ,1<s→∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,SeparateDiskHarmonic f→hardyPowerIntegral d s f≠∞→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f)

theorem conclusions_full_separate_harmonic {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ)
    (h:HardyCarlesonConclusions z):HardyCarlesonConclusionsV5 z:=by
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs
  obtain ⟨C,hC,H⟩:=h.2.2 s hs
  exact ⟨C,hC,fun f hf hfinite=>H f (separate_harmonic_finite_norm_is_polydiscHarmonic f hf s hs hfinite)⟩

/-- Version 5 Theorem 1.1: true finite/countable sequence of distinct nodes;
actual simple interpolation of all l^p data (not assumed bounded trace),
all open-set S(U) incl. zero coordinates, each analytic H^s s>0, each
separately harmonic h^s s>1, and true bounded onto trace at exponent p. -/
theorem R466_V5_theorem_1_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hSI:SimplyInterpolating (p:=p) z):
    HardyCarlesonConclusionsV5 z∧UniversallyInterpolating (p:=p) z:=by
  obtain ⟨H,hUI⟩:=R466_theorem_1_1 hd hp z hz hinj hSI
  exact ⟨conclusions_full_separate_harmonic z H,hUI⟩

/-- Version 5 Proposition 5.1, exact arbitrary positive-moment or fraction of
sign costs on all finite nonempty subsets. All geometric and embedding
conclusions follow, but infinite trace surjectivity is not asserted. -/
theorem R466_V5_proposition_5_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    HardyCarlesonConclusionsV5 z:=
  conclusions_full_separate_harmonic z (R466_proposition_5_1 hd hp z hz hinj hTests)

/-- Concrete full-circle witness: zero-coordinate nodes are retained in S(T^d)
under the exact Version 5 convention. -/
def fullCircleArc : CircleArc where
  carrier:=univ
  center:=0
  radius:=1
  radius_pos:=by norm_num
  measurable_carrier:=MeasurableSet.univ
  ball_subset:=subset_univ _
  subset_closedBall:=by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have H:=AddCircle.norm_le_half_period (p:=(1:ℝ)) (x:=x) (by norm_num)
    norm_num at H
    linarith

theorem actualTentSet_univ (d:ℕ):actualTentSet (d:=d) univ=polydisc d 1:=by
  ext w
  constructor
  · exact fun hw=>hw.1
  · intro hw
    exact ⟨hw,fun _=>fullCircleArc,subset_univ _,fun j=>Or.inl rfl⟩

end
end R466

end

/-! ## R466.ActualBergmanPolar -/

@[expose] public section
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Normalized product area will always be represented by actual planar Haar measure. -/
def bergmanMeasure (d:ℕ):Measure (Fin d→ℂ):=Measure.pi (fun _=>areaMeasure)

theorem disk_area_pos (x:ℂ) (r:ℝ) (hr:0<r):areaMeasure (closedBall x r)≠0:=by
  rw [area_volume x r hr.le]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)

theorem disk_area_fin (x:ℂ) (r:ℝ) (hr:0<r):areaMeasure (closedBall x r)≠∞:=by
  rw [area_volume x r hr.le]
  exact ENNReal.ofReal_ne_top

theorem torus_angular_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g:ℂ→E) (r:ℝ):
    (∫ t in Ioo (-Real.pi) Real.pi,g (circleMap 0 r t)) =
      (2*Real.pi) • (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)) := by
  let G:ℝ→E:=fun t=>g (circleMap 0 r t)
  have ha:(-Real.pi)≤Real.pi:=by linarith [Real.pi_pos]
  have hb:(-1/2:ℝ)≤(-1/2)+1:=by norm_num
  have H:=AddCircle.integral_preimage 1 (E:=E) (-1/2) (fun ξ:Torus1=>g ((↑r:ℂ)*circlePoint ξ))
  simp only [radial_circlePoint_coe] at H
  have H': (∫ t in (-1/2:ℝ)..(-1/2)+1,G (2*Real.pi*t)) =
      (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)):=by
    rw [intervalIntegral.integral_of_le hb]
    exact H
  rw [intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0)] at H'
  have he1:2*Real.pi*(-1/2) = -Real.pi:=by ring
  have he2:2*Real.pi*((-1/2)+1)=Real.pi:=by ring
  rw [he1,he2,intervalIntegral.integral_of_le ha] at H'
  rw [restrict_Ioo_eq_restrict_Ioc,←H',smul_smul,mul_inv_cancel₀ (by positivity : (2*Real.pi)≠0),one_smul]

/-- Actual disk polar integration, with normalized area and normalized angular Haar measure. -/
theorem disk_polar_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g:ℂ→E) (R:ℝ) (hR:0<R) (hg:ContinuousOn g (closedBall 0 R)):
    (∫ w in closedBall 0 R,g w ∂areaMeasure)=
      ∫ r in Ioo 0 R,(2*r) • (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ)) := by
  let F:ℂ→E:=(closedBall (0:ℂ) R).indicator g
  have h1:∫ w in closedBall (0:ℂ) R,g w ∂areaMeasure =
      (1/Real.pi) • (∫ w,F w ∂volume):=by
    rw [←integral_indicator measurableSet_closedBall,areaMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rw [h1,←Complex.integral_comp_polarCoord_symm F]
  change (1/Real.pi) • (∫ p in Complex.polarCoord.target,p.1 • F (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  have H:(∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • F (Complex.polarCoord.symm p))=
      ∫ p in Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,p.1 • g (circleMap 0 p.1 p.2):=by
    rw [←integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ←integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards with p
    have he:Complex.polarCoord.symm p =circleMap 0 p.1 p.2:=by
      rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
      push_cast
      ring
    by_cases hp:p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · have hp0:0<p.1:=hp.1
      rw [indicator_of_mem hp]
      by_cases h:p.1≤R
      · rw [indicator_of_mem (show p∈Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp.1,h⟩,hp.2⟩)]
        unfold F
        rw [indicator_of_mem (by
          change dist (Complex.polarCoord.symm p) 0≤R
          rw [dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hp0]
          exact h),he]
      · rw [indicator_of_notMem (show p∉Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from fun hh=>h hh.1.2)]
        unfold F
        rw [indicator_of_notMem (by
          intro H
          change dist (Complex.polarCoord.symm p) 0≤R at H
          rw [dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hp0] at H
          exact h H),smul_zero]
    · have hnp : p ∉ Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi :=
        fun h=>hp ⟨h.1.1,h.2⟩
      rw [indicator_of_notMem hp,indicator_of_notMem hnp]
  rw [H,Measure.volume_eq_prod,←Measure.prod_restrict]
  have hi:Integrable (fun p:ℝ×ℝ=>p.1 • g (circleMap 0 p.1 p.2))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set (t:=Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi)
    · apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      apply continuous_fst.continuousOn.smul
      apply hg.comp ?_ ?_
      · exact ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))) : Continuous
          (fun p:ℝ×ℝ=>(0:ℂ)+↑p.1*Complex.exp (↑p.2*I))).continuousOn
      · intro p hp
        simp only [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hp.1.1]
        exact hp.1.2
    · exact prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  rw [integral_prod _ hi,←integral_smul]
  rw [←restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  rw [integral_smul,torus_angular_integral,smul_smul,smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero] <;> ring
end
end R466

end
