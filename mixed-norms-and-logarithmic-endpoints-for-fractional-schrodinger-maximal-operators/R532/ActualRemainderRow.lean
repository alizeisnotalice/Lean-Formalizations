module
public import R532.ActualRowIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def actualRemainderRow (N rho x y:ℝ):ℝ:=Real.sqrt N*(1+N*|y-x|)^(-(1+rho):ℝ)

theorem actualRemainderRow_measurable (N rho x:ℝ):Measurable (actualRemainderRow N rho x):=by
  unfold actualRemainderRow
  fun_prop

theorem actualRemainderRow_nonneg {N rho x y:ℝ}(hN:0<N):0≤actualRemainderRow N rho x y:=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem actualRemainderRow_le {N rho x y:ℝ}(hN:0<N)(hρ:0<rho):actualRemainderRow N rho x y≤Real.sqrt N:=by
  unfold actualRemainderRow
  conv_rhs=>rw[←mul_one (Real.sqrt N)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonneg hN.le (abs_nonneg (y-x))]) (by linarith)

theorem actualRemainderRow_tail {N rho x t:ℝ}(hN:0<N)(hρ:0<rho)(ht:0<t):
    volume {y|t<actualRemainderRow N rho x y}≤
      ENNReal.ofReal (2/N*(Real.sqrt N)^((1+rho)⁻¹)*t^(-(1+rho)⁻¹:ℝ)):=by
  let k:ℝ:=1+rho
  let e:ℝ:=k⁻¹
  let b:=Real.sqrt N
  have hk:0<k:=by dsimp[k];linarith
  have he:0<e:=inv_pos.mpr hk
  have hb:0<b:=Real.sqrt_pos.2 hN
  have hSub:{y|t<actualRemainderRow N rho x y}⊆closedBall x ((b/t)^e/N):=by
    intro y hy
    let u:=1+N*|y-x|
    have hu:0<u:=by dsimp[u];nlinarith [mul_nonneg hN.le (abs_nonneg (y-x))]
    have hup:0<u^k:=Real.rpow_pos_of_pos hu _
    change t<b*u^(-k) at hy
    rw[Real.rpow_neg hu.le,←div_eq_mul_inv] at hy
    have hm: t*u^k≤b:=((lt_div_iff₀ hup).1 hy).le
    have hle:u^k≤b/t:=(le_div_iff₀ ht).2 (by simpa only[mul_comm] using hm)
    have hPow:=Real.rpow_le_rpow hup.le hle he.le
    rw[←Real.rpow_mul hu.le,show k*e=1 by dsimp[e];exact mul_inv_cancel₀ hk.ne',Real.rpow_one] at hPow
    rw[mem_closedBall,Real.dist_eq]
    apply (le_div_iff₀ hN).2
    dsimp[u] at hPow
    nlinarith
  refine (measure_mono hSub).trans_eq ?_
  rw[Real.volume_closedBall,Real.div_rpow hb.le ht.le,div_eq_mul_inv (b^e) (t^e),←Real.rpow_neg ht.le]
  congr 1
  change 2*(b^e*t^(-e)/N)=2/N*b^e*t^(-e)
  ring

theorem actualRemainderRow_full_bound {N rho:ℝ}(hN:0<N)(hρ:0<rho)(x:ℝ):
    (∫⁻ y,ENNReal.ofReal (actualRemainderRow N rho x y))≤
      ENNReal.ofReal (2/(1-(1+rho)⁻¹)*(Real.sqrt N)⁻¹):=by
  let k:=1+rho
  let e:ℝ:=k⁻¹
  let b:=Real.sqrt N
  have hk:1<k:=by dsimp[k];linarith
  have he:0<e:=inv_pos.mpr (zero_lt_one.trans hk)
  have he1:e<1:=(inv_lt_one₀ (zero_lt_one.trans hk)).2 hk
  have hb:0<b:=Real.sqrt_pos.2 hN
  let d:=fun t:ℝ=>volume {y|t<actualRemainderRow N rho x y}
  have hEq:(∫⁻ y,ENNReal.ofReal (actualRemainderRow N rho x y))=∫⁻ t in Ioi 0,d t:=
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ (fun _=>actualRemainderRow_nonneg hN)) (actualRemainderRow_measurable N rho x).aemeasurable
  have hZero:∀t∈Ioi b,d t=0:=by
    intro t ht
    have hEmp:{y|t<actualRemainderRow N rho x y}=∅:=by
      apply eq_empty_iff_forall_notMem.2;intro y hy
      exact (not_lt_of_ge ((actualRemainderRow_le (x:=x) (y:=y) hN hρ).trans ht.le)) hy
    change volume {y|t<actualRemainderRow N rho x y}=0
    rw[hEmp,measure_empty]
  have hSplit:Ioi (0:ℝ)=Ioc 0 b∪Ioi b:=by
    ext t; simp only[mem_Ioi,mem_union,mem_Ioc];constructor
    · intro ht; by_cases h:t≤b
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h,_⟩|h);exact h;exact hb.trans h
  have hDisj:Disjoint (Ioc (0:ℝ) b) (Ioi b):=by
    rw[Set.disjoint_left];intro t ht ht';exact (not_lt_of_ge ht.2) ht'
  have hTail:(∫⁻t in Ioi b,d t)=0:=by
    calc
      _=∫⁻t in Ioi b,(0:ℝ≥0∞):=setLIntegral_congr_fun measurableSet_Ioi hZero
      _=0:=by simp
  have hI:IntegrableOn (fun t:ℝ=>2/N*b^e*t^(-e)) (Ioc 0 b):=by
    apply Integrable.const_mul
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hNN:∀ᵐ t ∂volume.restrict (Ioc 0 b),0≤2/N*b^e*t^(-e):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
  rw[hEq,hSplit,lintegral_union measurableSet_Ioi hDisj,hTail,add_zero]
  calc
    _≤∫⁻ t in Ioc (0:ℝ) b,ENNReal.ofReal (2/N*b^e*t^(-e)):=
      setLIntegral_mono' measurableSet_Ioc (fun t ht=>actualRemainderRow_tail hN hρ ht.1)
    _=ENNReal.ofReal (∫ t in Ioc (0:ℝ) b,2/N*b^e*t^(-e)):=(ofReal_integral_eq_lintegral_ofReal hI hNN).symm
    _=ENNReal.ofReal (2/(1-e)*b⁻¹):=by
      rw[integral_const_mul,←intervalIntegral.integral_of_le hb.le,integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : -e+1≠0),sub_zero]
      congr 1
      have hH:b^e*b^(-e+1)=b:=by rw[←Real.rpow_add hb,show e+(-e+1)=1 by ring,Real.rpow_one]
      have hQ:b^2=N:=Real.sq_sqrt hN.le
      rw[show 2/N*b^e*(b^(-e+1)/(-e+1))=2/N*(b^e*b^(-e+1))/(1-e) by ring,hH]
      field_simp[hb.ne',hN.ne',show 1-e≠0 by linarith]
      nlinarith

theorem actualRemainderRow_bound {N rho L:ℝ}(hN:0<N)(hρ:0<rho)(hL:0≤L)
    (x:ℝ)(A:Set ℝ)(hA:MeasurableSet A)(hV:volume A≤ENNReal.ofReal L):
    (∫⁻y in A,ENNReal.ofReal (actualRemainderRow N rho x y))≤
      min (ENNReal.ofReal (Real.sqrt N*L)) (ENNReal.ofReal (2/(1-(1+rho)⁻¹)*(Real.sqrt N)⁻¹)):=by
  apply le_min
  · calc
      _≤∫⁻y in A,ENNReal.ofReal (Real.sqrt N):=lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (actualRemainderRow_le hN hρ))
      _≤ENNReal.ofReal (Real.sqrt N)*ENNReal.ofReal L:=by rw[setLIntegral_const];exact mul_le_mul_right hV _
      _=_:= (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  · exact (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans (actualRemainderRow_full_bound hN hρ x)

end
end R532
