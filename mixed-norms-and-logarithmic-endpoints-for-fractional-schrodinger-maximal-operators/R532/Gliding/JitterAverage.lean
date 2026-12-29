module
public import R532.Gliding.TestApprox
public import R532.Gliding.JitterPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideJitterAverage (f:ℝ→ℂ):ℂ:=8*(∫z in (-1/16:ℝ)..(1/16:ℝ),f z)

def glideJitterInterval:Set ℝ:=Set.Icc (-1/16:ℝ) (1/16)

theorem glideJitterAvg_const (c:ℂ):glideJitterAverage (fun _=>c)=c:=by
  unfold glideJitterAverage
  simp only [intervalIntegral.integral_const,Complex.real_smul]
  norm_num
  ring

theorem glideJitterAvg_norm_le {f:ℝ→ℂ}{C:ℝ}(h:∀z∈glideJitterInterval,‖f z‖≤C):
    ‖glideJitterAverage f‖≤C:=by
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1/16:ℝ)) (b:=1/16) (f:=f) (C:=C) ?_
  · unfold glideJitterAverage
    rw [norm_mul,show ‖(8:ℂ)‖=8 by norm_num]
    have hE:|(1/16:ℝ)-(-1/16)|=1/8:=by norm_num
    rw [hE] at H
    linarith
  · intro x hx
    apply h
    unfold glideJitterInterval
    rw [uIoc_of_le (by norm_num : (-1/16:ℝ)≤1/16)] at hx
    exact Ioc_subset_Icc_self hx

theorem glideJitterAvg_sub {f g:ℝ→ℂ}
    (hf:ContinuousOn f glideJitterInterval)(hg:ContinuousOn g glideJitterInterval):
    glideJitterAverage (fun z=>f z-g z)=glideJitterAverage f-glideJitterAverage g:=by
  have hf':IntervalIntegrable f volume (-1/16:ℝ) (1/16):=hf.intervalIntegrable_of_Icc (by norm_num)
  have hg':IntervalIntegrable g volume (-1/16:ℝ) (1/16):=hg.intervalIntegrable_of_Icc (by norm_num)
  unfold glideJitterAverage
  rw [intervalIntegral.integral_sub hf' hg',mul_sub]

theorem glideJitterAvg_const_mul (a:ℂ)(f:ℝ→ℂ):
    glideJitterAverage (fun z=>a*f z)=a*glideJitterAverage f:=by
  unfold glideJitterAverage
  rw [intervalIntegral.integral_const_mul];ring

theorem glideJitterAvg_sum {ι:Type*}(S:Finset ι)(f:ι→ℝ→ℂ)
    (hf:∀i∈S,ContinuousOn (f i) glideJitterInterval):
    glideJitterAverage (fun z=>∑i∈S,f i z)=∑i∈S,glideJitterAverage (f i):=by
  unfold glideJitterAverage
  rw [intervalIntegral.integral_finsetSum (fun i hi=>(hf i hi).intervalIntegrable_of_Icc (by norm_num)),Finset.mul_sum]

def glideJitterPhase (β y:ℝ)(l:ℤ)(z:ℝ):ℝ:=|y-(l:ℝ)-z| ^(-β)

theorem glideJitter_abs_pos {y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))(l:ℤ){z:ℝ}(hz:z∈glideJitterInterval):
    0 < |y-(l:ℝ)-z|:=by
  change z∈Set.Icc (-1/16:ℝ) (1/16) at hz
  by_cases h:l≤0
  · have h':(l:ℝ)≤0:=by exact_mod_cast h
    rw [abs_of_pos (by linarith [hy.1,hz.2] : 0<y-(l:ℝ)-z)]
    linarith [hy.1,hz.2]
  · have h':1≤(l:ℝ):=by exact_mod_cast (show 1≤l by omega)
    rw [abs_of_neg (by linarith [hy.2,hz.1] : y-(l:ℝ)-z<0)]
    linarith [hy.2,hz.1]

theorem glideJitterPhase_continuous {β y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))(l:ℤ):
    ContinuousOn (glideJitterPhase β y l) glideJitterInterval:=by
  unfold glideJitterPhase
  exact ((by fun_prop : Continuous (fun z:ℝ=>|y-(l:ℝ)-z|)).continuousOn.rpow_const
    (fun z hz=>Or.inl (glideJitter_abs_pos hy l hz).ne'))

def glideJitterOsc (β y:ℝ)(l:ℤ)(U:ℝ)(z:ℝ):ℂ:=
  actualPhaseExp (fun z=>U*glideJitterPhase β y l z) z

theorem glideJitterOsc_continuous {β y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))(l:ℤ)(U:ℝ):
    ContinuousOn (glideJitterOsc β y l U) glideJitterInterval:=
  actualPhaseExp_continuousOn (continuousOn_const.mul (glideJitterPhase_continuous hy l))

theorem glideJitterOsc_zero (β y:ℝ)(l:ℤ):
    glideJitterOsc β y l 0=fun _=>1:=by
  funext z;simp [glideJitterOsc,actualPhaseExp]

theorem glideJitterOsc_add (β y:ℝ)(l:ℤ)(U V z:ℝ):
    glideJitterOsc β y l U z*glideJitterOsc β y l V z=glideJitterOsc β y l (U+V) z:=by
  unfold glideJitterOsc actualPhaseExp
  rw [← Complex.exp_add]
  congr 1;push_cast;ring

theorem glideJitter_avg_osc {β y U G:ℝ}(hβ:0<β)(hG:0<G)(hU:G≤|U|)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4))(m:ℕ)(l:ℤ)(hl:|l|≤m):
    ‖glideJitterAverage (glideJitterOsc β y l U)‖≤32*((m:ℝ)+1)^(β+1)/(G*β):=by
  have hU0:U≠0:=abs_pos.mp (hG.trans_le hU)
  have H:=glideJitter_original hβ hU0 hy m l hl
  unfold glideJitterAverage glideJitterOsc actualPhaseExp glideJitterPhase
  rw [norm_mul,show ‖(8:ℂ)‖=8 by norm_num]
  calc
    _ ≤ 8*(4*((m:ℝ)+1)^(β+1)/(|U| *β)):=mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ 8*(4*((m:ℝ)+1)^(β+1)/(G*β)):=by gcongr
    _ = _:=by ring

def glideJitterTest (β y:ℝ)(l:ℤ)(U:ℝ)(z:ℝ):ℂ:=
  glideTestComplex (U*glideJitterPhase β y l z)

def glideJitterPoly (β y:ℝ)(l:ℤ)(U:ℝ)(m:ℕ)(z:ℝ):ℂ:=
  glideTestPoly m (U*glideJitterPhase β y l z)

theorem glideJitterTest_continuous {β y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))(l:ℤ)(U:ℝ):
    ContinuousOn (glideJitterTest β y l U) glideJitterInterval:=
  glideTestComplex_smooth.continuous.comp_continuousOn (continuousOn_const.mul (glideJitterPhase_continuous hy l))

theorem glideJitterPoly_eq (β y:ℝ)(l:ℤ)(U:ℝ)(m:ℕ)(z:ℝ):
    glideJitterPoly β y l U m z=∑k∈glideTimeFreqs m,glideTestCoeff k*glideJitterOsc β y l ((k:ℝ)*U) z:=by
  unfold glideJitterPoly glideTestPoly
  apply Finset.sum_congr rfl;intro k hk
  unfold glideJitterOsc actualPhaseExp
  congr 2;push_cast;ring

theorem glideJitterPoly_continuous {β y:ℝ}(hy:y∈Set.Icc (1/4:ℝ) (3/4))(l:ℤ)(U:ℝ)(m:ℕ):
    ContinuousOn (glideJitterPoly β y l U m) glideJitterInterval:=by
  simp_rw [show glideJitterPoly β y l U m=fun z=>∑k∈glideTimeFreqs m,glideTestCoeff k*glideJitterOsc β y l ((k:ℝ)*U) z from funext (glideJitterPoly_eq β y l U m)]
  exact continuousOn_finsetSum _ (fun k _=>continuousOn_const.mul (glideJitterOsc_continuous hy l _))

end
end R532
