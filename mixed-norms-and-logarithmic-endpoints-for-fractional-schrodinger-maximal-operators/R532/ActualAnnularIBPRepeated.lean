module
public import R532.ActualAnnularIBPJets

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology Interval
noncomputable section

/-- One true nonstationary integration by parts. The amplitude
vanishes at both endpoints and v is the actual inverse of the
normalized phase derivative. -/
theorem annular_ibp_once (U:Set ℝ)(hU:IsOpen U)(hI:Icc (-1:ℝ) 1⊆U)
    (φ:ℝ→ℝ)(A v:ℝ→ℂ)(d:ℝ)(hd:0<d)
    (hφ:ContDiffOn ℝ ∞ φ U)(hA:ContDiffOn ℝ ∞ A U)(hv:ContDiffOn ℝ ∞ v U)
    (hNZ:∀x∈U,v x*(↑(deriv φ x / d):ℂ)=1)(hA0:A (-1)=0)(hA1:A 1=0):
    d*‖∫x in (-1:ℝ)..1,A x*actualPhaseExp φ x‖=
      ‖∫x in (-1:ℝ)..1,deriv (fun y=>A y*v y) x*actualPhaseExp φ x‖:=by
  let V:=actualPhaseExp φ
  let Dv:=fun x=>(↑(deriv φ x):ℂ)*Complex.I*V x
  let W:=fun x=>A x*v x
  let dW:=deriv W
  have hW:ContDiffOn ℝ ∞ W U:=hA.mul hv
  have hDφ:ContDiffOn ℝ ∞ (deriv φ) U:=hφ.deriv_of_isOpen hU (by simp)
  have hDw:ContDiffOn ℝ ∞ dW U:=hW.deriv_of_isOpen hU (by simp)
  have hVC:ContinuousOn V (Icc (-1:ℝ) 1):=actualPhaseExp_continuousOn (hφ.continuousOn.mono hI)
  have hWc:ContinuousOn W (Icc (-1:ℝ) 1):=hW.continuousOn.mono hI
  have hdVc:ContinuousOn Dv (Icc (-1:ℝ) 1):=((Complex.continuous_ofReal.comp_continuousOn (hDφ.continuousOn.mono hI)).mul continuousOn_const).mul hVC
  have hdWc:ContinuousOn dW (Icc (-1:ℝ) 1):=hDw.continuousOn.mono hI
  have hDv(x:ℝ)(hx:x∈Icc (-1:ℝ) 1):HasDerivAt V (Dv x) x:=
    actualPhaseExp_hasDeriv ((hφ.differentiableOn (by simp) x (hI hx)).differentiableAt (hU.mem_nhds (hI hx))).hasDerivAt
  have hDW(x:ℝ)(hx:x∈Icc (-1:ℝ) 1):HasDerivAt W (dW x) x:=
    ((hW.differentiableOn (by simp) x (hI hx)).differentiableAt (hU.mem_nhds (hI hx))).hasDerivAt
  have H:∫x in (-1:ℝ)..1,W x*Dv x=W 1*V 1-W (-1)*V (-1)-∫x in (-1:ℝ)..1,dW x*V x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le (by norm_num: (-1:ℝ)≤1)] using hWc
    · simpa [uIcc_of_le (by norm_num: (-1:ℝ)≤1)] using hVC
    · rw[min_eq_left (by norm_num: (-1:ℝ)≤1),max_eq_right (by norm_num: (-1:ℝ)≤1)]
      exact fun x hx=>hDW x (Ioo_subset_Icc_self hx)
    · rw[min_eq_left (by norm_num: (-1:ℝ)≤1),max_eq_right (by norm_num: (-1:ℝ)≤1)]
      exact fun x hx=>hDv x (Ioo_subset_Icc_self hx)
    · exact hdWc.intervalIntegrable_of_Icc (by norm_num)
    · exact hdVc.intervalIntegrable_of_Icc (by norm_num)
  have hProduct:∀x∈Icc (-1:ℝ) 1,W x*Dv x=(d:ℂ)*Complex.I*(A x*V x):=by
    intro x hx
    have h:=hNZ x (hI hx)
    push_cast at h
    have hdC:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
    have H':v x*((deriv φ x:ℝ):ℂ)=(d:ℂ):=by
      rw[←mul_div_assoc] at h
      exact (div_eq_iff hdC).mp h |>.trans (one_mul _)
    unfold W Dv
    calc
      _=(v x*((deriv φ x:ℝ):ℂ))*Complex.I*(A x*V x):=by ring
      _=_:=by rw[H']
  have H':(∫x in (-1:ℝ)..1,W x*Dv x)=(d:ℂ)*Complex.I*(∫x in (-1:ℝ)..1,A x*V x):=by
    rw[←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x hx=>hProduct x (by simpa [uIcc_of_le (by norm_num: (-1:ℝ)≤1)] using hx))
  rw[H'] at H
  simp only[W,hA0,hA1,zero_mul,zero_sub,sub_zero] at H
  have Hn:=congrArg norm H
  rw[norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hd.le,norm_neg] at Hn
  exact Hn

/-- Actual N repeated IBP identities and the resulting finite uniform
bound, no assumed oscillatory-kernel conclusion. -/
theorem annular_nonstationary_bound (N:ℕ)(B C lam:ℝ)(hB:0≤B)(hC:0≤C)(hLam:0<lam):
    ∃M≥0,∀U:Set ℝ,IsOpen U→Icc (-1:ℝ) 1⊆U→
      ∀φ:ℝ→ℝ,ContDiffOn ℝ ∞ φ U→∀A:ℝ→ℂ,ContDiffOn ℝ ∞ A U→
      A=ᶠ[𝓝 (-1)] 0→A=ᶠ[𝓝 1] 0→
      (∀k≤N,∀x∈U,‖iteratedDeriv k A x‖≤B)→∀d>0,
      let p:=fun x=>(↑(deriv φ x/d):ℂ)
      (∀x∈U,lam≤‖p x‖)→(∀k≤N,∀x∈U,‖iteratedDeriv k p x‖≤C)→
      d^N*‖∫x in (-1:ℝ)..1,A x*actualPhaseExp φ x‖≤M:=by
  obtain ⟨C',hC',hRec⟩:=annularReciprocal_jets N C lam hC hLam
  refine ⟨2*B*((2:ℝ)^N*C')^N,by positivity,?_⟩
  intro U hU hI φ hφ A hA h0 h1 hAB d hd
  intro p hLow hP
  have hp:ContDiffOn ℝ ∞ p U:=Complex.ofRealCLM.contDiff.comp_contDiffOn ((hφ.deriv_of_isOpen hU (by simp)).div_const d)
  let v:=fun x=>(p x)⁻¹
  have hvb:∀k≤N,∀x∈U,‖iteratedDeriv k v x‖≤C':=hRec U hU p hp hLow hP
  have hNZ:∀x∈U,p x≠0:=fun x hx H=>by have H':=hLow x hx;rw[H,norm_zero] at H';linarith
  have hv:ContDiffOn ℝ ∞ v U:=hp.inv hNZ
  have hV:∀x∈U,v x*(↑(deriv φ x/d):ℂ)=1:=fun x hx=>inv_mul_cancel₀ (hNZ x hx)
  let I(n:ℕ):ℝ:=‖∫x in (-1:ℝ)..1,annularIBPAmp A v n x*actualPhaseExp φ x‖
  have Hstep:∀n,d*I n=I (n+1):=by
    intro n
    have hS:=annularIBPAmp_smooth A v U hU hA hv n
    have hZ0:=annularIBPAmp_zero_nhds A v n (-1) h0
    have hZ1:=annularIBPAmp_zero_nhds A v n 1 h1
    exact annular_ibp_once U hU hI φ _ v d hd hφ hS hv hV hZ0.eq_of_nhds hZ1.eq_of_nhds
  have hIt:∀n,d^n*I 0=I n:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>rw[pow_succ,mul_comm (d^n) d,mul_assoc,ih,Hstep]
  change d^N*I 0≤_
  rw[hIt]
  have hBnd:=annularIBPAmp_bound N B C' hB hC' U hU A v hA hv hAB hvb N 0 (by omega)
  have hPt:∀x∈Icc (-1:ℝ) 1,‖annularIBPAmp A v N x*actualPhaseExp φ x‖≤B*((2:ℝ)^N*C')^N:=by
    intro x hx
    rw[norm_mul,actualPhaseExp_norm,mul_one]
    simpa only[iteratedDeriv_zero] using hBnd x (hI hx)
  unfold I
  rw[intervalIntegral.integral_of_le (by norm_num: (-1:ℝ)≤1)]
  apply (norm_integral_le_integral_norm _).trans
  have hConv:ContinuousOn (fun x=>annularIBPAmp A v N x*actualPhaseExp φ x) (Icc (-1:ℝ) 1):=
    ((annularIBPAmp_smooth A v U hU hA hv N).continuousOn.mono hI).mul (actualPhaseExp_continuousOn (hφ.continuousOn.mono hI))
  have HB:=setIntegral_mono_on (hConv.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrableOn_const (by simp : volume (Ioc (-1:ℝ) 1) ≠ ⊤)) measurableSet_Ioc (fun x hx=>hPt x (Ioc_subset_Icc_self hx))
  refine HB.trans_eq ?_
  rw[setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num
  ring
end
end R532
