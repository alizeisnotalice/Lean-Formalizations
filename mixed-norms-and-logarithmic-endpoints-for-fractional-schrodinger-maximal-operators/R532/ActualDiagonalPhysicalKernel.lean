module
public import R532.ActualCrossingFiniteAdjoint
public import R532.ActualAnnularFractionalPhysical
public import R532.ActualFractionalAdjoint

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def diagonalPhysicalK (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(E:Set ℝ)(x ξ:ℝ):ℂ:=
  E.indicator (fun x=>χ (2*Real.pi*ξ/N)*
    actualPhaseExp (fun z=>x*z+T x*|z|^α) (2*Real.pi*ξ)) x

theorem diagonalPhysicalK_measurable (α N:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)
    (E:Set ℝ)(hE:MeasurableSet E):Measurable (uncurry (diagonalPhysicalK α N T χ E)):=by
  have H:Measurable (fun p:ℝ×ℝ=>χ (2*Real.pi*p.2/N)*actualPhaseExp
    (fun z=>p.1*z+T p.1*|z|^α) (2*Real.pi*p.2)):=by
      unfold actualPhaseExp
      fun_prop
  have hh:MeasurableSet ((fun p:ℝ×ℝ=>p.1) ⁻¹' E):=measurable_fst hE
  have he:uncurry (diagonalPhysicalK α N T χ E)=
    ((fun p:ℝ×ℝ=>p.1) ⁻¹' E).indicator (fun p:ℝ×ℝ=>χ (2*Real.pi*p.2/N)*actualPhaseExp
    (fun z=>p.1*z+T p.1*|z|^α) (2*Real.pi*p.2)):=by
      funext p
      by_cases hp:p.1∈E <;> simp [uncurry,diagonalPhysicalK,hp]
  rw [he]
  exact H.indicator hh

theorem diagonalPhysicalK_bound (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(E:Set ℝ){B:ℝ}(hB:0≤B)
    (hχ:∀ξ,‖χ ξ‖≤B)(x ξ:ℝ):‖diagonalPhysicalK α N T χ E x ξ‖≤B:=by
  by_cases hx:x∈E
  · rw [diagonalPhysicalK,indicator_of_mem hx,norm_mul,actualPhaseExp_norm,mul_one]
    exact hχ _
  · rw [diagonalPhysicalK,indicator_of_notMem hx,norm_zero]
    exact hB

theorem diagonalPhysicalK_offF {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)
    (hχ:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})(E:Set ℝ)(ξ:ℝ)(hξ:ξ∉Icc (-2*N) (2*N))(x:ℝ):
    diagonalPhysicalK α N T χ E x ξ=0:=by
  have hn:χ (2*Real.pi*ξ/N)=0:=by
    by_contra hn
    have H:|2*Real.pi*ξ/N|≤2:=(hχ (subset_closure (show _∈Function.support χ from hn))).2
    rw [abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg (show 0≤2*Real.pi by positivity)] at H
    have H':2*Real.pi*|ξ|≤2*N:=(div_le_iff₀ hN).mp H
    have H'':|ξ|≤2*N:=by
      have H0:|ξ|≤2*Real.pi*|ξ|:=by
        nlinarith only [mul_le_mul_of_nonneg_right (show 1≤2*Real.pi by linarith [Real.two_le_pi]) (abs_nonneg ξ)]
      exact H0.trans H'
    exact hξ ⟨by linarith [(abs_le.mp H'').1],(abs_le.mp H'').2⟩
  simp [diagonalPhysicalK,hn]

def diagonalPhysicalData {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B):
    ActualCrossingFiniteKernel where
  E:=E
  F:=Icc (-2*N) (2*N)
  hE:=hE
  hF:=measurableSet_Icc
  hEV:=hEV
  hFV:=measure_Icc_lt_top.ne
  k:=diagonalPhysicalK α N T χ E
  hk:=diagonalPhysicalK_measurable α N T hT χ hχ E hE
  B:=B
  hB:=hB
  bounded:=diagonalPhysicalK_bound α N T χ E hB hχB
  offE:=fun _x hx _ξ=>indicator_of_notMem hx _
  offF:=diagonalPhysicalK_offF hN α T χ hs E

theorem diagonalPhysicalData_schwartz_ae {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (g:SchwartzMap ℝ ℂ):
    let D:=diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB
    (D.physicalOperator (g.toLp 2 volume):ℝ→ℂ)=ᵐ[volume]
      E.indicator (fractionalAnnularPhysical α N T χ g):=by
  intro D
  filter_upwards [D.physicalOperator_ae (g.toLp 2 volume)] with x hx
  rw [hx,D.forward_integral,SchwartzMap.toLp_fourier_eq]
  have he:(∫ξ:ℝ,D.k x ξ*((𝓕 g).toLp 2 volume:ActualL2) ξ)=∫ξ:ℝ,D.k x ξ*(𝓕 g) ξ:=by
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 g) (by norm_num:(2:ℝ≥0∞)≠0) volume] with ξ hξ
    rw [hξ]
  rw [he]
  by_cases hxE:x∈E
  · rw [indicator_of_mem hxE]
    have H:(fun ξ:ℝ=>D.k x ξ*(𝓕 g) ξ)=fun η:ℝ=>
      ((2*Real.pi:ℝ):ℂ)*(χ (2*Real.pi*η/N)*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) (2*Real.pi*η)):=by
      funext ξ
      change diagonalPhysicalK α N T χ E x ξ*(𝓕 g) ξ=_
      rw[diagonalPhysicalK,indicator_of_mem hxE,physicalPhaseDensity,angularFourier_eq,SchwartzMap.fourier_coe,
        show 2*Real.pi*ξ/(2*Real.pi)=ξ by field_simp [Real.pi_ne_zero]]
      unfold actualPhaseExp fractionalPhase
      dsimp only[Prod.fst,Prod.snd]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      push_cast;ring
    rw[H,integral_const_mul]
    let F:=fun ξ=>χ (ξ/N)*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ
    change ((2*Real.pi:ℝ):ℂ)*(∫y,F (2*Real.pi*y))=_
    rw[Measure.integral_comp_mul_left F (2*Real.pi)]
    unfold fractionalAnnularPhysical angularEvolution actualPhaseEvolution
    rw[abs_of_pos (inv_pos.mpr Real.two_pi_pos),Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rfl
  · rw [indicator_of_notMem hxE]
    change ∫ξ:ℝ,diagonalPhysicalK α N T χ E x ξ*(𝓕 g) ξ=0
    simp [diagonalPhysicalK,hxE]

theorem diagonalPhysicalGram {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(x y:ℝ):
    let D:=diagonalPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB
    actualFiniteGramKernel (volume.restrict D.F) D.k x y=
      (Real.sqrt N:ℂ)*(if x∈E∧y∈E then actualFractionalTTstarKernel α N χ T x y else 0):=by
  intro D
  unfold actualFiniteGramKernel
  have hOff:∀ξ∉D.F,D.k x ξ*conj (D.k y ξ)=0:=fun ξ hξ=>by rw [D.offF ξ hξ x,zero_mul]
  rw [ActualCrossingFiniteKernel.integral_restrict_eq D.F D.hF _ hOff]
  by_cases hxy:x∈E∧y∈E
  · rw [ite_eq_left hxy]
    let a:=2*Real.pi/N
    have ha:0<a:=div_pos Real.two_pi_pos hN
    let G:=actualFractionalIntegrand α χ (N*(x-y)) (N^α*(T x-T y))
    have hEq:(fun ξ:ℝ=>D.k x ξ*conj (D.k y ξ))=fun ξ:ℝ=>G (a*ξ):=by
      funext ξ
      change diagonalPhysicalK α N T χ E x ξ*conj (diagonalPhysicalK α N T χ E y ξ)=_
      unfold diagonalPhysicalK
      rw [indicator_of_mem hxy.1,indicator_of_mem hxy.2]
      have h1:2*Real.pi*ξ/N=a*ξ:=by unfold a;ring
      have h2:2*Real.pi*ξ=N*(a*ξ):=by unfold a;field_simp [hN.ne']
      rw [h1]
      -- phase argument is actual physical angular frequency; rescale its absolute power.
      unfold G actualFractionalIntegrand actualCutoffSquare actualPhaseExp
      rw [map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
      dsimp only
      have hPow:|2*Real.pi*ξ|^α=N^α*|a*ξ|^α:=by
        rw [h2,abs_mul,abs_of_pos hN,Real.mul_rpow hN.le (abs_nonneg _)]
      rw [hPow,h2]
      have he:Complex.exp (↑(x*(N*(a*ξ))+T x*(N^α*|a*ξ|^α))*Complex.I)*
        Complex.exp (↑(y*(N*(a*ξ))+T y*(N^α*|a*ξ|^α))*(-Complex.I))=
          Complex.exp (↑(N*(x-y)*(a*ξ)+N^α*(T x-T y)*|a*ξ|^α)*Complex.I):=by
        rw [←Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        _=χ (a*ξ)*conj (χ (a*ξ))*
          (Complex.exp (↑(x*(N*(a*ξ))+T x*(N^α*|a*ξ|^α))*Complex.I)*
            Complex.exp (↑(y*(N*(a*ξ))+T y*(N^α*|a*ξ|^α))*(-Complex.I))):=by ring
        _=_:=by rw [he]
    rw [hEq]
    rw [Measure.integral_comp_mul_left G a,abs_of_pos (inv_pos.mpr ha),Complex.real_smul,actualFractionalTTstarKernel]
    change ((a⁻¹:ℝ):ℂ)*(∫ξ,G ξ)=_
    unfold a
    rw [←mul_assoc,←Complex.ofReal_mul,show Real.sqrt N*(Real.sqrt N/(2*Real.pi))=N/(2*Real.pi) by rw [←mul_div_assoc,Real.mul_self_sqrt hN.le]]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hN.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  · rw [ite_eq_right hxy,mul_zero]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro ξ
    change D.k x ξ*conj (D.k y ξ)=0
    by_cases hx:x∈E
    · have hy:y∉E:=fun hy=>hxy ⟨hx,hy⟩
      rw [D.offE y hy ξ,map_zero,mul_zero]
    · rw [D.offE x hx ξ,zero_mul]

end
end R532
