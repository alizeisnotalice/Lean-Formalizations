module
public import R532.ActualFocusingHighSum

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def ActualFocusingMass (α p q₁:ℝ):Prop:=
  ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
    (∀x∈E,|T x|≤1)→∀g:SchwartzMap ℝ ℂ,
    (∫x in E,‖actualPhysicalAnnularOperator α N T actualFocusingCutoff g x‖)≤
      J*N^(1/p-1/q₁)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q₁)*(∫y,‖g y‖^p)^(1/p)

theorem actualFocusingCutoff_band:FractionalAnnularSupport actualFocusingCutoff:=by
  intro ξ hξ
  by_contra h
  exact hξ (actualFocusingCutoff_support (subset_closure h))

theorem actualFocusing_mass_small {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ActualFocusingMass α p (2*p/(p-1)):=actual_physical_annular_mass α p (2*p/(p-1)) hα hα1
      (Or.inl ⟨hp.le,hp3,rfl⟩) actualFocusingCutoff actualFocusingCutoff_smooth actualFocusingCutoff_band

theorem actualFocusing_mass_cubic {α q₁:ℝ}(hα:0<α)(hα1:α<1)(hq₁:3<q₁):
    ActualFocusingMass α 3 q₁:=actual_physical_annular_mass α 3 q₁ hα hα1 (Or.inr ⟨rfl,hq₁⟩)
      actualFocusingCutoff actualFocusingCutoff_smooth actualFocusingCutoff_band

theorem actualFocusingSchwartz_power (g:SchwartzMap ℝ ℂ){p:ℝ}(hp:0<p):
    (∫⁻x,‖g x‖ₑ^p)=ENNReal.ofReal (∫x,‖g x‖^p):=by
  have hM:=g.memLp (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp) volume
  have hI:Integrable (fun x=>‖g x‖^p):=by
    have H:=hM.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le,memLp_one_iff_integrable] using H
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _)]
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem actualFocusingSup_real {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p):
    ∃J≥0,∀N≥1,∀T:ℝ→ℝ,(∀x,|T x|≤1)→∀(g:SchwartzMap ℝ ℂ)(x:ℝ),
      ‖actualPhysicalAnnularOperator α N T actualFocusingCutoff g x‖≤
        J*N^(1/p)*(N^α)^(1/2-1/p)*(∫y,‖g y‖^p)^(1/p):=by
  obtain ⟨J,hJ,H⟩:=actualFocusing_annular_sup hα hα1 hp
  refine ⟨J.toReal,ENNReal.toReal_nonneg,?_⟩
  intro N hN T ht g x
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hP:0≤∫y,‖g y‖^p:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have H':=H N hN T ht g x
  rw [actualFocusingSchwartz_power g (by linarith:0<p),←ENNReal.ofReal_toReal hJ,
    ENNReal.ofReal_rpow_of_nonneg hP (by positivity),←ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ←ENNReal.ofReal_mul (by positivity),←ofReal_norm] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H' |>.trans_eq (by ring)

theorem actualFocusingOrder_scale {α p q N:ℝ}(hN:0<N):
    N^(-(actualFocusingOrder α p q))*N^(1/p)*(N^α)^(1/2-1/p)=N^(1/q):=by
  rw [←Real.rpow_mul hN.le,←Real.rpow_add hN,←Real.rpow_add hN]
  unfold actualFocusingOrder
  congr 1
  ring

theorem actualFocusingOrder_mass_scale {α p q q₁ N:ℝ}(hN:0<N):
    N^(-(actualFocusingOrder α p q))*N^(1/p-1/q₁)*(N^α)^(1/2-1/p)=N^(1/q-1/q₁):=by
  rw [←Real.rpow_mul hN.le,←Real.rpow_add hN,←Real.rpow_add hN]
  unfold actualFocusingOrder
  congr 1
  ring

theorem actualFocusing_finite_strong_of_mass {α p q q₁:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q)(hA:ActualFocusingMass α p q₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀(I:Finset ℕ)(g:ℕ→SchwartzMap ℝ ℂ),
      (∫⁻x,‖actualFocusingFiniteSum I α (actualFocusingOrder α p q) T g x‖ₑ^q)≤
        K*(∑j:I,∫⁻y,‖g j.val y‖ₑ^p)^(q/p):=by
  obtain ⟨D,hD,HD⟩:=hA
  obtain ⟨C,hC,HC⟩:=actualFocusingSup_real hα hα1 hp
  obtain ⟨K,hK,HK⟩:=actualFocusing_rank_strong (by linarith:1<p) hpq hq₁ hqq
  let A:=max 1 (max C D)
  have hA0:0<A:=zero_lt_one.trans_le (le_max_left _ _)
  have hp0:0<p:=by linarith
  have hq0:0<q:=hp0.trans_le hpq
  refine ⟨K*(ENNReal.ofReal A)^q,ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),?_⟩
  intro T hT ht I g
  let s:=actualFocusingOrder α p q
  let F:ℕ→ℝ→ℂ:=fun j x=>((((2:ℝ)^j)^(-s)):ℝ)•actualPhysicalAnnularOperator α ((2:ℝ)^j) T actualFocusingCutoff (g j) x
  let b:ℕ→ℝ:=fun j=>A*(∫y,‖g j y‖^p)^(1/p)
  have hB(j:ℕ):0≤b j:=mul_nonneg hA0.le (Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) _)
  have hFm(j:ℕ):Measurable (F j):=by
    unfold F
    simp_rw [actualPhysicalAnnularOperator_eq]
    exact (fractionalPhysical_measurable α ((2:ℝ)^j) (by positivity) T hT actualFocusingCutoff
      actualFocusingCutoff_smooth.continuous.measurable (g j)).const_smul (((2:ℝ)^j)^(-s))
  have hSup(j:ℕ)(x:ℝ):‖F j x‖≤(2:ℝ)^((j:ℝ)/q)*b j:=by
    let N:ℝ:=2^j
    have hN:0<N:=by dsimp[N];positivity
    have hN₁:1≤N:=one_le_pow₀ (by norm_num)
    have H:=HC N hN₁ T ht (g j) x
    have hCi:C≤A:=(le_max_left _ _).trans (le_max_right _ _)
    have hP:0≤(∫y,‖g j y‖^p)^(1/p):=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) _
    change ‖(N^(-s):ℝ)•actualPhysicalAnnularOperator α N T actualFocusingCutoff (g j) x‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _)]
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hN.le _)).trans ?_
    calc
      _=C*(N^(-s)*N^(1/p)*(N^α)^(1/2-1/p))*((∫y,‖g j y‖^p)^(1/p)):=by ring
      _≤A*N^(1/q)*(∫y,‖g j y‖^p)^(1/p):=by
        rw [actualFocusingOrder_scale hN]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hN.le _)) hP
      _=_:=by unfold N b;rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ))];ring
  have hMass(j:ℕ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤):
      (∫x in E,‖F j x‖)≤((2:ℝ)^((j:ℝ)*(1/q-1/q₁))*b j)*(volume.real E)^(1-1/q₁):=by
    let N:ℝ:=2^j
    have hN:0<N:=by dsimp[N];positivity
    have H:=HD E hE hEV T hT N (one_le_pow₀ (by norm_num)) (fun x _=>ht x) (g j)
    have hDi:D≤A:=(le_max_right _ _).trans (le_max_right _ _)
    have he:(fun x=>‖F j x‖)=(fun x=>N^(-s)*‖actualPhysicalAnnularOperator α N T actualFocusingCutoff (g j) x‖):=by
      funext x;unfold F;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _)]
    rw [he,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hN.le _)).trans ?_
    calc
      _=D*(N^(-s)*N^(1/p-1/q₁)*(N^α)^(1/2-1/p))*((∫y,‖g j y‖^p)^(1/p))*(volume.real E)^(1-1/q₁):=by ring
      _≤A*N^(1/q-1/q₁)*(∫y,‖g j y‖^p)^(1/p)*(volume.real E)^(1-1/q₁):=by
        rw [actualFocusingOrder_mass_scale hN]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDi (Real.rpow_nonneg hN.le _)) (by positivity)) (by positivity)
      _=_:=by unfold N b;rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ))];ring
  have H:=HK I F hFm b hB hSup hMass
  have he(x:ℝ):actualFocusingFiniteSum I α s T g x=∑j∈I,F j x:=by
    unfold actualFocusingFiniteSum
    change (∑j∈I.attach,F j.val x)=_
    rw [Finset.sum_attach I (fun j=>F j x)]
  change (∫⁻x,‖actualFocusingFiniteSum I α s T g x‖ₑ^q)≤_
  simp_rw [he]
  refine H.trans_eq ?_
  have hPow(j:ℕ):(ENNReal.ofReal (b j))^p=(ENNReal.ofReal A)^p*(∫⁻y,‖g j y‖ₑ^p):=by
    unfold b
    have hI:0≤(∫y,‖g j y‖^p):=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.ofReal_mul hA0.le,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI _) hp0.le,←Real.rpow_mul hI,
      show (1/p)*p=1 by field_simp [hp0.ne'],Real.rpow_one,actualFocusingSchwartz_power (g j) hp0]
  simp_rw [hPow]
  rw [←Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(q/p)=q by field_simp [hp0.ne'],←mul_assoc]
  congr 2
  exact (Finset.sum_attach I (fun j=>∫⁻y,‖g j y‖ₑ^p)).symm

end
end R532
