module
public import R532.ActualKernelTruncatedHigh

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualTruncatedLow_cosine {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ){S:ℝ}(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0):
    ∃C:ℝ,0<C∧∀M≥1,∀t:ℝ,|t| ≤1→∀r≥1,
      ‖∫x in (0:ℝ)..4,(actualTruncation χ M x:ℂ)*actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)‖≤C*r^(-1-α):=by
  obtain ⟨Q,hQ,hQB⟩:=actualTruncation_derivative_bounds χ hχ hS hχS
  obtain ⟨A,hA,hAB⟩:=actualFarLow_compact_bounds s γ κ τ
  obtain ⟨B,hB,hBB⟩:=actualFarLowWave_derivative_bounds hα hα1 s γ κ τ
  let P:=Q*(16*A+9*B)
  have hP:0<P:=by dsimp[P];positivity
  refine ⟨P*(1/α+1+1/(1-α)),by positivity,fun M hM t ht r hr=>?_⟩
  let f:=actualTruncation χ M
  let g:=actualFarLowWave α s γ κ τ t
  let d:=actualFarLowWaveD α s γ κ τ t
  let dd:=actualFarLowWaveDD α s γ κ τ t
  let G:=fun x:ℝ=>(f x:ℂ)*g x
  let DG:=fun x:ℝ=>((deriv f x:ℝ):ℂ)*g x+(f x:ℂ)*d x
  let DDG:=fun x:ℝ=>((deriv (deriv f) x:ℝ):ℂ)*g x+2*((deriv f x:ℝ):ℂ)*d x+(f x:ℂ)*dd x
  have hf:ContDiff ℝ ∞ f:=actualTruncation_smooth χ hχ M
  have hdf:ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp hf).2
  have hddf:ContDiff ℝ ∞ (deriv (deriv f)):=(contDiff_infty_iff_deriv.mp hdf).2
  have hg:Continuous g:=actualFarLowWave_continuous hα s γ κ τ t
  have hG:Continuous G:=(Complex.continuous_ofReal.comp hf.continuous).mul hg
  have hDG(x:ℝ)(hx:0<x):HasDerivAt G (DG x) x:=
    ((hf.differentiable (by simp) x).hasDerivAt.ofReal_comp).mul (actualFarLowWave_hasDeriv α s γ κ τ t hx)
  have hDDG(x:ℝ)(hx:0<x):HasDerivAt DG (DDG x) x:=by
    have H:=((hdf.differentiable (by simp) x).hasDerivAt.ofReal_comp.mul (actualFarLowWave_hasDeriv α s γ κ τ t hx)).add
      ((hf.differentiable (by simp) x).hasDerivAt.ofReal_comp.mul (actualFarLowWaveD_hasDeriv α s γ κ τ t hx))
    convert H using 1
    ring
  have hCont(a:ℝ)(ha:0<a):ContinuousOn DDG (Icc a 4):=
    (((Complex.continuous_ofReal.comp hddf.continuous).continuousOn.mul hg.continuousOn).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp hdf.continuous).continuousOn).mul
        (actualFarLowWaveD_continuousOn α s γ κ τ t ha))).add
      ((Complex.continuous_ofReal.comp hf.continuous).continuousOn.mul (actualFarLowWaveDD_continuousOn α s γ κ τ t ha))
  have hBound(x:ℝ)(hx:0<x)(hx4:x≤4):
      ‖DG x‖≤P*x^(α-1) ∧ ‖DDG x‖≤P*x^(α-2):=by
    have H:=hQB M hM x
    have H':=hBB t ht x hx hx4
    have hgA:‖g x‖≤A:=by
      unfold g actualFarLowWave
      rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact (hAB x ⟨hx.le,hx4⟩).1
    have hP1:1≤4*x^(α-1):=by
      have H:x^(1-α)≤4:=(Real.rpow_le_rpow hx.le hx4 (sub_nonneg.mpr hα1.le)).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (show 1-α≤1 by linarith))
      rw [show α-1= -(1-α) by ring,Real.rpow_neg hx.le,←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by simpa using H)
    have hP2:1≤16*x^(α-2):=by
      have H:x^(2-α)≤16:=(Real.rpow_le_rpow hx.le hx4 (by linarith)).trans (by
        have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (show 2-α≤2 by linarith)
        rw [Real.rpow_two] at H
        norm_num at H ⊢
        exact H)
      rw [show α-2= -(2-α) by ring,Real.rpow_neg hx.le,←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by simpa using H)
    have hP3:x^(α-1)≤4*x^(α-2):=by
      rw [show α-1=(α-2)+1 by ring,Real.rpow_add hx,Real.rpow_one]
      simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left hx4 (Real.rpow_nonneg hx.le (α-2))
    have hfQ:|f x|≤Q:=H.1
    have hdfQ:|deriv f x|≤Q:=H.2.1
    have hddfQ:|deriv (deriv f) x|≤Q:=H.2.2.1
    have hdB:‖d x‖≤B*x^(α-1):=H'.1
    have hddB:‖dd x‖≤B*x^(α-2):=H'.2
    constructor
    · unfold DG
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _≤Q*A+Q*(B*x^(α-1)):=add_le_add (mul_le_mul hdfQ hgA (norm_nonneg _) hQ.le)
          (mul_le_mul hfQ hdB (norm_nonneg _) hQ.le)
        _≤_:=by
          have H1:=mul_le_mul_of_nonneg_left hP1 (mul_nonneg hQ.le hA.le)
          have H2:=mul_nonneg (mul_nonneg hQ.le hA.le) (Real.rpow_nonneg hx.le (α-1))
          have H3:=mul_nonneg (mul_nonneg hQ.le hB.le) (Real.rpow_nonneg hx.le (α-1))
          dsimp[P]
          nlinarith only [H1,H2,H3]
    · unfold DDG
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
      calc
        _≤Q*A+2*Q*(B*x^(α-1))+Q*(B*x^(α-2)):=
          add_le_add (add_le_add (mul_le_mul hddfQ hgA (norm_nonneg _) hQ.le)
            (mul_le_mul (mul_le_mul_of_nonneg_left hdfQ (by norm_num)) hdB (norm_nonneg _) (by positivity)))
            (mul_le_mul hfQ hddB (norm_nonneg _) hQ.le)
        _≤_:=by
          have H1:=mul_le_mul_of_nonneg_left hP2 (mul_nonneg hQ.le hA.le)
          have H2:=mul_le_mul_of_nonneg_left hP3 (mul_nonneg hQ.le hB.le)
          dsimp[P]
          nlinarith only [H1,H2]
  have hz:=actualFarLowWave_zero_jet α s γ κ τ t
  exact actualFarCosine_bound hα hα1 hP hr G DG DDG hG hDG hDDG hCont hBound
    (by simp [G,g,hz.1]) (by simp [DG,g,d,hz.1,hz.2])

end
end R532
