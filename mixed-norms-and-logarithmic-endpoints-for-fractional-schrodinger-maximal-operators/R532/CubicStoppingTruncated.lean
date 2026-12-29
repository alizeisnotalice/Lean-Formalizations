module
public import R532.CubicStoppingTruncatedTable
public import R532.CubicStoppingDivergence

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Topology Classical ENNReal SchwartzMap FourierTransform
noncomputable section
set_option maxHeartbeats 5000000

theorem actual_cubic_endpoint_truncated_rate {α a B η:ℝ}(hα:0<α)(hα1:α<1)(ha:0<a)(hB:1≤B)(hη:0<η):
    ∃c>0,∃C>0,∀ᶠ M:ℝ in atTop,∃f:GlideSchwartz,∃T:Finset ℚ,∃E:Set ℝ,
      glideReal f ∧ MeasurableSet E ∧
      ‖(cubicPhysicalWeight α 0 0 f).toLp 2‖≤C ∧
      ‖(cubicPhysicalWeight α 0 0 f).toLp ⊤‖≤C ∧
      (∀ξ:ℝ,M≤|2*Real.pi*ξ|→(𝓕 f) ξ=0)∧
      (∀t∈T,(t:ℝ)∈Set.Ioo a (2*a)) ∧
      (∀x∈E,∃t∈T,c*Real.sqrt (Real.log (Real.log M))≤‖glideObserve α (t:ℝ) f x‖) ∧
      (∀l r:ℝ,-B ≤ l → r ≤ B → volume (Icc l r)≤volume (E∩Icc l r)+ENNReal.ofReal η):=by
  have hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 0 0 x:=Eventually.of_forall (by simp [actualLogWeight])
  obtain ⟨D,hD,N₀,hN₀,C,hC,hTerminal⟩:=actual_cubic_physical_terminal hα hα1 ha hB hη hW
  obtain ⟨c,hc,hDepth⟩:=cubicTable_truncated_depth hN₀ hD
  refine ⟨Real.sqrt c/2,by positivity,2*C,by positivity,?_⟩
  filter_upwards [hDepth] with M hM
  obtain ⟨n,hn,hRate,hFreq⟩:=hM
  obtain ⟨f,T,E,hReal,hMeas,hRaw,hW2,hWInf,hSpec,hTime,hObs,hLocal⟩:=hTerminal n hn
  let d:ℝ:=(Real.sqrt n)⁻¹
  have hSqrt:1≤Real.sqrt n:=(Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
  have hSqrtPos:0<Real.sqrt n:=by linarith
  have hd:0<d:=inv_pos.mpr hSqrtPos
  let f':GlideSchwartz:=(d:ℂ)•f
  have hBound:d*(C*(1+Real.sqrt n))≤2*C:=by
    have H:1+Real.sqrt n≤2*Real.sqrt n:=by linarith
    calc
      _≤d*(C*(2*Real.sqrt n)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hC.le) hd.le
      _=_:=by dsimp [d];field_simp [hSqrtPos.ne']
  rw [cubicPhysicalMass_unweighted] at hW2 hWInf hObs
  refine ⟨f',T,E,?_,hMeas,?_,?_,?_,hTime,?_,hLocal⟩
  · intro x
    simp [f',SchwartzMap.smul_apply,Complex.mul_im,hReal x]
  · rw [show f'=(d:ℂ)•f from rfl,map_smul,cubicSchwartz_scale_Lp _ _ (by norm_num) hd.le]
    exact (mul_le_mul_of_nonneg_left hW2 hd.le).trans hBound
  · rw [show f'=(d:ℂ)•f from rfl,map_smul,cubicSchwartz_scale_Lp _ _ (by simp) hd.le]
    exact (mul_le_mul_of_nonneg_left hWInf hd.le).trans hBound
  · intro ξ hξ
    rw [show f'=(d:ℂ)•f from rfl,FourierTransform.fourier_smul,SchwartzMap.smul_apply,hSpec ξ (hFreq.trans_le hξ),smul_zero]
  · intro x hx
    obtain ⟨t,ht,hO⟩:=hObs x hx
    refine ⟨t,ht,?_⟩
    rw [show f'=(d:ℂ)•f from rfl,glideObserve_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    have H:Real.sqrt c*Real.sqrt (Real.log (Real.log M))≤Real.sqrt n:=by
      rw [←Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt hRate
    calc
      _ ≤ Real.sqrt n/2:=by linarith
      _=d*((n:ℝ)/2):=by
        dsimp [d]
        have H':Real.sqrt (n:ℝ)^2=n:=Real.sq_sqrt (by positivity)
        field_simp [hSqrtPos.ne']
        linarith
      _≤_:=mul_le_mul_of_nonneg_left hO hd.le

end
end R532
