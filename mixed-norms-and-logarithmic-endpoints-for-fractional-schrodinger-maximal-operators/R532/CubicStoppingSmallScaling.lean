module
public import R532.CubicStoppingDivergenceInputs

@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory FourierTransform
open scoped Topology Classical BigOperators SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem cubic_small_scale_numeric {C eps H:ℝ}(hC:0<C)(heps:0<eps)(hH:1≤H)
    (hLarge:(6*C/eps)^2≤H):
    (3/H)*(C*(1+Real.sqrt H))≤eps:=by
  have hH0:0<H:=by linarith
  have hs:1≤Real.sqrt H:=(Real.le_sqrt (by norm_num) hH0.le).mpr (by simpa using hH)
  have hs0:0<Real.sqrt H:=by linarith
  have hsq:Real.sqrt H^2=H:=Real.sq_sqrt hH0.le
  have hC' : 6*C/eps≤Real.sqrt H:=(Real.le_sqrt (by positivity) hH0.le).mpr hLarge
  have hMain:6*C≤eps*Real.sqrt H:=by linarith [(div_le_iff₀ heps).mp hC']
  calc
    _ ≤ (3/H)*(C*(2*Real.sqrt H)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC.le) (by positivity)
    _=6*C/Real.sqrt H:=by
      field_simp [hH0.ne',hs0.ne']
      linarith
    _≤eps:=(div_le_iff₀ hs0).mpr hMain

theorem cubic_scaled_stage {α γ κ:ℝ}{f:GlideSchwartz}{H B eps:ℝ}{T:Finset ℚ}{E:Set ℝ}
    (hH:0<H)(hScale:3/H*B≤eps)
    (hReal:glideReal f)(hRaw:‖f.toLp 2‖≤B)
    (h2:‖(cubicPhysicalWeight α γ κ f).toLp 2‖≤B)
    (hInf:‖(cubicPhysicalWeight α γ κ f).toLp ⊤‖≤B)
    (hLarge:∀x∈E,∃t∈T,H/2≤‖glideObserve α t f x‖):
    ∃g:GlideSchwartz,glideReal g ∧ ‖g.toLp 2‖≤eps ∧
      (∀j:ℕ,‖glideWeighted (cubicDivergenceInputs α γ κ) j g‖≤eps) ∧
      (∀x∈E,∃t∈T,1≤‖glideObserve α t g x‖):=by
  let d:=3/H
  have hd:0<d:=by dsimp [d];positivity
  let g:GlideSchwartz:=(d:ℂ)•f
  have hW:∀j,‖glideWeighted (cubicDivergenceInputs α γ κ) j f‖≤B:=by
    intro j
    rw [cubicDivergenceWeighted_eq]
    by_cases h:j=0
    · unfold cubicDivergenceExponents;rw [if_pos h];exact h2
    · unfold cubicDivergenceExponents;rw [if_neg h];exact hInf
  refine ⟨g,glideReal_smul_real hReal d,?_,?_,?_⟩
  · unfold g
    rw [cubicSchwartz_scale_Lp f 2 (by norm_num) hd.le]
    exact (mul_le_mul_of_nonneg_left hRaw hd.le).trans hScale
  · intro j
    unfold g
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (hW j) hd.le).trans hScale
  · intro x hx
    obtain ⟨t,ht,hO⟩:=hLarge x hx
    refine ⟨t,ht,?_⟩
    unfold g
    rw [glideObserve_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    have h:1≤d*(H/2):=by dsimp [d];field_simp [hH.ne'];linarith
    exact h.trans (mul_le_mul_of_nonneg_left hO hd.le)

end
end R532
