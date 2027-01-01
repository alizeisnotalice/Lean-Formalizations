module
public import R604.ActualLinearCollarRatio

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

def finiteRadiusLineMax {n:ℕ}(V:Finset (Ambient n))(R₀:Finset ℝ)
    (f:Ambient n→ℂ)(x:Ambient n):ℝ≥0∞:=
  ⨆v∈V,⨆r∈R₀,⨆(_ : 0<r),ENNReal.ofReal (lineAverage v r f x)

/-- The same transverse collar works for the entire finite
family and every radius in the chosen bounded set, and for
every positive Hilbert cutoff for a genuine compact test
on the bounded output region. -/
theorem actual_linear_finite_family_transfer {n k:ℕ}{L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k))
    (V:Finset (Ambient n))(R₀:Finset ℝ)
    (hV:∀v∈V,L v≠0)(g:Ambient k→ℂ){B K:ℝ}(hB:0≤B)(hK:0≤K)
    (hSupport:∀y:Ambient k,B<‖y‖→g y=0):
    ∃A:ℝ,0≤A∧∀R:ℝ,A<R→∀x:Ambient n,‖(e x).1‖<R-A→‖L x‖≤K→
      finiteRadiusLineMax (V.image L) R₀ g (L x)≤
        lineMaximal V (liftedGeneralInput e R g) x∧
      lineHilbertMaximal (V.image L) g (L x)≤
        lineHilbertMaximal V (liftedGeneralInput e R g) x:=by
  classical
  let M:=1+∑r∈R₀,|r|
  have hM:0<M:=by dsimp [M];positivity
  have hMR:∀r∈R₀, r≤M:=by
    intro r hr
    have h:=Finset.single_le_sum (f:=fun r:ℝ=>|r|) (fun _ _=>abs_nonneg _) hr
    dsimp [M];linarith [le_abs_self r]
  let T:=fun v:Ambient n=>M+(B+K)/‖L v‖
  have hT:∀v:Ambient n,0≤T v:=by intro v;dsimp [T];positivity
  let A:=∑v∈V,T v*‖(e v).1‖
  have hA:0≤A:=Finset.sum_nonneg (fun _ _=>mul_nonneg (hT _) (norm_nonneg _))
  have hCollar:∀v∈V,T v*‖(e v).1‖≤A:=fun v hv=>
    Finset.single_le_sum (f:=fun v=>T v*‖(e v).1‖) (fun _ _=>mul_nonneg (hT _) (norm_nonneg _)) hv
  refine ⟨A,hA,?_⟩
  intro R hR x hx hX
  constructor
  · unfold finiteRadiusLineMax
    apply iSup_le
    intro w
    apply iSup_le
    intro hw
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
    apply iSup_le
    intro r
    apply iSup_le
    intro hr
    apply iSup_le
    intro hr0
    have hRT:r≤T v:=(hMR r hr).trans (by dsimp [T];exact le_add_of_nonneg_right (by positivity))
    have hPA:=liftedGeneralInput_average e hr0 g x v hx
      ((mul_le_mul_of_nonneg_right hRT (norm_nonneg _)).trans (hCollar v hv))
    rw [←hPA]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le r (le_iSup_of_le hr0 le_rfl)))
  · unfold lineHilbertMaximal
    apply iSup_le
    intro w
    apply iSup_le
    intro hw
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
    apply iSup_le
    intro ε
    apply iSup_le
    intro hε
    have hTv:B+K≤T v*‖L v‖:=by
      have hn0:0<‖L v‖:=norm_pos_iff.mpr (hV v hv)
      dsimp [T]
      rw [add_mul,div_mul_cancel₀ _ hn0.ne']
      linarith [mul_nonneg hM.le hn0.le]
    have hHT:=liftedGeneralInput_hilbert e g x v hx hX hSupport (hCollar v hv)
      hTv (hV v hv) ε
    rw [←hHT]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le ε (le_iSup_of_le hε le_rfl)))

end
end R604
