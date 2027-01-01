module
public import Gap.Recovery.ActualPhaseP31CommonTransport
public import Gap.Recovery.Section10.ActualCommonM21BeforeRetained
public import Gap.Geometry.CommonScaleInitial

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  (I:Finset ℕ)(m:ℕ→ℝ≥0∞)
  (X:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))

def actualP31CommonFisher {i:ℕ}{B : Transport.Range (X i) c C T}{f:ℝ→ℝ}
    (J:ActualP31CommonJet B f) :=
  ∫⁻ t,∫⁻ x,ENNReal.ofReal (⟪A x (J.grad t x),J.grad t x⟫_ℝ/J.val t x)∂weighted ρ∂logTime T

set_option maxHeartbeats 2000000 in
theorem actual_P31_common_fisher_family
    (B:∀i∈I,Transport.Range (X i) c C T)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hsupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:∀x,|deriv f x|≤D)
    (J:∀i (hi:i∈I),ActualP31CommonJet (B i hi) f)
    {K₀ K₁:ℝ}
    (hBase:(∑ i∈I.attach,m i.val*ENNReal.ofReal
      (∑ z∈(X i.val).indices,(X i.val).c z*∫x,componentFisherBase ((X i.val).component z) x∂weighted ρ))
          ≤ENNReal.ofReal K₀)
    (hGrad:(∑i∈I.attach,m i.val*commonScaleGradientBudget (B i.val i.property))≤ENNReal.ofReal K₁) :
    let K:=2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal K₀+
      8*ENNReal.ofReal (D^2)*ENNReal.ofReal K₁
    (∑i∈I.attach,m i.val*actualP31CommonFisher X (J i.val i.property))≤K ∧
    (∑i∈I.attach,m i.val*sourceCost (X i.val) T (actualP31CommonDerivative (J i.val i.property)))≤K ∧
    (∀i (hi:i∈I),sourceCost (X i) T (actualP31CommonDerivative (J i hi))≠⊤) :=by
  intro K
  let a:=2*ENNReal.ofReal (commonBandLength c C)
  let b:=8*ENNReal.ofReal (D^2)
  let F (i:{i//i∈I}):=ENNReal.ofReal (∑z∈(X i.val).indices,(X i.val).c z*
    ∫x,componentFisherBase ((X i.val).component z) x∂weighted ρ)
  let G (i:{i//i∈I}):=commonScaleGradientBudget (B i.val i.property)
  let H (i:{i//i∈I}):=actualP31CommonFisher X (J i.val i.property)
  have hH(i:{i//i∈I}):H i≤a*F i+b*G i:=
    actual_P31_common_jet_fisher_time (B i.val i.property) hf hfC hF hsupp hD (J i.val i.property)
  have hSum:(∑i∈I.attach,m i.val*H i)≤K:=by
    refine (Finset.sum_le_sum (g:=fun i:{i//i∈I}=>m i.val*(a*F i+b*G i)) (fun i hi=>mul_le_mul' le_rfl (hH i))).trans ?_
    have hEq:(∑i∈I.attach,m i.val*(a*F i+b*G i))=
        a*(∑i∈I.attach,m i.val*F i)+b*(∑i∈I.attach,m i.val*G i):=by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_add]
      congr 1 <;> ac_rfl
    rw [hEq]
    exact add_le_add (mul_le_mul' le_rfl hBase) (mul_le_mul' le_rfl hGrad)
  have hDer(i:{i//i∈I}):sourceCost (X i.val) T (actualP31CommonDerivative (J i.val i.property))≤H i:=
    (actual_common_P31_derivative_cost (B i.val i.property) hF (J i.val i.property)).2.2
  refine ⟨hSum,(Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (hDer i)).trans hSum,?_⟩
  intro i hi
  let i₀:{i//i∈I}:=⟨i,hi⟩
  have hFin:G i₀≠⊤:=(common_scale_gradient_budget_finite (B i hi)).ne
  have ha:a≠⊤:=ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hb:b≠⊤:=ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hb hFin⟩) ((hDer i₀).trans (hH i₀))
end YauGap.Recovery
