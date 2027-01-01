module
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedLineRow
public import Gap.Core.Transfer.QuadraticLine
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 2000000 in
theorem actual_M23_general_accumulated_wedge_row {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      {M:ℝ}(J:M23GeneralSources Q c C T M)
      {b:ℝ}(hb:b∈Ioc 0 1)(x:Amb n)(hx:‖x‖=Real.sqrt n)(a:Amb n),
      ‖bivector (sphereBivector n x a) (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T)‖^2≤
        M^2*D*s*b^(49/100:ℝ)/b*(∫t,(∫β in Ioc (b/2) b,wedgeDensity n (β*t) ρ A (J.v t) x a)∂logTime T):=by
  obtain ⟨D,hD,hLine⟩:=actual_M23_general_accumulated_line_row hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι Q B hSmall M J b hb x hx a
  let τ:=weighted ρ
  let d:=sphereBivector n x a
  let N:=∫t,(∫l in b*t/2..b*t,normalScoreVector n τ A (J.g t) l x)∂logTime T
  change ‖bivector d N‖^2≤_ 
  by_cases hd:d=0
  · have h0:∀t β,wedgeDensity n (β*t) ρ A (J.v t) x a=0:=by
      intro t β
      unfold wedgeDensity
      rw [show sphereBivector n x a=d from rfl,hd]
      simp [roundBivectorStressQuad,lineTensor]
    simp [hd,bivector_norm_sq_gram,h0]
  let e:=(‖d‖)⁻¹ • d
  have he:‖e‖=1:=by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hAxis(t β:ℝ):‖d‖^2*weakMovingHeatedAngle n τ A (J.v t) (β*t) x e=
      wedgeDensity n (β*t) ρ A (J.v t) x a :=by
    unfold weakMovingHeatedAngle
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ‖d‖^2*(kernel n (β*t) x y*J.v t y*projectedLineGap n A e y)=
      kernel n (β*t) x y*J.v t y*roundBivectorStressQuad n A y d
    rw [←quad_axis d A y]
    unfold e
    ring
  have hInt:‖d‖^2*(∫t,M23LineAngle (A:=A) (ρ:=ρ) J.v b t x e∂logTime T)=
      ∫t,(∫β in Ioc (b/2) b,wedgeDensity n (β*t) ρ A (J.v t) x a)∂logTime T:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp only
    unfold M23LineAngle
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun β=>hAxis t β)
  have hB:=hLine hn Q B hSmall J hb x hx e he
  rw [bivector_norm_sq_projected,←show e=(‖d‖)⁻¹ • d from rfl]
  change ‖d‖^2*‖lineComplement e N‖^2≤_
  refine (mul_le_mul_of_nonneg_left hB (sq_nonneg ‖d‖)).trans_eq ?_
  rw [←hInt]
  ring
end YauGap.Recovery
