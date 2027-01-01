module
public import Gap.Recovery.Section8.ActualM23GeneralDerivative
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.Section8.ActualM20ScalarAnnulusDifference
public import Gap.Recovery.Section8.ActualM23TransportMarkerVector
public import Gap.Recovery.Section8.ActualM23SplitAlgebra
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Rough
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 3400000 in
theorem actual_M23_before_truncated_split (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
    (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
    {h:ℝ}(hh:h∈Ioc 0 1)(N:ℕ):
    let β:=shortDyadicFraction h N
    let H t:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y)
    let Y:=M23GeneralDerivative A dg
    let b:=stdOrthonormalBasis ℝ (RoundBivector n)
    let V(r t:ℝ):=M23ComponentsValue b (fun j x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (M20Component b Y j t) x)
    let E(t:ℝ)(x:Amb n):=∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x
    ∀ᵐt∂logTime T,∀ᵐx∂round n,⟪H t x,x⟫_ℝ=0 ∧ sphereBivector n x (H t x)=s • V h t x-s • V β t x+E t x:=by
  intro β H Y b V E
  let τ:=weighted ρ
  have hβ:β∈Ioc 0 h:=⟨shortDyadicFraction_pos hh.1 N,shortDyadicFraction_le hh.1 N⟩
  have hYm:Measurable (Function.uncurry Y):=M23GeneralDerivative_measurable pair hdg
  have hSum:=M20Component.cost_sum (T:=T) Q B.hs b hYm
  have hF(j:Fin (Module.finrank ℝ (RoundBivector n))):sourceCost Q T (M20Component b Y j)≠⊤:=by
    have hb:sourceCost Q T (M20Component b Y j)≤sourceCost Q T Y:=by
      rw [←hSum]
      exact Finset.single_le_sum (f:=fun j=>sourceCost Q T (M20Component b Y j)) (fun _ _=>bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top hFin hb
  have hPr:∀ᵐt∂logTime T,∀j:Fin (Module.finrank ℝ (RoundBivector n)),∀ᵐx∂round n,
      integrateHeat (h*t) τ (M20Component b Y j t) x-integrateHeat (β*t) τ (M20Component b Y j t) x=
      ∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ:=by
    apply ae_all_iff.2
    intro j
    exact actual_M20_scalar_annulus_difference_at B hh hβ (M20Component.measurable b hYm j) (M20Component.central Q b hBand j) (hF j)
  filter_upwards [hPr,Comparison.ae_time T] with t hPt ht
  have hPx:∀ᵐx∂round n,∀j:Fin (Module.finrank ℝ (RoundBivector n)),
      integrateHeat (h*t) τ (M20Component b Y j t) x-integrateHeat (β*t) τ (M20Component b Y j t) x=
      ∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ:=ae_all_iff.2 hPt
  filter_upwards [hPx,round_support n] with x hx hSphere
  have hTan:⟪H t x,x⟫_ℝ=0:=proj_tangent hn hSphere _
  refine ⟨hTan,?_⟩
  have hSp:=phase_weak_dyadic_killing_split hn pair p (hWeak t ht) hh.1 ht.1 N x
  let P:=∫v in β*t..h*t,fixedSpaceHeat n v (killingCurrent (weakChargeCurrent ρ A (dg t))) x
  change sphereBivector n x (H t x)=P+E t x at hSp
  rw [hSp]
  have hCoord(r:ℝ)(j:Fin (Module.finrank ℝ (RoundBivector n))):⟪b j,V r t x⟫_ℝ=s⁻¹*integrateHeat (r*t) τ (M20Component b Y j t) x:=by
    unfold V M23ComponentsValue
    rw [inner_sum]
    simp only [real_inner_smul_right,OrthonormalBasis.inner_eq_ite]
    simp [τ]
  have hEq(j:Fin (Module.finrank ℝ (RoundBivector n))):⟪b j,P⟫_ℝ=⟪b j,s • V h t x-s • V β t x⟫_ℝ:=by
    have hE:=M23_general_derivative_annulus_coordinate hn p pair (hWeak t ht) (mul_pos hβ.1 ht.1) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) x (b j)
    change ⟪b j,P⟫_ℝ=∫l in β*t..h*t,∫z,kernel n l x z•M20Component b Y j t z∂τ at hE
    rw [←hx j] at hE
    let L:=innerSL ℝ (b j)
    change L P=L (s • V h t x-s • V β t x)
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change ⟪b j,P⟫_ℝ=s*⟪b j,V h t x⟫_ℝ-s*⟪b j,V β t x⟫_ℝ
    rw [hCoord,hCoord,hE]
    field_simp [B.hs.ne']
  have hPe:P=s • V h t x-s • V β t x:=by
    apply b.repr.injective
    ext j
    simpa only [OrthonormalBasis.repr_apply_apply] using hEq j
  rw [hPe]
end YauGap.Recovery
