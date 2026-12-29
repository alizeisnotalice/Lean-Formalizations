module
public import R532.ActualCFJLZProjectionSlopePowers

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projection_incidence_scalar_identity {K H S U M C d η e κ δ₀ cInc D L₁ L₂:ℝ}
    (hK:0<K)(hH:0<H)(hS:0<S)(hU:0<U)(hM:0<M)(hC:0<C)(hD:0<D)
    (hδ:0<δ₀)(hL₁:0<L₁)(hL₂:0<L₂):
    (K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*C*S^(-d/2))*
       cInc*(δ₀/S)^(2*η-d/2)*(D*H^κ)^(-1/2:ℝ)*(U/L₁)^(3/2:ℝ)*(M/L₂)/C =
       (cInc*δ₀^(2*η-d/2)*D^(-1/2:ℝ))*K^(2*e)*S^(-2*η)*U*M/(L₁^(3/2:ℝ)*L₂):=by
  rw [Real.div_rpow hδ.le hS.le,Real.mul_rpow hD.le (Real.rpow_nonneg hH.le _),
    ←Real.rpow_mul hH.le,Real.div_rpow hU.le hL₁.le]
  have hHc:H^(κ/2)*H^(κ*(-1/2))=1:=by rw [←Real.rpow_add hH,show κ/2+κ*(-1/2)=0 by ring,Real.rpow_zero]
  have hUc:U^(-1/2:ℝ)*U^(3/2:ℝ)=U:=by rw [←Real.rpow_add hU,show (-1/2:ℝ)+3/2=1 by ring,Real.rpow_one]
  have hSc:S^(-d/2)/S^(2*η-d/2)=S^(-2*η):=by rw [←Real.rpow_sub hS];congr 1;ring
  have he:
      K^(2*e)*H^(κ/2)*U^(-1/2:ℝ)*C*S^(-d/2)*cInc*
        (δ₀^(2*η-d/2)/S^(2*η-d/2))*
        (D^(-1/2:ℝ)*H^(κ*(-1/2:ℝ)))*(U^(3/2:ℝ)/L₁^(3/2:ℝ))*(M/L₂)/C =
      (cInc*δ₀^(2*η-d/2)*D^(-1/2:ℝ))*K^(2*e)*(S^(-d/2)/S^(2*η-d/2))*
        (H^(κ/2)*H^(κ*(-1/2)))*(U^(-1/2:ℝ)*U^(3/2:ℝ))*M/(L₁^(3/2:ℝ)*L₂):=by
    field_simp [hC.ne']
    <;> ring
  rw [he,hHc,hUc,hSc,mul_one]

/-- Explicit contradiction of the actual projection label mass budget,
uniform in all other parameters. The logarithmic losses come solely
from the recorded finite classes and averaging, not an assumed saving. -/
theorem projection_incidence_scalar_impossible (C n d η e δ₀ cInc D:ℝ)
    (hC:0 ≤ C)(hη:0 ≤ η)(hδ:0<δ₀)(hcInc:0<cInc)(hD:0<D)(hGap:2*η<2*e):
    ∀ᶠK:ℝ in atTop,∀ S U M L₁ L₂:ℝ,0<S → S ≤ K → 0<U → 0<M → 0<L₁ → 0<L₂  → 
       L₁^(3/2:ℝ)*L₂ ≤ C*(Real.log K)^n  → 
       ¬((cInc*δ₀^(2*η-d/2)*D^(-1/2:ℝ))*K^(2*e)*S^(-2*η)*U*M/(L₁^(3/2:ℝ)*L₂)  ≤  U*M) :=by
  let c:=cInc*δ₀^(2*η-d/2)*D^(-1/2:ℝ)
  have hc:0<c:=by positivity
  have H:=eventual_log_power_lt_rpow (C/c) n (2*e-2*η) (sub_pos.mpr hGap)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with K hK hK1 S U M L₁ L₂ hS hSK hU hM hL₁ hL₂ hLog h
  have hK0:0<K:=by linarith
  have hDen:0<L₁^(3/2:ℝ)*L₂:=by positivity
  have hLM:0<U*M:=mul_pos hU hM
  have hPow:K^(-2*η) ≤ S^(-2*η):=Real.rpow_le_rpow_of_nonpos hS hSK (by linarith)
  have hLower:c*K^(2*e-2*η) ≤ c*K^(2*e)*S^(-2*η):=by
    rw [show 2*e-2*η=2*e+(-2*η) by ring,Real.rpow_add hK0]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left hPow (by positivity)
  have hBound:c*K^(2*e)*S^(-2*η) ≤ L₁^(3/2:ℝ)*L₂:=by
    change c*K^(2*e)*S^(-2*η)*U*M/(L₁^(3/2:ℝ)*L₂) ≤ U*M at h
    have h' :=(div_le_iff₀ hDen).mp h
    apply le_of_mul_le_mul_right _ hLM
    convert h' using 1 <;> ring
  have hStrict:C*(Real.log K)^n<c*K^(2*e-2*η):=by
    have hh:=mul_lt_mul_of_pos_left hK hc
    convert hh using 1
    field_simp [hc.ne']
  exact (not_lt_of_ge (hLower.trans (hBound.trans hLog))) hStrict

end R532.CFJLZSelection
