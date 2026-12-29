module
public import R532.ActualMixedWeakTests

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- A physical Schwartz-packet witness with actual support set measure
and input norm exponents. -/
def actualMixedWitness (α s γ κ τ:ℝ)(p:ℝ≥0∞)(U:Set ℝ)(β θ d e b:ℝ):Prop:=
  ∃N₀:ℝ,∀N≥N₀,1≤N→∃f:SchwartzMap ℝ ℂ,∃E:Set ℝ,MeasurableSet E∧E⊆U∧
     0<volume E∧volume E<⊤∧volume.real E=e*N^(-θ)∧
     (eLpNorm f p volume).toReal≤b*N^(-β*(1/p).toReal)∧
     ∀x∈E,ENNReal.ofReal (d*N^(-s)/actualLogWeight γ κ τ N)≤actualEndpointMaximal α s γ κ τ f x

theorem actualMixedWitness_force {α s γ κ τ β θ d e b:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (hd:0<d)(he:0<e)(hb:0≤b)(hW:actualMixedWitness α s γ κ τ p U β θ d e b)
    (hWeak:actualMixedWeakBound α s γ κ τ p q U):
    ∃C N₀:ℝ,∀N≥N₀,N^(β*(1/p).toReal-θ*(1/q).toReal-s)≤C*actualLogWeight γ κ τ N:=by
  obtain ⟨N₀,hN⟩:=hW
  obtain ⟨C,hC,H⟩:=actualMixedWeak_real_test hWeak
  let u:=(1/p).toReal
  let v:=(1/q).toReal
  let K:=C*b/(d*e^v)
  have hE:0<e^v:=Real.rpow_pos_of_pos he _
  have hK:0≤K:=by dsimp[K];positivity
  refine ⟨K,max 1 N₀,fun N hN'=>?_⟩
  have hN1:1≤N:=(le_max_left _ _).trans hN'
  have hN0:0<N:=zero_lt_one.trans_le hN1
  obtain ⟨f,E,hEmeas,hEU,hE0,hEfin,hEvol,hFn,hPt⟩:=hN N ((le_max_right _ _).trans hN') hN1
  have hW0:0<actualLogWeight γ κ τ N:=actualLogWeight_pos _ _ _ _
  have hlevel:0<d*N^(-s)/actualLogWeight γ κ τ N:=div_pos (mul_pos hd (Real.rpow_pos_of_pos hN0 _)) hW0
  have H1:=H f E hEmeas hEU hE0 hEfin _ hlevel hPt
  have H2:=H1.trans (mul_le_mul_of_nonneg_left hFn hC.le)
  change d*N^(-s)/actualLogWeight γ κ τ N*(volume.real E)^v≤C*(b*N^(-β*u)) at H2
  rw [hEvol,Real.mul_rpow he.le (Real.rpow_nonneg hN0.le _),←Real.rpow_mul hN0.le] at H2
  have hF:0<N^(-β*u):=Real.rpow_pos_of_pos hN0 _
  have H3: d*e^v*N^(β*u-θ*v-s)≤C*b*actualLogWeight γ κ τ N:=by
    apply le_of_mul_le_mul_right _ hF
    have H:=mul_le_mul_of_nonneg_right H2 hW0.le
    have hPow:N^(β*u-θ*v-s)*N^(-β*u)=N^(-s)*N^(-θ*v):=by
      rw [←Real.rpow_add hN0,←Real.rpow_add hN0]
      congr 1 <;> ring
    calc
      _ = d*e^v*(N^(β*u-θ*v-s)*N^(-β*u)):=by ring
      _ = d*e^v*(N^(-s)*N^(-θ*v)):=by rw[hPow]
      _ = (d*N^(-s)/actualLogWeight γ κ τ N*(e^v*N^(-θ*v)))*actualLogWeight γ κ τ N:=by field_simp [hW0.ne'] <;> ring
      _ ≤ _:=by simpa only [mul_assoc,mul_comm,mul_left_comm] using H
  apply (le_of_mul_le_mul_left _ (show 0<d*e^v by positivity))
  calc
    _≤_:=H3
    _=d*e^v*(K*actualLogWeight γ κ τ N):=by dsimp[K];field_simp [hd.ne',hE.ne'] <;> ring

theorem actualMixed_packet_norm_upper {N h β d:ℝ}(hh:0<h)(hN:0<N)(hd:0<d)(he:h=d*N^(-β))(p:ℝ≥0∞):
    (eLpNorm (actualMixedPacket N hh) p volume).toReal=
      ((2*Real.pi*d)^((1/p).toReal)*(eLpNorm actualMixedPhysicalProfile p volume).toReal)*N^(-β*(1/p).toReal):=by
  rw [actualMixedPacket_normReal N hh p,he,←mul_assoc,Real.mul_rpow (by positivity) (Real.rpow_nonneg hN.le _),←Real.rpow_mul hN.le]
  ring

end
end R532
