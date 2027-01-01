module
public import Gap.Paper.RecoveryAERowChargeRecovery
public import Gap.Paper.PositiveTraceWeak
public import Gap.Paper.PositiveTraceFiniteAndSmoothed
public import Gap.Paper.FixedRankWeakPositiveTrace
public import Gap.Paper.FixedRankWeakPositiveTraceTime
public import Gap.Recovery.ActualSingleTimeAngularWeakComplex
public import Gap.Recovery.ActualPositiveWeakClosed
public import Gap.Recovery.ActualAnnulusWeakComplex

@[expose] public noncomputable section

namespace YauGap.Recovery
section
open Filter MeasureTheory Set Geometry Endpoint Selection Moving RecoveryGradientList
open scoped ENNReal ContDiff Topology Classical

/- Original numbered environment 9.1: actual_AE_charge_recovery; actual original source declaration YauGap.Recovery.actual_integrable_row_charge_recovery_ae. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_1_actual_AE_charge_recovery
    (n : ℕ → ℕ) (hn₂ : ∀ k, 2 ≤ n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k)) (hT : ∀ k, (L k).T ≤ 1)
    (A : (k : ℕ) → Amb (n k) → End (n k)) (hPair : ∀ k, SmoothPair (L k).ρ (A k))
    (g V ψ β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (dψ dβ : (k : ℕ) → ι k → ℝ → Amb (n k) → Amb (n k))
    (ε : (k : ℕ) → ι k → ℝ → Measure (Amb (n k)))
    (hgm : ∀ k i, Measurable (Function.uncurry (g k i)))
    (hVm : ∀ k i, Measurable (Function.uncurry (V k i)))
    (hψm : ∀ k i, Measurable (Function.uncurry (ψ k i)))
    (hβm : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hεm : ∀ k i, Measurable (fun t => (ε k i t).real univ))
    (hdψm : ∀ k i, Measurable (Function.uncurry (dψ k i)))
    (hdβm : ∀ k i, Measurable (Function.uncurry (dβ k i)))
    (hVbound : ∀ k, ∃ M≥0,∀i∈(L k).indices,∀ᵐt∂logTime (L k).T,∀ᵐx∂weighted (L k).ρ,V k i t x∈Icc 0 M)
    (hψ : ∀ k i, i∈(L k).indices→∀ᵐt∂logTime (L k).T, VolumeHOne (ψ k i t) (dψ k i t))
    (hβ : ∀ k i, i∈(L k).indices→∀ᵐt∂logTime (L k).T, VolumeHOne (β k i t) (dβ k i t))
    (hε : ∀ k i t, IsFiniteMeasure (ε k i t))
    {c C a D B M G c₁ : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hc₁ : 0 < c₁)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (band : ∀ k, (L k).RowDisplacementBandData c C a D B)
    (hDisplacement : ∀ d > 0, ∀ r ∈ Ioc (0:ℝ) (1/2),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal (G*r^(49/200 : ℝ)))
    (hForward : ∀ k, (L k).ForwardChargeData (g k) (V k) D B)
    (cut : ∀ k, (L k).AEWeakRecoveryCutoffData (g k) (ψ k) (β k) (dψ k) (dβ k) B)
    (J N : ℕ → ℝ) (R : ℝ → ℕ → ℝ) (hJ₀ : ∀ k, 0 ≤ J k) (hR₀ : ∀ h k, 0 ≤ R h k) (hN₀ : ∀ k, 0 ≤ N k)
    (hJL : Tendsto J atTop (𝓝 0)) (hRL : ∀ h ∈ Ioc (0:ℝ) 1, Tendsto (R h) atTop (𝓝 0))
    (hNL : Tendsto N atTop (𝓝 0)) :
    let hn : ∀ k, 0 < n k := fun k => lt_of_lt_of_le (by decide) (hn₂ k)
    (∀ k, (L k).AEWeakLocalChargeData (hn k) (g k) (A k) (β k) (ε k)
      c₁ B (J k) (N k) (fun h => R h k)) →
    Tendsto (fun k => (L k).mass) atTop (𝓝 0) := by
  exact YauGap.Recovery.actual_integrable_row_charge_recovery_ae n hn₂ ι L hT A hPair g V ψ β dψ dβ ε hgm hVm hψm hβm hεm hdψm hdβm hVbound hψ hβ hε (c:=c) (C:=C) (a:=a) (D:=D) (B:=B) (M:=M) (G:=G) (c₁:=c₁) hc hC ha hD hB hM hG hc₁ hMass band hDisplacement hForward cut J N R hJ₀ hR₀ hN₀ hJL hRL hNL
end
end YauGap.Recovery

namespace YauGap.Paper
section
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ V:Amb n→ℝ}{A:Amb n→End n}{s l q:ℝ}

/- Original numbered environment 9.3: weak_single_time_positive_trace; actual original source declaration YauGap.Paper.lemma_9_3_weak_scalar. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_3_weak_single_time_positive_trace (hn:0<n)(p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→ℝ}{dY:Amb n→Amb n}(hY:VolumeHOne Y dY):
    Integrable (fun x=>V x*(Y x)^2) (weighted ρ) ∧
      (∫x,V x*(Y x)^2∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*(Y x)^2+‖dY x‖^2∂round n) := by
  first
  | exact YauGap.Paper.lemma_9_3_weak_scalar
  | apply YauGap.Paper.lemma_9_3_weak_scalar <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open Filter MeasureTheory Set Geometry Selection Endpoint Heat Recovery Moving
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}

/- Original numbered environment 9.3: smoothed_single_time_positive_trace; actual original source declaration YauGap.Paper.lemma_9_3_smoothed_weak_scalar. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_3_smoothed_single_time_positive_trace (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l u q:ℝ}
    (hs:0<s)(hl:0<l)(hu:0<u)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→ℝ}{dY:Amb n→Amb n}(hY:VolumeHOne Y dY):
    Integrable (fun x=>heatApply (kernel n) u (ρ*V) x*(Y x)^2) (round n) ∧
      (∫x,heatApply (kernel n) u (ρ*V) x*(Y x)^2∂round n)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*(Y x)^2+‖dY x‖^2∂round n) := by
  first
  | exact YauGap.Paper.lemma_9_3_smoothed_weak_scalar
  | apply YauGap.Paper.lemma_9_3_smoothed_weak_scalar <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open Filter MeasureTheory Set Geometry Selection Endpoint Heat Recovery Moving
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}

/- Original numbered environment 9.3: finite_components_positive_trace; actual original source declaration YauGap.Paper.lemma_9_3_finite_components. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_3_finite_components_positive_trace.{u} (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l q:ℝ}
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {ι:Type u}(I:Finset ι)(Y:ι→Amb n→ℝ)(dY:ι→Amb n→Amb n)
    (hY:∀i∈I,VolumeHOne (Y i) (dY i)):
    Integrable (fun x=>V x*(∑i∈I,(Y i x)^2)) (weighted ρ) ∧
      (∫x,V x*(∑i∈I,(Y i x)^2)∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∑i∈I,∫x,l⁻¹*(Y i x)^2+‖dY i x‖^2∂round n) := by
  first
  | exact YauGap.Paper.lemma_9_3_finite_components
  | apply YauGap.Paper.lemma_9_3_finite_components <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open Filter MeasureTheory Set InnerProductSpace Geometry Moving Selection Recovery Endpoint Heat
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n rank:ℕ}

/- Original numbered environment 9.3: fixed_rank_intrinsic_trace; actual original source declaration YauGap.Paper.lemma_9_3_fixedRank_intrinsic. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_3_fixed_rank_intrinsic_trace (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l q:ℝ}
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→FixedRank n rank}{g:Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank)}
    (hY:VolumeFixedRankCovariantHOne Y g):
    Integrable (fun x=>V x*‖Y x‖^2) (weighted ρ) ∧
      (∫x,V x*‖Y x‖^2∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*‖Y x‖^2+‖g x‖^2∂round n) := by
  first
  | exact YauGap.Paper.lemma_9_3_fixedRank_intrinsic
  | apply YauGap.Paper.lemma_9_3_fixedRank_intrinsic <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open Filter MeasureTheory Set InnerProductSpace Geometry Moving Selection Recovery Endpoint Heat
open scoped ContDiff Topology ENNReal InnerProductSpace
variable {n rank:ℕ}{R:Type*}[MeasurableSpace R]

/- Original numbered environment 9.3: fixed_rank_time_aggregate_trace; actual original source declaration YauGap.Paper.lemma_9_3_fixedRank_time_aggregate. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_3_fixed_rank_time_aggregate_trace (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s:ℝ}(hs:0<s)
    (μ:Measure R)(m l q:R→ℝ)(V:R→Amb n→ℝ)(Y:R→Amb n→FixedRank n rank)
    (g:R→Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank))
    (hData:∀ᵐt∂μ,0≤m t ∧ 0<l t ∧ 0≤q t ∧
      Integrable (V t) (weighted ρ) ∧ (0≤ᵐ[weighted ρ] V t) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n (l t) (ρ*V t) x≤ENNReal.ofReal (s*q t)) ∧
      VolumeFixedRankCovariantHOne (Y t) (g t)):
    (∫⁻t,ENNReal.ofReal (m t*(∫x,V t x*‖Y t x‖^2∂weighted ρ))∂μ)≤
      ∫⁻t,ENNReal.ofReal (m t*(s*q t/(1-Real.exp (-1))*
        (∫x,(l t)⁻¹*‖Y t x‖^2+‖g t x‖^2∂round n)))∂μ := by
  first
  | exact YauGap.Paper.lemma_9_3_fixedRank_time_aggregate
  | apply YauGap.Paper.lemma_9_3_fixedRank_time_aggregate <;> assumption
end
end YauGap.Paper

namespace YauGap.Recovery
section
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ}

/- Original numbered environment 9.4: weak_complex_single_time_angular; actual original source declaration YauGap.Recovery.actual_singleTimeAngular_weak_complex. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_4_weak_complex_single_time_angular (hn : 2 ≤ n)
    {ρ V : Amb n → ℝ} {G : Amb n → ℂ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dG : Bool → Amb n → Amb n} (hV : MemLp V 2 (round n))
    (hG : ∀ b, VolumeHOne (chargeComponent G b) (dG b)) (hGm : Measurable G)
    {s C l q M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (E H : Bool → ℝ) (hE : ∀ b, 0 ≤ E b) (hH : ∀ b, 0 ≤ H b)
    (hVB : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 M)
    (hGB : ∀ x, ‖x‖ = Real.sqrt n → ‖G x‖ ≤ C*V x)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (hDiv : ∀ b, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A (dG b)) Y)^2 ≤
        E b*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : ∀ b, ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n (weakAnnulusNormalCurl (by omega : 0 < n) h
          ((hG b).1.toLp (chargeComponent G b)) ((hG b).2.1.toLp (dG b))) Y)^2 ≤ H b*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let hn₀ : 0 < n := by omega
    let hρG := fun b => physicalDensity_memLp h.1.continuous (hG b).1
    let U := fun b => s⁻¹ • roundPrimitiveGraphMap hn₀ hl.le ((hρG b).toLp (ρ*chargeComponent G b))
    let F := fun b => s⁻¹*RoundNormal.angularI n hn₀ ρ A l
      (chargeComponent G b ∘ radial n) (chargeComponent G b ∘ radial n) +
        2*(∫ x,⟪A x (dG b x),roundH2Gradient (U b) x⟫_ℝ ∂weighted ρ)
    |F false+F true| ≤ s⁻¹*(normalDefect ρ A (chargeComponent G false)+
      normalDefect ρ A (chargeComponent G true)+24*(E false+E true)+12*(H false+H true)) +
      2*(1+180/(1-Real.exp (-1)))*C^2*q*(∫ x,V x ∂weighted ρ) := by
  first
  | exact YauGap.Recovery.actual_singleTimeAngular_weak_complex
  | apply YauGap.Recovery.actual_singleTimeAngular_weak_complex <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

/- Original numbered environment 9.5: weak_positive_perturbation; actual original source declaration YauGap.Recovery.actual_positive_angular_perturbation_weak. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_5_weak_positive_perturbation {n : ℕ} (hn : 2 ≤ n)
    {ρ v : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {dv : Amb n → Amb n} (hv : VolumeHOne v dv) (hvm : Measurable v)
    {M s l q E H : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVb : ∀ x, ‖x‖ = Real.sqrt n → v x ∈ Icc 0 M)
    (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*v) x ≤ s*q)
    (hF : Integrable (weakFisherDensity A v dv) (weighted ρ))
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (weakChargeCurrent ρ A dv) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : let K := weakAnnulusNormalCurl (by omega : 0 < n) h (hv.1.toLp v) (hv.2.1.toLp dv)
      ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
        (roundRankThreePair n K Y)^2 ≤ H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    s⁻¹*RoundNormal.angularI n (by omega : 0 < n) ρ A l (v ∘ radial n) (v ∘ radial n) ≤
      perturbationDefectBudget s (normalDefect ρ A v) (2*E) (2*H)+2*perturbationFisherConstant*Real.sqrt q*
        ((∫ x,v x ∂weighted ρ)+(∫ x,weakFisherDensity A v dv x ∂weighted ρ)) := by
  exact YauGap.Recovery.actual_positive_angular_perturbation_weak hn h hv hvm (M:=M) (s:=s) (l:=l) (q:=q) (E:=E) (H:=H) hM hs hl hl₁ hq hq₁ hE hH hVb hVJ hF hDiv hCurl
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

/- Original numbered environment 9.6: weak_complex_heat_annulus; actual original source declaration YauGap.Recovery.actual_annulus_charge_weak_complex. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_9_6_weak_complex_heat_annulus {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      {ρ V e : Amb n → ℝ} {p : Amb n → ℂ} {A : Amb n → End n} (h : SmoothPair ρ A)
      {dv de : Amb n → Amb n} {dp : Bool → Amb n → Amb n}
      (hV : VolumeHOne V dv) (he : VolumeHOne e de)
      (hp : ∀ b, VolumeHOne (chargeComponent p b) (dp b)) (hVm : Measurable V)
      {Mv Me : ℝ} (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
      (hVb : ∀ x, ‖x‖ = Real.sqrt n → V x ∈ Icc 0 Mv)
      (heB : ∀ᵐ x ∂round n, |e x| ≤ Me)
      {l s d : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hs : 0 < s) (hd : 0 ≤ d)
      (hd₁ : d ≤ 1) (N : Bool → ℝ) (hN : ∀ b, 0 ≤ N b)
      (hVJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s)
      (hpB : ∀ᵐ x ∂round n, ‖p x‖ ≤ C₀*|e x| * Real.sqrt (V x))
      (hDual : ∀ b, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
        (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
        (roundVectorPair n (weakChargeCurrent ρ A (dp b)) Y)^2 ≤
          N b*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)),
      let L := fun b => scaledChargeAnnulus n l s ρ (chargeComponent p b)
      let B₀ := (∫ x,V x ∂weighted ρ) +
        (2/(s*l))*(∫ t in l/2..l, RoundNormal.angularI n (by omega) ρ A t (V ∘ radial n) (V ∘ radial n))
      (∫ x,(⟪gradS (L false) x,A x (gradS (L false) x)⟫_ℝ+
        ⟪gradS (L true) x,A x (gradS (L true) x)⟫_ℝ)*V x ∂weighted ρ) ≤
        C*(s⁻¹*(N false+N true))+C*Real.sqrt d*(B₀+∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ) := by
  first
  | exact YauGap.Recovery.actual_annulus_charge_weak_complex
  | apply YauGap.Recovery.actual_annulus_charge_weak_complex <;> assumption
end
end YauGap.Recovery

