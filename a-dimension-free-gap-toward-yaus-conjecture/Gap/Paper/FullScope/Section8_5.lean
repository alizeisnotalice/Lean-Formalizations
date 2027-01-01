module
public import Gap.Paper.FixedRankPhysicalM15Final
public import Gap.Paper.FixedRankPhysicalM15Endpoint
public import Gap.Paper.ScalarDistributionM15Finite
public import Gap.Paper.ScalarDistributionSubintervalM15
public import Gap.Paper.ScalarDistributionOperatorM15
public import Gap.Geometry.LocalChargeDualM16
public import Gap.Geometry.WeakLocalTensorCompatibility
public import Gap.Geometry.ActualCommonM18Uniform
public import Gap.Paper.LocalTensorFinite
public import Gap.Geometry.CommonScalarPrimitiveSup
public import Gap.Recovery.Section8.ActualM20WeakScalarVolumeDual
public import Gap.Paper.ScalarDistributionSubintervalM15Finite
public import Gap.Paper.ScalarDistributionOperatorM15Finite

@[expose] public noncomputable section

namespace YauGap.Selection
section
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Moving
variable {n rank : ℕ}

/- Original numbered environment 8.5: physical_rank_m15_subinterval; actual original source declaration YauGap.Selection.fixedRankPhysical_subinterval_M15. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_physical_rank_m15_subinterval {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ a b : ℝ → ℝ, Measurable a → Measurable b →
    ∀ ha : ∀ r, 0 ≤ a r, ∀ hb : ∀ r, 0 ≤ b r, (∀ r, a r ≤ b r) → (∀ r, b r ≤ L r) →
    ∀ (F : ℝ → SmoothTangentFixedRank n rank →ₗ[ℝ] ℝ) (N : ℝ → ℝ),
    (∀ r, Real.exp r ≤ T → 0 ≤ N r) →
    (∀ r, Real.exp r ≤ T → ∀ W, |F r W| ≤ N r * fixedRankCovariantHOne (L r) W.val) →
    (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
      (∀ x ∈ {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B},
        W.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F r W = 0) →
    (∀ W : SmoothTangentFixedRank n rank, Measurable (fun r => F r W)) →
    Integrable (fun r => (N r)^2) τ →
    ∃ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
      (∀ r (W : SmoothFixedRankFields n rank),
        ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ =
          if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0) ∧
      let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r)
        - fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)
      let U₀ r := fixedRankIntrinsicReadout n rank hn (L r) (U r)
      ∃ J₀ : fixedRankIntrinsicSpace n rank hn 1,
        Integrable (fun r => ‖U₀ r‖^2) τ ∧
        (∫ r, ‖U₀ r‖^2 ∂τ)+‖J₀‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
        ∀ W : Lp (FixedRankCovJet n rank) 2 (round n),
          Integrable (fun r => ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ) τ ∧
          ⟪J₀.val,W⟫_ℝ = ∫ r, ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ ∂τ := by
  first
  | exact YauGap.Selection.fixedRankPhysical_subinterval_M15
  | apply YauGap.Selection.fixedRankPhysical_subinterval_M15 <;> assumption
end
end YauGap.Selection

namespace YauGap.Selection
section
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Moving
variable {n rank : ℕ}

/- Original numbered environment 8.5: physical_rank_m15_endpoint; actual original source declaration YauGap.Selection.fixedRankPhysical_operators_M15. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_physical_rank_m15_endpoint {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ l : ℝ → ℝ, Measurable l → ∀ hl : ∀ r, 0 < l r, (∀ r, l r ≤ L r) →
    ∀ (F : ℝ → SmoothTangentFixedRank n rank →ₗ[ℝ] ℝ) (N : ℝ → ℝ),
    (∀ r, Real.exp r ≤ T → 0 ≤ N r) →
    (∀ r, Real.exp r ≤ T → ∀ W, |F r W| ≤ N r * fixedRankCovariantHOne (L r) W.val) →
    (∀ r, Real.exp r ≤ T → ∀ W : SmoothTangentFixedRank n rank,
      (∀ x ∈ {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B},
        W.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F r W = 0) →
    (∀ W : SmoothTangentFixedRank n rank, Measurable (fun r => F r W)) →
    Integrable (fun r => (N r)^2) τ →
    ∃ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
      (∀ r (W : SmoothFixedRankFields n rank),
        ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ =
          if Real.exp r ≤ T then F r (smoothFixedRankTangentProject hn W) else 0) ∧
      let P r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hl r).le (Y r)
      let E r := fixedRankDistributionEnd (rank:=rank) hn (hL r) (hl r) (Y r)
      ∀ U : (r : ℝ) → fixedRankSobolevSpace n rank (L r), U = P ∨ U = E →
      let U₀ r := fixedRankIntrinsicReadout n rank hn (L r) (U r)
      ∃ J₀ : fixedRankIntrinsicSpace n rank hn 1,
        Integrable (fun r => ‖U₀ r‖^2) τ ∧
        (∫ r, ‖U₀ r‖^2 ∂τ)+‖J₀‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
        ∀ W : Lp (FixedRankCovJet n rank) 2 (round n),
          Integrable (fun r => ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ) τ ∧
          ⟪J₀.val,W⟫_ℝ = ∫ r, ⟪(fixedRankIntrinsicReadout n rank hn 1
            (fixedRankRescale n rank (hL r) (U r))).val,W⟫_ℝ ∂τ := by
  first
  | exact YauGap.Selection.fixedRankPhysical_operators_M15
  | apply YauGap.Selection.fixedRankPhysical_operators_M15 <;> assumption
end
end YauGap.Selection

namespace YauGap.Components
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: scalar_components_m15; actual original source declaration YauGap.Components.scalarDistribution_Borel_M15_finite. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_components_m15.{u} {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ {ι:Type u}(I:Finset ι)(m:ι→ℝ),(∀i∈I,0≤m i)→
    ∀ Y:ι→ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ i∈I,∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
        F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y i r F=0)→
    (∀i∈I,∀ F:SmoothScalarFields n,Measurable (fun r=>Y i r F))→
    ∀ N:ι→ℝ→ℝ,(∀i∈I,Integrable (fun r=>(N i r)^2) τ)→
    (∀ i∈I,∀ r,Real.exp r≤T→0≤N i r)→
    (∀ i∈I,∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y i r F|≤N i r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:ι→(r:ℝ)→tensorSobolevSpace n (L r),
    (∀i∈I,∀ r,Real.exp r≤T→∀ W,⟪Z i r,tensorSobolevJet n (L r) W⟫_ℝ=Y i r (tensorScalarExtract n W)) ∧
    let U i r:=tensorDistributionPrimitive hn (hL r) (hL r).le (Z i r)
    let P i r:=tensorScalarNativeJet hn (hL r) (U i r)
    let Q i r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U i r))
    (∀i∈I,@Measurable ℝ (JetLp n) _ (borel _) (Q i)) ∧
    ∃ J:ι→JetLp n,
      (∀i∈I,J i∈graph n ∧ Integrable (fun r=>‖P i r‖^2) τ) ∧
      (∑i∈I,m i*((∫r,‖P i r‖^2∂τ)+‖J i‖^2))≤C*(∑i∈I,m i*(∫r,(N i r)^2∂τ)) ∧
      ∀ i∈I,∀ W:JetLp n,Integrable (fun r=>⟪Q i r,W⟫_ℝ) τ ∧
        ⟪J i,W⟫_ℝ=∫r,⟪Q i r,W⟫_ℝ∂τ := by
  first
  | exact YauGap.Components.scalarDistribution_Borel_M15_finite
  | apply YauGap.Components.scalarDistribution_Borel_M15_finite <;> assumption
end
end YauGap.Components

namespace YauGap.Components
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: scalar_subinterval_m15; actual original source declaration YauGap.Components.scalarDistribution_subinterval_Borel_M15. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_subinterval_m15 {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ a b:ℝ→ℝ,Measurable a→Measurable b→∀ ha:∀r,0≤a r,∀ hb:∀r,0≤b r,(∀r,a r≤b r)→(∀r,b r≤L r)→
    ∀ Y:ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
       F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y r F=0)→
    (∀ F:SmoothScalarFields n,Measurable (fun r=>Y r F))→
    ∀ N:ℝ→ℝ,Integrable (fun r=>(N r)^2) τ→
    (∀ r,Real.exp r≤T→0≤N r)→(∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y r F|≤N r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:(r:ℝ)→tensorSobolevSpace n (L r),
    (∀ r,Real.exp r≤T→∀ W,⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ=Y r (tensorScalarExtract n W)) ∧
    let U r:=tensorDistributionPrimitive hn (hL r) (hb r) (Z r)-tensorDistributionPrimitive hn (hL r) (ha r) (Z r)
    let P r:=tensorScalarNativeJet hn (hL r) (U r)
    let Q r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U r))
    @Measurable ℝ (JetLp n) _ (borel _) Q ∧
    ∃ J:JetLp n,J∈graph n ∧
      Integrable (fun r=>‖P r‖^2) τ ∧
      (∫r,‖P r‖^2∂τ)+‖J‖^2≤C*(∫r,(N r)^2∂τ) ∧
      ∀ W:JetLp n,Integrable (fun r=>⟪Q r,W⟫_ℝ) τ ∧
        ⟪J,W⟫_ℝ=∫r,⟪Q r,W⟫_ℝ∂τ := by
  first
  | exact YauGap.Components.scalarDistribution_subinterval_Borel_M15
  | apply YauGap.Components.scalarDistribution_subinterval_Borel_M15 <;> assumption
end
end YauGap.Components

namespace YauGap.Components
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: scalar_endpoint_m15; actual original source declaration YauGap.Components.scalarDistribution_operators_Borel_M15. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_endpoint_m15 {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ l:ℝ→ℝ,Measurable l→∀ hl:∀r,0<l r,(∀r,l r≤L r)→
    ∀ Y:ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
       F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y r F=0)→
    (∀ F:SmoothScalarFields n,Measurable (fun r=>Y r F))→
    ∀ N:ℝ→ℝ,Integrable (fun r=>(N r)^2) τ→
    (∀ r,Real.exp r≤T→0≤N r)→(∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y r F|≤N r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:(r:ℝ)→tensorSobolevSpace n (L r),
    (∀ r,Real.exp r≤T→∀ W,⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ=Y r (tensorScalarExtract n W)) ∧
    let Pi r:=tensorDistributionPrimitive hn (hL r) (hl r).le (Z r)
    let Ep r:=tensorDistributionEnd hn (hL r) (hl r) (Z r)
    ∀ U:(r:ℝ)→tensorSobolevSpace n (L r),U=Pi∨U=Ep→
    let P r:=tensorScalarNativeJet hn (hL r) (U r)
    let Q r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U r))
    @Measurable ℝ (JetLp n) _ (borel _) Q ∧
    ∃ J:JetLp n,J∈graph n ∧
      Integrable (fun r=>‖P r‖^2) τ ∧
      (∫r,‖P r‖^2∂τ)+‖J‖^2≤C*(∫r,(N r)^2∂τ) ∧
      ∀ W:JetLp n,Integrable (fun r=>⟪Q r,W⟫_ℝ) τ ∧
        ⟪J,W⟫_ℝ=∫r,⟪Q r,W⟫_ℝ∂τ := by
  first
  | exact YauGap.Components.scalarDistribution_operators_Borel_M15
  | apply YauGap.Components.scalarDistribution_operators_Borel_M15 <;> assumption
end
end YauGap.Components

namespace YauGap.Geometry
section
open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Moving YauGap.Heat
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ}

/- Original numbered environment 8.5: charge_dual_m16; actual original source declaration YauGap.Geometry.scalar_charge_dual_m16. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_charge_dual_m16 (hn : 0 < n)
    {ρ W g : Amb n → ℝ} {A : Amb n → End n} (hρ : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hg : Measurable g)
    (hW₀ : ∀ᵐ x ∂(weighted ρ).restrict B, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    scalarChargeDualSq (h*t) (fun x => ρ x*g x) ≤
      C*D*s*h^(49/100 : ℝ)*(∫ x, g x^2/W x ∂weighted ρ) := by
  first
  | exact YauGap.Geometry.scalar_charge_dual_m16
  | apply YauGap.Geometry.scalar_charge_dual_m16 <;> assumption
end
end YauGap.Geometry

namespace YauGap.Geometry
section
open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n : ℕ}

/- Original numbered environment 8.5: physical_local_corrected_m17; actual original source declaration YauGap.Geometry.weak_local_corrected_tensor_smooth. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_physical_local_corrected_m17 (hn : 0 < n)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (pair : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := normalChargeTensor ρ A g
    let hP := normalChargeTensor_smooth pair hg
    let hR := chargeCurrent_smooth pair hg
    let J₁ := localCurrentJetOfSmooth (localCurrentPrimitive_smooth hn ht.le hR)
    let J₂ := localCurvatureJetOfSmooth (localCurvaturePrimitive_smooth hn ht.le hP)
    let J₃ := localCurlJetOfSmooth (localCurlPrimitive_smooth hn ht.le hP)
    weakLocalCorrectedTensor hn J₁ J₂ J₃ =
      smoothSymTangentToLp ⟨localHeatCorrectedTensor hn pair hg hs ht,
        localHeatCorrectedTensor_geometry hn pair hg hs ht⟩ := by
  first
  | exact YauGap.Geometry.weak_local_corrected_tensor_smooth
  | apply YauGap.Geometry.weak_local_corrected_tensor_smooth <;> assumption
end
end YauGap.Geometry

namespace YauGap.Geometry
section
open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal

/- Original numbered environment 8.5: physical_common_corrected_m17_m18; actual original source declaration YauGap.Geometry.actual_common_square_M18_uniform_shapes. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_physical_common_corrected_m17_m18.{u}
    {c ci Ci C M₀ : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C) (hM₀ : 0 ≤ M₀)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {L : ℝ} (hL : 0 ≤ L) (hLd : ∀ r, |deriv f r| ≤ L) :
    ∃ (D : ℝ → ℝ → ℝ → ℝ) (A₀ : ℝ), 0 < A₀ ∧ (∀ ε b M, 0 ≤ D ε b M) ∧
      (∀ {ι : Type u} {n : ℕ} (hn : 0 < n) (_hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s T : ℝ}
      (X : CommonPhysicalSources hn p pair s ι) (_B : Transport.Range X (c/1536) (1536*C) T),
      (∀ i ∈ X.indices, X.c i ≤ 1) →
      (∀ i ∈ X.indices, (X.component i).ε ≤ 1) →
      (∀ i ∈ X.indices, 0 < (X.component i).b) →
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q ≠ 0) →
      (∀ i ∈ X.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (X.component i).q x| ≤ (X.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q = weightedH2X p pair.1.continuous s (y i)) →
      ∀ K : ι → ℝ,
      (∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i) →
      (∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
        roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i) →
      (∀ i ∈ X.indices, ⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ ≤ K i) →
      (∀ i ∈ X.indices, s*‖roundH2Gradient (y i)‖^2 ≤ K i) →
      T ≤ 1 → 4*cutoffTime T ≤ X.U → (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 →
      (768*C)*(2^196:ℝ)*T^36 ≤ 1 → (10^9:ℝ)*9 ≤ -Real.log T →
      Real.log (768*C) ≤ 3*(-Real.log T) → (∀ᵐ x ∂round n, X.weight x ≤ M₀) →
      ∀ (K₀ : ℝ) (h : ℝ), h ∈ Ioc 0 1 →
      let B i := D (X.component i).ε (X.component i).b (X.component i).M
      (∑ i ∈ X.indices,X.c i*(B i*K i)) ≤ K₀ →
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*B i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
      ∃ (g : ℝ → Amb n → ℝ) (Z : ℝ → Lp (TensorCoordinates n) 2 (round n))
        (Zsum : Lp (TensorCoordinates n) 2 (round n)),
        (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] fun x => X.weight x*(f (X.scale t x/s))^2) ∧
        Integrable (fun t => ‖Z t‖^2) (logTime T) ∧
        (∫ t,‖Z t‖^2 ∂logTime T)+‖Zsum‖^2 ≤ A₀*s*K₀ ∧
        (∀ t ∈ Ioc 0 T, tensorVolumeTrace n (Z t) = 0 ∧ ∀ W : SmoothSymTangentTensorFields n,
          ⟪Z t,smoothSymTangentToLp W⟫_ℝ =
            ∫ x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x ∂round n) ∧
        ∀ W : SmoothSymTangentTensorFields n,
          Integrable (fun t => ⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ t,⟪Z t,smoothSymTangentToLp W⟫_ℝ ∂logTime T) := by
  first
  | exact YauGap.Geometry.actual_common_square_M18_uniform_shapes
  | apply YauGap.Geometry.actual_common_square_M18_uniform_shapes <;> assumption
end
end YauGap.Geometry

namespace YauGap.Paper
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: local_tensor_finite_sum_m18; actual original source declaration YauGap.Paper.lemma_8_5_tensor_finite. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_local_tensor_finite_sum_m18.{u} {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ {ι : Type u} (I : Finset ι) (m : ι → ℝ), (∀ i∈I,0≤m i) →
    ∀ Y : ι → (r : ℝ) → tensorSobolevSpace n (L r),
    (∀ i∈I,∀ r, Real.exp r ≤ T →
      TensorDistributionSupported (Y i r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ i∈I,∀ W : SmoothTensorFields n, Measurable (fun r => ⟪Y i r,tensorSobolevJet n (L r) W⟫_ℝ)) →
    ∀ N : ι → ℝ → ℝ, (∀ i∈I,Integrable (fun r => (N i r)^2) τ) →
    (∀ i∈I,∀ r, Real.exp r ≤ T → ‖Y i r‖ ≤ N i r) →
    let U i r := tensorDistributionPrimitive hn (hL r) (hL r).le (Y i r)
    ∃ J : ι → tensorSobolevSpace n 1,
      (∀ i∈I,Integrable (fun r => ‖U i r‖^2) τ) ∧
      (∑ i∈I, m i*((∫ r,‖U i r‖^2 ∂τ)+‖J i‖^2)) ≤ C*(∑ i∈I,m i*(∫ r,(N i r)^2 ∂τ)) ∧
      ∀ i∈I,∀ W : Lp (TensorValueJet n) 2 (round n),
        Integrable (fun r => ⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ) τ ∧
        ⟪(J i).val,W⟫_ℝ = ∫ r,⟪(tensorRescale n (hL r) (U i r)).val,W⟫_ℝ ∂τ := by
  first
  | exact YauGap.Paper.lemma_8_5_tensor_finite
  | apply YauGap.Paper.lemma_8_5_tensor_finite <;> assumption
end
end YauGap.Paper

namespace YauGap.Geometry
section
open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/- Original numbered environment 8.5: scalar_primitive_sup_m9; actual original source declaration YauGap.Geometry.common_scalar_primitive_sup. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_primitive_sup_m9 (X : CommonPhysicalSources hn p pair s ι)
    {c C T r : ℝ} (B : Transport.Range X c C T) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {g : ℝ → Amb n → ℝ} (hg : Measurable (uncurry g))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ g t x)
    (hLe : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      g t x ≤ (centralBand c C s X.scale t).indicator W x) :
    ∀ x, ‖x‖ = Real.sqrt n →
      Integrable (fun t => Transport.integrateHeat (r*t) (weighted ρ) (g t) x) (logTime T) ∧
      0 ≤ commonScalarHeatPrimitive n (weighted ρ) g r T x ∧
      commonScalarHeatPrimitive n (weighted ρ) g r T x ≤ spatialMass C s r*residence c C := by
  first
  | exact YauGap.Geometry.common_scalar_primitive_sup
  | apply YauGap.Geometry.common_scalar_primitive_sup <;> assumption
end
end YauGap.Geometry

namespace YauGap.Recovery
section
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Rough
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/- Original numbered environment 8.5: scalar_weak_gradient_volume_m15_m16; actual original source declaration YauGap.Recovery.actual_M20_weak_scalar_volume_dual. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_weak_gradient_volume_m15_m16 {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D>0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}{s T r:ℝ}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(hT:T≤1)(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      {Y:ℝ→Amb n→ℝ}
      (hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
      (hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
      (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))
      (hDual:∀ᵐt∂logTime T,0≤N t ∧ DualBound t (ρ*Y t) (N t)),
      let V:=Transport.projected s r T ρ Y
      ∃ dV,VolumeHOne V dV ∧
        s^2*(∫ x,V x^2+‖dV x‖^2∂round n)≤D*(∫t,(N t)^2∂logTime T) := by
  first
  | exact YauGap.Recovery.actual_M20_weak_scalar_volume_dual
  | apply YauGap.Recovery.actual_M20_weak_scalar_volume_dual <;> assumption
end
end YauGap.Recovery

namespace YauGap.Components
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: scalar_finite_subinterval_m15; actual original source declaration YauGap.Components.scalarDistribution_subinterval_Borel_M15_finite. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_finite_subinterval_m15.{u} {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ a b:ℝ→ℝ,Measurable a→Measurable b→∀ ha:∀r,0≤a r,∀ hb:∀r,0≤b r,(∀r,a r≤b r)→(∀r,b r≤L r)→
    ∀ {ι:Type u}(I:Finset ι)(m:ι→ℝ),(∀i∈I,0≤m i)→
    ∀ Y:ι→ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ i∈I,∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
        F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y i r F=0)→
    (∀i∈I,∀ F:SmoothScalarFields n,Measurable (fun r=>Y i r F))→
    ∀ N:ι→ℝ→ℝ,(∀i∈I,Integrable (fun r=>(N i r)^2) τ)→
    (∀ i∈I,∀ r,Real.exp r≤T→0≤N i r)→
    (∀ i∈I,∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y i r F|≤N i r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:ι→(r:ℝ)→tensorSobolevSpace n (L r),
    (∀i∈I,∀ r,Real.exp r≤T→∀ W,⟪Z i r,tensorSobolevJet n (L r) W⟫_ℝ=Y i r (tensorScalarExtract n W)) ∧
    let U i r:=tensorDistributionPrimitive hn (hL r) (hb r) (Z i r)-tensorDistributionPrimitive hn (hL r) (ha r) (Z i r)
    let P i r:=tensorScalarNativeJet hn (hL r) (U i r)
    let Q i r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U i r))
    (∀i∈I,@Measurable ℝ (JetLp n) _ (borel _) (Q i)) ∧
    ∃ J:ι→JetLp n,
      (∀i∈I,J i∈graph n ∧ Integrable (fun r=>‖P i r‖^2) τ) ∧
      (∑i∈I,m i*((∫r,‖P i r‖^2∂τ)+‖J i‖^2))≤C*(∑i∈I,m i*(∫r,(N i r)^2∂τ)) ∧
      ∀ i∈I,∀ W:JetLp n,Integrable (fun r=>⟪Q i r,W⟫_ℝ) τ ∧
        ⟪J i,W⟫_ℝ=∫r,⟪Q i r,W⟫_ℝ∂τ := by
  first
  | exact YauGap.Components.scalarDistribution_subinterval_Borel_M15_finite
  | apply YauGap.Components.scalarDistribution_subinterval_Borel_M15_finite <;> assumption
end
end YauGap.Components

namespace YauGap.Components
section
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

/- Original numbered environment 8.5: scalar_finite_endpoint_m15; actual original source declaration YauGap.Components.scalarDistribution_operators_Borel_M15_finite. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_5_scalar_finite_endpoint_m15.{u} {B₁:ℝ}(hB₁:0≤B₁):
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ)(hn:0<n)(V:MovingHeatLevel n),
    ∀ T>0,T≤1→∀ h,∀ hh:0<h,h≤1→2*(1+h)*T≤V.limit→
    let τ:=volume.restrict {r|Real.exp r≤T}
    let L r:=h*Real.exp r
    let hL(r:ℝ):0<L r:=mul_pos hh (Real.exp_pos _)
    ∀ l:ℝ→ℝ,Measurable l→∀ hl:∀r,0<l r,(∀r,l r≤L r)→
    ∀ {ι:Type u}(I:Finset ι)(m:ι→ℝ),(∀i∈I,0≤m i)→
    ∀ Y:ι→ℝ→(SmoothScalarFields n→ₗ[ℝ] ℝ),
    (∀ i∈I,∀ r,Real.exp r≤T→∀ F:SmoothScalarFields n,
      (∀ x∈{x|‖x‖=Real.sqrt n ∧ |V.level (Real.exp r) x|≤B₁},
        F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y i r F=0)→
    (∀i∈I,∀ F:SmoothScalarFields n,Measurable (fun r=>Y i r F))→
    ∀ N:ι→ℝ→ℝ,(∀i∈I,Integrable (fun r=>(N i r)^2) τ)→
    (∀ i∈I,∀ r,Real.exp r≤T→0≤N i r)→
    (∀ i∈I,∀ r,Real.exp r≤T→∀F:SmoothScalarFields n,|Y i r F|≤N i r*Real.sqrt (scalarFirstEnergy (L r) F.val))→
    ∃ Z:ι→(r:ℝ)→tensorSobolevSpace n (L r),
    (∀i∈I,∀ r,Real.exp r≤T→∀ W,⟪Z i r,tensorSobolevJet n (L r) W⟫_ℝ=Y i r (tensorScalarExtract n W)) ∧
    let Pi i r:=tensorDistributionPrimitive hn (hL r) (hl r).le (Z i r)
    let Ep i r:=tensorDistributionEnd hn (hL r) (hl r) (Z i r)
    ∀ U:ι→(r:ℝ)→tensorSobolevSpace n (L r),(∀i∈I,U i=Pi i∨U i=Ep i)→
    let P i r:=tensorScalarNativeJet hn (hL r) (U i r)
    let Q i r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U i r))
    (∀i∈I,@Measurable ℝ (JetLp n) _ (borel _) (Q i)) ∧
    ∃ J:ι→JetLp n,
      (∀i∈I,J i∈graph n ∧ Integrable (fun r=>‖P i r‖^2) τ) ∧
      (∑i∈I,m i*((∫r,‖P i r‖^2∂τ)+‖J i‖^2))≤C*(∑i∈I,m i*(∫r,(N i r)^2∂τ)) ∧
      ∀ i∈I,∀ W:JetLp n,Integrable (fun r=>⟪Q i r,W⟫_ℝ) τ ∧
        ⟪J i,W⟫_ℝ=∫r,⟪Q i r,W⟫_ℝ∂τ := by
  first
  | exact YauGap.Components.scalarDistribution_operators_Borel_M15_finite
  | apply YauGap.Components.scalarDistribution_operators_Borel_M15_finite <;> assumption
end
end YauGap.Components

