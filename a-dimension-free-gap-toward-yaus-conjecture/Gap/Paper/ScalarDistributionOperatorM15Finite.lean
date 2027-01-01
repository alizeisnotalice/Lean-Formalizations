module
public import Gap.Paper.ScalarDistributionOperatorM15

@[expose] public noncomputable section
namespace YauGap.Components
open Filter MeasureTheory Set Function InnerProductSpace Geometry Selection
open scoped Topology ContDiff InnerProductSpace ENNReal

set_option maxHeartbeats 4000000 in
/-- Arbitrarily many fixed scalar components with the original uniform
constant, each choosing either the actual primitive or scaled heat endpoint.
No component cardinality enters the physical H1 bound. -/
theorem scalarDistribution_operators_Borel_M15_finite.{u} {B₁:ℝ}(hB₁:0≤B₁):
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
        ⟪J i,W⟫_ℝ=∫r,⟪Q i r,W⟫_ℝ∂τ:=by
  classical
  obtain ⟨C,hC,hEstimate⟩:=scalarDistribution_operators_Borel_M15 hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL l hlm hl hlL ι I m hm Y hSupp hBorel N hN hN₀ hCost
  have hRow (i:ι)(hi:i∈I):
    ∃ Z:(r:ℝ)→tensorSobolevSpace n (L r),
    (∀r,Real.exp r≤T→∀ W,⟪Z r,tensorSobolevJet n (L r) W⟫_ℝ=Y i r (tensorScalarExtract n W)) ∧
    let Pi r:=tensorDistributionPrimitive hn (hL r) (hl r).le (Z r)
    let Ep r:=tensorDistributionEnd hn (hL r) (hl r) (Z r)
    ∀ U:(r:ℝ)→tensorSobolevSpace n (L r),U=Pi∨U=Ep→
    let P r:=tensorScalarNativeJet hn (hL r) (U r)
    let Q r:=tensorScalarNativeJet hn zero_lt_one (tensorRescale n (hL r) (U r))
    @Measurable ℝ (JetLp n) _ (borel _) Q ∧
    ∃ J:JetLp n,J∈graph n ∧ Integrable (fun r=>‖P r‖^2) τ ∧
      (∫r,‖P r‖^2∂τ)+‖J‖^2≤C*(∫r,(N i r)^2∂τ) ∧
      ∀ W:JetLp n,Integrable (fun r=>⟪Q r,W⟫_ℝ) τ ∧
        ⟪J,W⟫_ℝ=∫r,⟪Q r,W⟫_ℝ∂τ:=
    hEstimate n hn V T hT hT₁ h hh hh₁ hLim l hlm hl hlL (Y i) (hSupp i hi) (hBorel i hi)
      (N i) (hN i hi) (hN₀ i hi) (hCost i hi)
  choose Z hZ hAll using hRow
  let Z₀(i:ι)(r:ℝ):tensorSobolevSpace n (L r):=if hi:i∈I then Z i hi r else 0
  have hZi (i:ι)(hi:i∈I):Z₀ i=Z i hi:=by funext r;exact dif_pos hi
  refine ⟨Z₀,?_,?_⟩
  · intro i hi r hr W
    rw [hZi i hi]
    exact hZ i hi r hr W
  intro Pi Ep U hU P Q
  have hRowFinal (i:ι)(hi:i∈I):
    @Measurable ℝ (JetLp n) _ (borel _) (Q i) ∧
    ∃ J:JetLp n,J∈graph n ∧ Integrable (fun r=>‖P i r‖^2) τ ∧
      (∫r,‖P i r‖^2∂τ)+‖J‖^2≤C*(∫r,(N i r)^2∂τ) ∧
      ∀ W:JetLp n,Integrable (fun r=>⟪Q i r,W⟫_ℝ) τ ∧
        ⟪J,W⟫_ℝ=∫r,⟪Q i r,W⟫_ℝ∂τ:=by
    have h := hU i hi
    unfold Pi Ep at h
    rw [hZi i hi] at h
    exact hAll i hi (U i) h
  choose hQi hJ using hRowFinal
  refine ⟨hQi,?_⟩
  choose J hGraph hInt hBd hPair using hJ
  let J₀(i:ι):JetLp n:=if hi:i∈I then J i hi else 0
  have hJi (i:ι)(hi:i∈I):J₀ i=J i hi:=dif_pos hi
  refine ⟨J₀,?_,?_,?_⟩
  · intro i hi
    rw [hJi i hi]
    exact ⟨hGraph i hi,hInt i hi⟩
  · calc
      _≤ ∑i∈I,m i*(C*(∫r,(N i r)^2∂τ)):=by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hm i hi)
        rw [hJi i hi]
        exact hBd i hi
      _=_:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  · intro i hi W
    rw [hJi i hi]
    exact hPair i hi W
end YauGap.Components
